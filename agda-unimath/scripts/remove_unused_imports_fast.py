#!/usr/bin/env python3
# Run this script from the root of the library:
# $ ./scripts/remove_unused_imports_fast.py path_to_file ...
#
# Loads each file once, finds the imports that define none of the names used in
# it, removes them, and runs `agda` on the result. If that fails, or warns about
# `PatternShadowsConstructor`, it removes them in halves instead, keeping the
# ones that are needed.

import functools
import json
import os
import re
import subprocess
import sys

SRC = os.path.abspath('src')

# A non-public `open import` without modifiers
IMPORT = re.compile(r'^open import (\S+)[ \t]*\n(?![ \t]+\S)', re.M)
PUBLIC_IMPORT = re.compile(
    r'^\s*open import (\S+)[^\n]*(?:\n[ \t]+[^\n]*)*?\bpublic\b', re.M)


def read(path):
    with open(path, encoding='utf-8') as file:
        return file.read()


def write(path, content):
    with open(path, 'w', encoding='utf-8') as file:
        file.write(content)


def module_name(path):
    if path.startswith(SRC + os.sep):
        relative = os.path.relpath(path, SRC)
    else:  # Agda's built-in modules
        relative = path.partition('/prim/')[2]
    return re.sub(r'(\.lagda\.md|\.agda)$', '', relative).replace('/', '.')


def used_modules(path, content):
    """The modules defining the names used in the file, outside its imports."""
    command = f'IOTCM "{path}" NonInteractive Direct (Cmd_load "{path}" [])\n'
    output = subprocess.run(
        ['agda', '--interaction-json'], input=command, text=True,
        capture_output=True, check=True).stdout
    spans = [match.span() for match in IMPORT.finditer(content)]
    used = set()
    for line in output.splitlines():
        line = line.removeprefix('JSON> ')
        if not line.startswith('{'):
            continue
        response = json.loads(line)
        info = response.get('info', {})
        if (response.get('kind') == 'DisplayInfo'
                and info.get('kind') == 'Error'):
            raise RuntimeError(info['error']['message'])
        if response.get('kind') != 'HighlightingInfo':
            continue
        for token in info['payload']:
            site = token.get('definitionSite')
            start = token['range'][0] - 1
            if (site and site['filepath'] != path
                    and not any(a <= start < b for a, b in spans)):
                used.add(module_name(site['filepath']))
    if not used:
        raise RuntimeError('Agda returned no highlighting information:\n'
                           + output[:2000])
    return used


@functools.cache
def exports(module):
    """The module together with everything it re-exports."""
    result = {module}
    path = os.path.join(SRC, module.replace('.', '/') + '.lagda.md')
    if os.path.exists(path):
        for imported in PUBLIC_IMPORT.findall(read(path)):
            result |= exports(imported)
    return result


def unused_imports(path, content):
    imports = IMPORT.findall(content)
    used = used_modules(path, content)
    keep = set()
    # First the imports that are the only provider of a used module
    for module in used:
        providers = [name for name in imports if module in exports(name)]
        if len(providers) == 1:
            keep.add(providers[0])
    # Then cover the rest, preferring imports that provide the most
    todo = {m for m in used if any(m in exports(name) for name in imports)}
    todo = todo.difference(*(exports(name) for name in keep))
    while todo:
        best = max(
            imports,
            key=lambda name: (len(exports(name) & todo), -len(exports(name))))
        keep.add(best)
        todo -= exports(best)
    return [name for name in imports if name not in keep]


def remove_and_check(path, content, unused):
    """Removes the imports, and puts the original back if the check fails."""
    pruned = IMPORT.sub(
        lambda match: '' if match[1] in unused else match[0], content)
    passed = False
    try:
        write(path, pruned)
        check = subprocess.run(['agda', path], text=True, capture_output=True)
        output = check.stdout + check.stderr
        passed = (check.returncode == 0
                  and 'PatternShadowsConstructor' not in output)
    finally:
        if not passed:
            write(path, content)
    return passed, output


def remove_in_halves(path, imports):
    """
    Removes as many of the imports as possible. Every removal that stays has
    passed the check. Returns the removed imports.
    """
    passed, _ = remove_and_check(path, read(path), imports)
    if passed:
        return imports
    if len(imports) == 1:
        return []
    middle = len(imports) // 2
    return (remove_in_halves(path, imports[:middle])
            + remove_in_halves(path, imports[middle:]))


def prune(path):
    content = read(path)
    unused = unused_imports(path, content)
    if not unused:
        print(f'{path}: no unused imports')
        return
    removed = remove_in_halves(path, unused)
    kept = [name for name in unused if name not in removed]
    print(f'{path}: removed {removed}')
    if kept:
        print(f'{path}: kept {kept}, which the analysis wrongly marked unused')


if __name__ == '__main__':
    failed = False
    for argument in sys.argv[1:]:
        try:
            prune(os.path.abspath(argument))
        except (RuntimeError, subprocess.CalledProcessError) as error:
            print(f'{argument}: left unchanged, could not load it:\n{error}')
            failed = True
    sys.exit(1 if failed else 0)
