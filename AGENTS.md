# Formalizing an H-Space Structure on the 7-Sphere

The **final goal** of this project is formulated as follows, using the definitions in the agda-unimath 
library (see `src/synthetic-homotopy-theory`): 

`make-H-Space (sphere-Pointed-Type 7) ? : H-Space lzero`

Take this question mark as your exact goal. In other words, produce in Agda a closed term of type

`coherent-unital-mul-Pointed-Type (sphere-Pointed-Type 7)`

Put the final theorem in a clean file and include appropriate documentation in the file.

## References

The following mathematical and code references are essential and/or likely helpful:

- `proofs/`: the carefully designed mathematical proof sketch that you will follow
- `proofs/questions/`: questions and answers regarding the mathematical proof
- [Coq-HoTT](https://github.com/HoTT/Coq-HoTT): for general synthetic homotopy theory lemmas, such as on colimits, joins, suspensions, etc.
- [Lean2 HoTT](https://github.com/cmu-phil/Spectral/tree/master): for further results on sequential colimits

You are not required to examine all these references on every run. Only use them when
they might be helpful. You are also permitted to use other high-quality references that
are relevant to your current task.

## Basic Workflow

**Git:**
- Stay on the current git branch for every autonomous run. 
- Stage your changes for each run with `git add` but do not make commits. 
- Respect the .gitignore.

**Proof sketch:**
- A layer in the dependency graph for the project is done only if its whole goal is proved. Do not defer 
  part of it.
- Judge a simplification by all layers that use the result, not by the
  current one.
- Do not redefine a notion from the proof sketch. A definition that is not
  equivalent to the sketch's gets a different name and does not count as that
  notion in a layer's goal.

**Agda:**
- Never introduce new postulates to the library.
- Follow accepted style and standards of the library.
- Follow library style in all code that you write from the start, not as a separate
  cleanup task afterwards.
- Never introduce or retain code that you know will not be used for the final goal.
- Reuse the existing core concepts of the library instead of defining ad-hoc
  replacements, unless doing so causes a noticeable slowdown. If a variant of a
  core concept is needed, first introduce it as a general notion in the relevant
  core file. Compare it to the existing concept only if the final goal needs
  the comparison.

## Agda Directions

### Library Target

The target setting for the final goal is the **agda-unimath library**, which is compatible with Agda 2.8.0.
Always use the locally installed `agda-unimath/` git subtree for development of this library. 

Always follow the established style, approach, and conventions of the current agda-unimath library.
In particular, produce modular, reusable code by favoring general lemmas based on universal properties 
over ad-hoc reasoning. Moreover, follow the clear, understandable, and concise writing style already
used by agda-unimath for documenting and explaining Agda modules. It is crucial to avoid both verbose
writing and nonstandard language. Use plain language where appropriate and use current agda-unimath 
documentation and [Rijke's textbook](https://arxiv.org/abs/2212.11082) as sources of standard HoTT terminology.

### Type-Checking

To type-check an Agda file using the locally installed Agda 2.8.0, run 

```sh
cd agda-unimath
agda src/foundation/agdafile.lagda.md
```

Replace the file path with the module to check. Note that `agda-unimath.agda-lib` is already in 
the global `libraries` file, so Agda will find it on this machine.

To remove unused imports from a module, use the following script, not the slower
`remove_unused_imports.py`:

```sh
cd agda-unimath
./scripts/remove_unused_imports_fast.py src/foundation/agdafile.lagda.md
```

Aim for efficient type-checking whenever possible. Do not sacrifice readability and style for
minor performance improvement, but always try to avoid the following issues:
- noticeably slower type-checking
- higher-than-necessary memory usage
- lengthy instance search.
On the last issue, use instance search when it improves clarity and modularity but opt for
explicit arguments when doing so substantially speeds up type-checking.

### Guidance on Prolonged Type-Checking

When Agda constructions become so intricate that type-checking or other interactive Agda
commands take longer than you expect, decompose the computation into smaller lemmas,
into smaller pieces of equational reasoning, and/or into separate files, but always
maintain sensible, consistent organization. Once the computation is decomposed into
manageable pieces, favor general lemmas about algebraic reasoning over ad-hoc lemmas.

In addition, if you have introduced a slow definition or lemma into the development, try
to mark it with `abstract`, provided that you do not need to see the actual proof in
other parts of the development.

When a check is unexpectedly slow, first make a brief attempt to isolate the slow
declaration and supply explicit types or implicit arguments, but then try
`--lossy-unification` promptly; do not require repeated timeouts, extensive
decomposition, or an unsuccessful `abstract` experiment before trying it.

For a new structural proof, prefer decomposition into reusable lemmas, but do not spend
most of the proof period waiting on baseline checks before testing `--lossy-unification`. 
A single prolonged check without a verdict is sufficient reason to try it. If 
`--lossy-unification` reports a type error, supply explicit arguments where appropriate 
before rejecting the proof.

### Memory and Runtime Options

Agda accepts GHC runtime options. Run long or memory-heavy shell checks with a timeout and 
a heap cap, e.g. `timeout 1800 agda +RTS -M10G -A256M -s -RTS …`: `-M` makes Agda fail with 
a heap overflow instead of exhausting system memory (a runaway check has crashed the terminal), 
`-A`/`-H` reduce garbage-collection overhead, and `-s` reports memory and GC statistics to show 
whether a slow check is memory-bound.

### Agda MCP Server

The configured `agda` MCP server is `formalverification/agda-native-air`
(`agda-mcp` 0.2.0 or later). At the start of Agda formalization work, verify
that its Agda MCP tools are available to the agent. If the expected tools 
are unavailable, alert the user before proceeding. Use the configured `agda-mcp`
tools for interactive Agda proof work whenever you think they would be useful.

Use the MCP for lookups: find a library name, its type or its defining module
with `resolve_name`, `type_of` and `definition_of` instead of searching the
sources with `grep` or waiting for a failed type-check.

One useful tip to remember when working with the MCP: 

`fill_hole` checks the whole file, so other open holes can leave unsolved constraints that
make it report `type_error` for a correct term. Thus, before discarding a term, check that 
the error comes from the hole you are filling. To avoid such errors stemming from other open 
holes, first fill the holes that later code depends on.

### Acceptable Flags

Use only the currently listed flags in `agda-unimath.agda-lib` and preserve existing module-local options.
The only additional type-checking flag permitted for this project is `--lossy-unification`, as discussed
in [Guidance on Prolonged Type-Checking](#guidance-on-prolonged-type-checking).

## Progress Tracking

Track progress and current status of the project (i.e., what has been done and what the next remaining 
step is) in `PROGRESS.md`. Update it at the end of each session, replacing stale content and maintaining 
a clear and concise writing style. Read this file at session start, creating it if it does not exist yet. 
At the end of each session, remove stale/obsolete content from the file. The file's main purpose is to 
help the agent efficiently remember relevant context of past sessions, so removing content that is no longer 
relevant is crucial.

While working on a layer, also update `PROGRESS.md` whenever a major lemma type-checks or an
approach fails: record what is proved, what failed and why, and what comes next. Trim these
notes once the layer is done.

Keep a separate file `SIMPLIFICATIONS.md` listing major simplifications found during formalization to the prose 
proofs from `proofs/`.

Also, maintain a concise, up-to-date, highly readable `SKILLS.md` file. Update it after each
run by recording essential reusable skills for future agents working in agda-unimath. Avoid
redundancies in the list of skills. Do not change the list without a substantial reason to do so.
This `SKILLS.md` will be used as a helpful artifact for future autoformalization projects, but
you should also record helpful general lessons you have learned to improve subsequent runs within
the current project.

## Network Access

All Agda tools are already installed locally.

Use network access as needed to consult high-quality documentation or
academic references.

Do not download or execute untrusted scripts.
