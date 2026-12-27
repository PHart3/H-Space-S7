"""PostToolUse hook: remove repeated hole locations from agda-mcp results.

Verdicts, hole lists and other diagnostics pass through unchanged. If the result
has an unexpected shape, the hook prints nothing and the original is kept.
"""

import json
import sys


def trim(result):
    """Trim a decoded check_file/get_diagnostics result; return True if changed."""
    changed = False
    for diag in result.get("diagnostics", []):
        if diag.get("code") == "UnsolvedInteractionMetas" and result.get("holes"):
            # Every location is already listed in `holes`.
            diag["message"] = "Unsolved interaction metas (see holes)."
            diag.get("involved", {}).pop("metaTypes", None)
            changed = True
    return changed


def trim_text(text):
    result = json.loads(text)
    if not trim(result):
        return None
    return json.dumps(result, separators=(",", ":"), ensure_ascii=False)


def rewrite(response):
    """Return the trimmed response in the same shape, or None to keep it."""
    if isinstance(response, str):
        return trim_text(response)
    if isinstance(response, list):
        blocks, changed = [], False
        for block in response:
            new = trim_text(block["text"]) if block.get("type") == "text" else None
            changed = changed or new is not None
            blocks.append(block if new is None else {**block, "text": new})
        return blocks if changed else None
    if isinstance(response, dict) and "content" in response:
        content = rewrite(response["content"])
        return None if content is None else {**response, "content": content}
    return None


def main():
    try:
        output = rewrite(json.load(sys.stdin)["tool_response"])
    except (ValueError, KeyError, TypeError, AttributeError):
        return
    if output is not None:
        json.dump(
            {
                "hookSpecificOutput": {
                    "hookEventName": "PostToolUse",
                    "updatedToolOutput": output,
                }
            },
            sys.stdout,
        )


if __name__ == "__main__":
    main()
