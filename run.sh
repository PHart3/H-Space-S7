#!/bin/bash

prompt="$(cat prompt.txt)"
if [[ "${1:-}" == goal ]]; then
    prompt="/goal $prompt"
fi

# Compact the conversation at about 350K tokens
CLAUDE_CODE_AUTO_COMPACT_WINDOW=350000 \
    claude --model "claude-fable-5-2" --permission-mode auto "$prompt"
