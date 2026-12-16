#!/bin/sh
# Installs the BLACK DOT board command as a skill for a Buzz agent (run inside the agent's environment).
set -eu
DIR="${CLAUDE_CONFIG_DIR:-$HOME/.claude}/skills/blackdot-board"
BASE="https://raw.githubusercontent.com/BlackdotOrg/blackdot-buzz-plugin/main"
mkdir -p "$DIR"
curl -fsSL "$BASE/agent/SKILL.md" -o "$DIR/SKILL.md"
curl -fsSL "$BASE/agent/board.mjs" -o "$DIR/board.mjs"
curl -fsSL "$BASE/plugin.js" -o "$DIR/blackdot.mjs"
echo "Installed to $DIR. Start a new agent session, then try: node $DIR/board.mjs overview"
