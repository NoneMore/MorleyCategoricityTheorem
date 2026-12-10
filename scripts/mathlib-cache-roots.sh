#!/usr/bin/env bash
set -euo pipefail

roots_file="$RUNNER_TEMP/mathlib-cache-roots.txt"
find MorleyCategoricityTheorem.lean MorleyCategoricityTheorem -name '*.lean' -type f \
  -exec awk '
    {
      i = ($1 == "public" ? 2 : 1)
      if ($i == "meta") i++
      if ($i != "import") next
      i++
      if ($i == "all") i++
      if ($i ~ /^Mathlib(\.|$)/) print $i
    }
  ' {} + | sort -u > "$roots_file"

if [[ ! -s "$roots_file" ]]; then
  echo "No Mathlib imports found in project sources." >&2
  exit 1
fi

hash=$(sha256sum "$roots_file")
printf 'hash=%s\nfile=%s\n' "${hash%% *}" "$roots_file" >> "$GITHUB_OUTPUT"
echo "Mathlib cache roots:"
cat "$roots_file"
