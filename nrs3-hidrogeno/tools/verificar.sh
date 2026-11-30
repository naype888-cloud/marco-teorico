#!/usr/bin/env bash
# Verifica el repo: Lean 4.35.0 + Mathlib v4.35.0, y el puente al corpus.
# CORPUS es un checkout de nava-robertson-schrodinger sobre Lean 4.35 (por defecto, ../nrs_corpus_435).
set -e
HERE=$(cd "$(dirname "$0")/.." && pwd)
CORPUS=${CORPUS:-$HERE/../nrs_corpus_435}
echo "== nrs3-hidrogeno"
# Each step's own exit code decides; pipes (tail/grep) only trim what is printed.
if ! OUT=$(cd "$HERE" && lake build 2>&1); then
  echo "$OUT" | tail -20; echo "FALLO: lake build de nrs3-hidrogeno"; exit 1
fi
echo "$OUT" | grep -v "module system\|^⚠\|^✔\|^info" | tail -2 || true
echo "== puente al corpus"
if ! OUT=$(cd "$CORPUS" && lake build NavaRobertsonCertificados.D50k_WordDefectBand 2>&1); then
  echo "$OUT" | tail -20; echo "FALLO: lake build del corpus (D50k_WordDefectBand)"; exit 1
fi
echo "$OUT" | tail -1
# Lean's own exit code decides; grep -v returns 1 when nothing is left, which is the success case.
if ! OUT=$(cd "$CORPUS" && lake env lean "$HERE/Puente/D50g.lean" 2>&1); then
  echo "$OUT"; echo "FALLO: Puente/D50g.lean no compila"; exit 1
fi
echo "$OUT" | grep -v "module system" || true
echo "OK (sin salida de error arriba = todo verde)"
