#!/bin/sh
# Compiles the programs, runs the tests on graphs, the controls, and both checkers on all certificates.
# usage: sh run_all.sh [quick]     quick: shorter tests, the controls, and only the certificates for girth 5 and >= 15
# Needs a C++17 compiler (CXX, default c++), rustc 1.86 or newer, xz, perl. LIMIT = seconds per program run (default 7200).
# Non-zero exit status if anything fails.
cd "$(dirname "$0")" || exit 1
CXX=${CXX:-c++}; LIMIT=${LIMIT:-7200}; MODE=${1:-full}; case "$MODE" in full) T=60; S=100;; quick) T=10; S=10;; *) echo "usage: run_all.sh [quick]"; exit 2;; esac
D=$(mktemp -d) || exit 1; mkdir -p logs; st=0
"$CXX" -O3 -std=c++17 -ffp-contract=off -o "$D/check_a" code/check_a.cpp || exit 1
rustc --edition 2021 -C opt-level=3 -C overflow-checks=on -o "$D/check_b" code/checkb/main.rs || exit 1
for t in test_pairs test_large test_two test_tag test_tree; do "$CXX" -O3 -std=c++17 -ffp-contract=off -Icode -o "$D/$t" tests/$t.cpp || exit 1; done
lim() { perl -e 'alarm shift; exec @ARGV or exit 127' "$@"; }
run() { n=$1; shift; if lim "$LIMIT" "$@" > "logs/$n.log" 2>&1; then echo "ok    $n: $(tail -1 "logs/$n.log")"; else echo "FAIL  $n: $(tail -1 "logs/$n.log")"; st=1; fi; }
ALL="5 7 9 11 13 14 15 16 17 18 19 20 21"
for g in $ALL; do xz -dc "cert/cert$g.txt.xz" > "$D/$g" && [ -s "$D/$g" ] || exit 1; done
run test_pairs "$D/test_pairs" $T
run test_large "$D/test_large" $S "$D/7" "$D/9" "$D/11" "$D/13" "$D/14" "$D/15" "$D/16" "$D/17" "$D/18" "$D/19" "$D/20"
run test_two "$D/test_two" $T
run test_tag "$D/test_tag" $T
run test_tree "$D/test_tree" $T "$D/5" "$D/7" "$D/9" "$D/11" "$D/13" "$D/14" "$D/15" "$D/16" "$D/17" "$D/18" "$D/19" "$D/20"
run controls sh tests/controls.sh "$D/check_a" "$D/check_b" "$D/17" "$D/19" "$D/5"
for g in $ALL; do
  [ "$MODE" = quick ] && [ "$g" -gt 5 ] && [ "$g" -lt 15 ] && continue
  k=G; [ "$g" = 21 ] && k=A
  [ "$(head -1 "$D/$g")" = "$k $g" ] || { echo "FAIL  header $g"; st=1; continue; }
  run "a$g" "$D/check_a" "$D/$g"; run "b$g" "$D/check_b" "$D/$g"
done
rm -r "$D"
[ $st -eq 0 ] && echo "ALL CHECKS PASSED ($MODE)"
exit $st
