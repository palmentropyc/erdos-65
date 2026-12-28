#!/bin/sh
# Controls: a valid certificate must be accepted by both checkers, damaged ones must be rejected by both.
# usage: controls.sh CHECKER_A CHECKER_B CERT17 CERT19 CERT5 (uncompressed certificates for girth 17, 19 and 5)
A=$1; B=$2; C17=$3; C19=$4; C5=$5; D=$(mktemp -d) || exit 1; bad=0
try() { # name file expected(0 accept, 1 reject)
  for p in "$A" "$B"; do "$p" "$2" > "$D/out" 2>&1; r=$?; [ $r -ne 0 ] && r=1
    if [ $r -eq "$3" ]; then echo "ok    $1 ($(basename "$p")): $(head -c 90 "$D/out" | head -1)"; else echo "WRONG $1 ($(basename "$p"))"; bad=1; fi; done; }
try "girth 17 as it is" "$C17" 0
sed '1s/.*/G 16/' "$C17" > "$D/a"; try "same tree for girth 16" "$D/a" 1
sed '1s/.*/G 12/' "$C19" > "$D/b"; try "tree of girth 19 for girth 12" "$D/b" 1
sed '$d' "$C17" | sed '$d' > "$D/c"; echo E >> "$D/c"; try "last branch left out" "$D/c" 1
awk '$1=="T" && $3>0 && !d {$4=1; d=1} {print}' "$C17" > "$D/d"; try "one density number replaced by 0.001" "$D/d" 1
awk '$1=="T" && !d {$2=290; d=1} {print}' "$C17" > "$D/e"; try "one tag leaf with another z" "$D/e" 1
W=$(grep -m1 '^W' "$C17"); printf 'G 17\n%s\nE\n' "$W" > "$D/f"; try "girth 17 with a single leaf" "$D/f" 1
awk '$1=="W" && !d {print "F"; d=1; next} {print}' "$C17" > "$D/g"; try "open leaf" "$D/g" 1
awk '$1=="W" && !d {print "X"; d=1; next} {print}' "$C17" > "$D/h"; try "false claim that the budget is exceeded" "$D/h" 1
cp "$C17" "$D/i"; echo "W 1" >> "$D/i"; try "text after the end" "$D/i" 1
try "girth 5 as it is" "$C5" 0
awk '$1=="R" && !d {$3=$3-1; d=1} {print}' "$C5" > "$D/j"; try "a range made shorter" "$D/j" 1
awk '$1=="S" && !d {$2=$2+100; d=1} {print}' "$C5" > "$D/k"; try "a split outside its range" "$D/k" 1
awk '$1=="R" && !d {$1="B"; d=1} {print}' "$C5" > "$D/l"; try "a range replaced by its first length" "$D/l" 1
# true values: K_{3,m} has cycle lengths 4, 6 and (e-v+1)/(v-1) < 2 with limit 2; the Petersen graph 5, 6, 8, 9 and 6/9; the Heawood graph 6, 8, ..., 14 and 8/13
den() { if "$B" density "$@" > /dev/null 2>&1; then r=0; else r=1; fi; if [ $r -eq "$W" ]; then echo "ok    density $*: $([ $r -eq 0 ] && echo proved || echo not proved)"; else echo "WRONG density $*"; bad=1; fi; }
W=1; den 1999 4 6; den 666 5 6 8 9; den 615 6 8 10 12 14; den 2999 4 6 8
W=0; den 2000 4 6; den 778 5 6 8 9
rm -r "$D"; exit $bad
