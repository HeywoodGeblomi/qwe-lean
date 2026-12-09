#!/bin/bash
# runqueue.sh queuefile P : skip cases whose status already starts with UNSAT/SAT
cd /workspace/qwe-frontier
while read n k d w j t; do
  s=results/split_${n}_${k}_${d}_${w}${LC:+_lc}/j$j.status
  if [ -s $s ] && grep -qE "^(UNSAT|SAT)" $s; then continue; fi
  echo "$n $k $d $w $j $t"
done < $1 | xargs -P $2 -L 1 tools/runcase.sh
