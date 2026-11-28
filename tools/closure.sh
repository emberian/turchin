#!/usr/bin/env bash
# Print the Turchin modules transitively imported by the given Lean file, dependencies first.
seen=""
visit() {
  local m
  for m in $(sed -n 's/^import Turchin\.\([A-Za-z0-9_]*\).*/\1/p' "$1"); do
    case " $seen " in *" $m "*) ;; *) visit "Turchin/$m.lean"; seen="$seen $m";; esac
  done
}
visit "$1"
echo $seen
