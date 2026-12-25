#!/bin/sh
# Run from the package root with the pinned toolchain.
set -eu
export CC=cc
work=.proof-check-$$
mkdir "$work"
trap 'rm -f "$work"/Test.lean "$work"/log; rmdir "$work"' 0
trap 'exit 1' INT HUP TERM
run() {
    if [ -n "${LEAN_QUEUE:-}" ]; then
        "$LEAN_QUEUE" lean -j1 "$@"
    else
        lean -j1 "$@"
    fi
}
run --version | grep -F 'version 4.19.0,'
for src in lean/*.lean; do
    if grep -En '^[[:space:]]*prefix[[:space:]:]|(^|[^[:alnum:]_])(sorry|sorryAx|admit|axiom|unsafe|implemented_by|native_decide|extern|opaque|syntax|macro|elab|notation|infix[lr]?|postfix|initialize|run_tac)([^[:alnum:]_]|$)' "$src"; then
        echo "Forbidden source construct in $src" >&2
        exit 1
    fi
    if ! run -DwarningAsError=true "$src" >"$work/log" 2>&1; then
        cat "$work/log" >&2
        exit 1
    fi
    cat "$work/log"
    # Fail closed on unknown dependencies, multiline or unexpected output.
    awk '
      /^\047[[:alnum:]_.]+\047 does not depend on any axioms$/ { next }
      /^\047[[:alnum:]_.]+\047 depends on axioms: \[/ {
        sub(/^.*axioms: \[/,"")
        if (!sub(/\]$/,"")) exit 1
        n=split($0,a,", ")
        for(i=1;i<=n;i++)
          if (a[i]!="propext" && a[i]!="Quot.sound" && a[i]!="Classical.choice") exit 1
        next
      }
      { exit 1 }
    ' "$work/log"
    for name in $(sed -n 's/^#print axioms //p' "$src"); do
        grep -F ".$name'" "$work/log" >/dev/null || exit 1
    done
done
audit() {
    file=$1
    shift
    for name do
        grep -Fx "#print axioms $name" "lean/$file.lean" >/dev/null || exit 1
    done
}
mutate() {
    src=lean/$1.lean
    sed "$2" "$src" >"$work/Test.lean"
    if cmp -s "$src" "$work/Test.lean"; then
        echo "Mutation missed its target" >&2
        exit 1
    fi
    if run "$work/Test.lean" >"$work/log" 2>&1; then
        echo "Mutation survived: $3" >&2
        exit 1
    fi
    if ! grep -Ei 'error: (type mismatch|application type mismatch|unsolved goals|omega|tactic|.* tactic failed|failed to prove|invalid .*argument|invalid constructor|.*has type)' "$work/log" >/dev/null; then
        cat "$work/log" >&2
        exit 1
    fi
    echo "Rejected: $3"
}
audit Packing challenge protectedSafe packing exampleEdge fits rows readAssignment selectLiteral reduction triangleEncodes exampleReduction
audit Lottery triangle support rounding minimizer pure tight tightHouses coverFour tightPairs exampleRound
audit Quota strict oddMarriage offThirds copies houses scarce clique exampleQuota
mutate Packing '/^theorem packing /,/ := by$/s/G.edges.length ≤ B/G.edges.length + 1 ≤ B/' 'increase the packing demand by one'
mutate Lottery '/^theorem rounding /,/ := by$/s/≤ 2\*z/≤ 1*z/' 'lower the rounding factor to one'
mutate Quota '/^theorem strict /,/ := by$/s/b < ceiling/b ≤ ceiling/' 'let equality pass the quota'
