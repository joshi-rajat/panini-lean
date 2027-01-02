#!/bin/sh
set -eu
cd "$(dirname "$0")"
local_bin="$PWD/.tools/lean-4.19.0-darwin_aarch64/bin"
if [ -x "$local_bin/lake" ]; then
  export PATH="$local_bin:$PATH"
fi
if ! command -v lake >/dev/null 2>&1; then
  echo 'Lean 4.19.0 is required. See README.md for setup.' >&2
  exit 1
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake env lean --version
# Avoid launching all the independent compilers at once on a fresh checkout.
# Lake will still check every dependency when it builds the library below.
for group in Batch Integration Grammar Derivation Certified Whole; do
  set --
  for src in Panini/"$group"/*.lean; do
    [ -f "$src" ] || continue
    name=${src##*/}
    name=${name%.lean}
    if [ "$src" -nt ".lake/build/lib/lean/Panini/$group/$name.olean" ]; then
      set -- "$@" "Panini.$group.$name"
      if [ "$#" -eq 3 ]; then
        lake build "$@"
        set --
      fi
    fi
  done
  if [ "$#" -gt 0 ]; then
    lake build "$@"
  fi
done
lake build Panini
lake env lean -DwarningAsError=true --run tools/Noun.lean -- --trace > .lake/noun-examples.txt
lake env lean -DwarningAsError=true --run tools/Noun.lean -- --participles --trace > .lake/participle-examples.txt
lake env lean -DwarningAsError=true --run tools/Phrase.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Grouping.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Div.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Orders.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Expressions.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Address.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Personal.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Clitics.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Tin.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Groups.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Hi.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Manye.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Endings.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Echo.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Verse.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Pari.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Ru.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Near.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/VisargaStem.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Vipsa.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Khar.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Eti.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Approach.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Line.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Nitya.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Naya.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Adhya.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Bhuj.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Gerunds.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Loose.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Carrier.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Trip.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Agenda.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Sight.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Hearing.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Series.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Liquid.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/StreamCut.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Tied.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Snapshot.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Overlay.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/RegionOrder.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Recital.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/TimedIk.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/IkChain.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/WordContact.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/CheckContinueO.lean
PANINI_EXACT=.lake/exact.tsv PANINI_THEOREM_LOG=.lake/theorems.tsv PANINI_DEPENDENCIES=.lake/edges.tsv \
  PANINI_MODULES=.lake/modules.txt lake env lean Audit.lean
lake env lean --run tools/ExportCatalog.lean > .lake/catalog.tsv
lake env lean --run tools/ExportScope.lean > .lake/scope.tsv
python3 tools/scope_report.py
lake env lean --run tools/ExportReduction.lean > .lake/kept.tsv
python3 tools/reduction.py
python3 tools/rounds.py
lake env lean --run tools/Nagari.lean > .lake/readings.tsv
lake env lean -DwarningAsError=true --run tools/CompareReadings.lean > .lake/contrast.tsv
python3 tools/transcription.py
python3 tools/test_context_controls.py
python3 tools/context_controls.py > reports/context-controls.md
lake env python3 tools/checks.py
lake env lean --run tools/Layout.lean all > reports/layouts.md
lake env lean --run tools/Layout.lean names > reports/abbreviations.md
lake env lean --run tools/Grades.lean table > reports/grades.md
lake env lean --run tools/Experiments.lean > reports/experiments.md
lake env lean -DwarningAsError=true --run tools/Plurals.lean > reports/plurals.md
python3 tools/test_whole_support.py
python3 tools/connections.py --extensions --whole-support
python3 tools/coverage_report.py
lake env lean -DwarningAsError=true tools/CheckIndex.lean
python3 tools/certificate_index.py
lake env lean -DwarningAsError=true reports/CertifiedIndex.lean
python3 tools/explorer.py
lake env lean -DwarningAsError=true --run tools/CheckIkOverlap.lean -- --report
python3 tools/test_ik_overlap.py
lake env lean -DwarningAsError=true --run tools/Vowels.lean -- --report > reports/vowel-pairs.csv
python3 tools/test_vowel_pairs.py
lake env lean -DwarningAsError=true --run tools/ContactOrders.lean -- --report > reports/contact-orders.csv
python3 tools/test_contact_orders.py
lake env lean -DwarningAsError=true --run tools/Clause.lean -- --check-all > .lake/clauses.tsv
python3 tools/test_clauses.py .lake/clauses.tsv
lake env lean -DwarningAsError=true --run tools/Declension.lean -- --check-all > .lake/declension.tsv
python3 tools/test_declension.py .lake/declension.tsv
lake env lean -DwarningAsError=true --run tools/Listen.lean -- --check-all > .lake/listen.tsv
lake env lean -DwarningAsError=true --run tools/Listen.lean -- --check-books > .lake/listen-books.tsv
python3 tools/test_listen.py .lake/listen.tsv .lake/listen-books.tsv
python3 tools/test_borders.py
lake env lean -DwarningAsError=true --run tools/Intent.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/RoleOrders.lean -- --check-all > .lake/role-orders.tsv
python3 tools/test_role_orders.py .lake/role-orders.tsv
lake env lean -DwarningAsError=true --run tools/Story.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Linked.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Simultaneous.lean -- --check-all > .lake/simultaneous.tsv
python3 tools/test_simultaneous.py .lake/simultaneous.tsv
lake env lean -DwarningAsError=true --run tools/Interview.lean -- --check-all > .lake/interview.tsv
python3 tools/test_interview.py .lake/interview.tsv
lake env lean -DwarningAsError=true --run tools/Passes.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Pitch.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/Adjacent.lean -- --check-all
lake env lean -DwarningAsError=true --run tools/ShortGrant.lean
lake env lean -DwarningAsError=true --run tools/DivEdge.lean
lake env lean -DwarningAsError=true --run tools/SutContact.lean
lake env lean -DwarningAsError=true tools/CheckStemEndings.lean
lake env lean -DwarningAsError=true --run tools/NamePool.lean
lake env lean -DwarningAsError=true tools/CheckIASTFinal.lean
lake env lean -DwarningAsError=true --run tools/Ford.lean -- --check-all
