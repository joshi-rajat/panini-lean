import Panini.Derivation.Coreference
import Panini.Derivation.Tatpurusha
import Panini.Grammar.Obliques
import Panini.Integration.FirstVowel
import Panini.Batch.B002
import Panini.Batch.B007
import Panini.Batch.B028
import Panini.Batch.B119
import Panini.Batch.B192

/-!
# Which case readings survive compound formation?

Use an explicit direct dependency between two supplied words. The selected
case is recorded in a suP slot even when the compound loses both endings.
An eligible ordinary construction also emits the expanded phrase, which
retains both slots. An empty list rejects the requested analysis only.
The two fixed-meaning constructions below have no phrase expressing that
meaning. We assume compatible referents and no independent aluk rule.

The lexical samples and readings are from the Kāśikā on 2.1.21–31.
The compound keys are unaccented IAST. Devanāgarī in B019 is used for
its lexical lookup. Surface operations are restricted to the specific
examples and case slots indicated, not arbitrary Sanskrit strings.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.30.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
-/

namespace Panini.Derivation.CaseCompounds

open Batch Grammar
open Tatpurusha (Input Result linked emit phrase compound)
open B027 (Vibhakti)

/-- Two distinct token positions for the examples and controls. -/
def pair (dep head : String) : Input :=
  { dep, head, dependentId := 0, governorId := 1, graph := [(0, 1)] }

def toTag : Vibhakti → B019.CaseTag
  | .acc => .acc | .instr => .instr | .gen => .gen | .dat => .other

def toCase : Vibhakti → B020.Case
  | .acc => .acc | .instr => .ins | .gen => .gen | .dat => .dat

/-- Only the ordinary dependent-first branch is used here. In an analysis
that independently admits a special reverse order, this function is not
an exhaustive listing of orders. -/
def collect (q : Input) (c : Vibhakti) (fs : List B019.Form) : List Result :=
  if linked q then fs.filterMap fun f =>
    match f with
    | .joined .tatpurusa => some (emit q c (some (q.dep, q.head)))
    | .phrase => some (emit q c none)
    | _ => none
  else []

def both (q : Input) (c : Vibhakti) := [compound q c, phrase q c]

-- coverage: 2.1.22 | dependent_exact | All selected dependent constructions feed the tatpuruṣa route, retaining the phrase only for ordinary use.
-- connects: Panini.Batch.B019 | Panini.Derivation.Tatpurusha | dependent_exact | The meaning-specific options determine the presence of stripped ordered stems alongside the original case slots.
theorem dependent_exact (q : Input) (c : Vibhakti) (x : B019.First) (h : B019.Head) :
    collect q c (B019.dependentForms x h) =
      if linked q && B019.eligible x h then
        if x.reading = .ordinary then both q c else [compound q c]
      else [] := by
  have held := (Tatpurusha.ordered_members q c).2.2.2
  cases link : linked q <;> cases ok : B019.eligible x h <;> cases rd : x.reading <;>
    simp [collect, link, B019.dependentForms, B019.options, ok, rd, held, both] <;> rfl

-- coverage: 2.4.71 | internal_or_free | Recover the source case row and the contrast between a compound with both internal endings removed and an expanded two-word reading.
-- connects: Panini.Batch.B018 | Panini.Derivation.Tatpurusha | internal_or_free | Read the case back from the actual nominal affix retained in each analysis.
theorem internal_or_free (q : Input) (c : Vibhakti) :
    (both q c).map (fun r => B018.nominalRow r.dependentWord) =
      [some (Tatpurusha.row c), some (Tatpurusha.row c)] ∧
    (both q c).map Result.members = [some (Tatpurusha.ordered q), none] ∧
    (both q c).Nodup := by
  have h := (B018.nominalColumns (Tatpurusha.row c) q.depNumber).1
  simp [both, compound, phrase, Tatpurusha.dependent, B018.nominalRowSup, h]

/-! ## Time as object extent

We assume the dependent is a time expression. Cells represent successive
parts of its interval and record whether the predicate holds.
The first route accepts an independently established case. This matters
for an incomplete interval with a kta head, as in māsa-pramita. The
second route asks 2.3.5–6 to supply the case from an extent. It cannot
license an incomplete interval even though 2.1.28 can accept one. -/

inductive Temporal where
  | measured | happiness
  deriving DecidableEq, Repr

def Temporal.word : Temporal → String
  | .measured => "pramita"
  | .happiness => "sukha"

def Temporal.head : Temporal → B019.Head
  | .measured => .kta "प्रमित"
  | .happiness => .other "सुख"

def timeCase (q : Input) (t : Temporal) (cells : List Bool) (c : Vibhakti) : List Result :=
  if q.head = t.word then
    collect q c (B019.dependentForms (.duration (toTag c) cells) t.head)
  else []

-- coverage: 2.1.28 | time_exact | An independently licensed accusative and a nonempty time trace suffice with the supplied kta head even across gaps.
-- coverage: 2.1.29 | time_exact | The non-kta head sukha requires coverage throughout the nonempty span.
theorem time_exact (q : Input) (t : Temporal) (cells : List Bool) (c : Vibhakti) :
    timeCase q t cells c =
      if q.head = t.word ∧ linked q = true ∧ c = .acc ∧ cells ≠ [] ∧
          (t = .measured ∨ ∀ b ∈ cells, b = true) then both q c
      else [] := by
  rw [timeCase, dependent_exact]
  by_cases aligned : q.head = t.word
  · rw [if_pos aligned]
    simp only [aligned, true_and]
    cases t <;> cases c <;> simp [B019.eligible, toTag, Temporal.head,
      B019.Head.isKta, B019.First.reading, and_assoc]
  · simp [aligned]

def extent (q : Input) (t : Temporal) (cells : List Bool)
    (ended attained : Bool) : List Result :=
  (B024.measure .time (.extent cells ended attained)).flatMap fun c =>
    match c with
    | .acc => timeCase q t cells .acc
    | .ins => timeCase q t cells .instr
    | _ => []

-- coverage: 2.3.5 | extent_exact | Both compound heads work with a case inferred from a fully covered time extent absent completed attainment.
-- coverage: 2.3.6 | extent_exact | Attainment together with cessation diverts the measure to instrumental, removing this accusative compound route.
-- connects: Panini.Batch.B024 | Panini.Batch.B019 | extent_exact | The very same coverage trace feeds the case and the compound tests. No kta rescue is available at the first step.
theorem extent_exact (q : Input) (t : Temporal) (cells : List Bool)
    (ended attained : Bool) :
    extent q t cells ended attained =
      if q.head = t.word ∧ linked q = true ∧ cells ≠ [] ∧
          (∀ b ∈ cells, b = true) ∧ ¬(ended = true ∧ attained = true)
      then both q .acc else [] := by
  by_cases empty : cells = []
  · simp [extent, B024.measure, B024.guarded, empty]
  by_cases gap : false ∈ cells
  · simp [extent, B024.measure, B024.guarded, gap]
  cases ended <;> cases attained <;>
    simp [extent, B024.measure, B024.guarded, time_exact, empty, gap]

theorem gaps :
    timeCase (pair "māsa" "pramita") .measured [true,false] .acc =
      both (pair "māsa" "pramita") .acc ∧
    timeCase (pair "māsa" "sukha") .happiness [true,false] .acc = [] ∧
    extent (pair "māsa" "pramita") .measured [true,false] false false = [] := by
  exact ⟨rfl, rfl, rfl⟩

/-! ## The two instrumental routes

B020 carries a typed causal relation for 30. All positions come from the
same input used to check dependency. The lexicon here is the finite
sample from that module. In particular vikala is an example of a
deficiency word, not a closed list of synonyms. -/

def asPair (q : Input) (c : Vibhakti) (f : B020.Frame) : B020.Pair :=
  { first := q.dep, second := q.head, leftCase := toCase c, frame := f,
    leftId := q.dependentId, rightId := q.governorId }

inductive Route where
  | qualityOrArtha | listed
  deriving DecidableEq, Repr

def Route.index : Route → Nat
  | .qualityOrArtha => 30
  | .listed => 31

def instrumental (q : Input) (c : Vibhakti) (f : B020.Frame) (r : Route) :=
  collect q c (B019.options .tatpurusa (decide (r.index ∈ B020.grounds (asPair q c f))))

def required (q : Input) (f : B020.Frame) : Route → Prop
  | .qualityOrArtha => q.head = "artha" ∨
      (q.head ∈ ["khaṇḍa","kāṇa"] ∧ f = .causes q.dependentId q.governorId)
  | .listed => q.head ∈ ["pūrva","sadṛśa","sama","ūna","vikala","kalaha",
      "nipuṇa","miśra","ślakṣṇa"]

instance (q : Input) (f : B020.Frame) (r : Route) : Decidable (required q f r) := by
  cases r <;> unfold required <;> infer_instance

theorem ground_iff (q : Input) (c : Vibhakti) (f : B020.Frame) (r : Route) :
    r.index ∈ B020.grounds (asPair q c f) ↔ c = .instr ∧ required q f r := by
  cases r <;> cases c <;>
    simp [B020.mem_grounds, Route.index, B020.caseTest, B020.conditions,
      B020.instrumental, asPair, toCase, required]

-- coverage: 2.1.30 | instrumental_exact | In the two sampled quality words the cause must connect the precise dependent and head. Artha requires no causal link beyond the dependency.
-- coverage: 2.1.31 | instrumental_exact | Exact case, dependency and lexical conditions for two realizations in the nine-head sample.
-- connects: Panini.Batch.B020 | Panini.Derivation.Tatpurusha | instrumental_exact | A supported instrumental reading in the direct dependency graph preserves a free phrase alongside the ordered compound.
theorem instrumental_exact (q : Input) (c : Vibhakti) (f : B020.Frame) (r : Route) :
    instrumental q c f r =
      if linked q = true ∧ c = .instr ∧ required q f r then both q c else [] := by
  have held := (Tatpurusha.ordered_members q c).2.2.2
  cases link : linked q <;> by_cases h : c = .instr ∧ required q f r <;>
    simp [instrumental, collect, link, ground_iff, h, B019.options, held, both]
  exact ⟨(Tatpurusha.ordered_members q .instr).2.2.2, rfl⟩

def comparison (q : Input) :=
  (B027.residualCases q.head false).flatMap fun c => instrumental q c .ordinary .listed

-- coverage: 2.3.72 | comparison_exact | Of the two similarity stems offering an instrumental here only sadṛśa also licenses the 2.1.31 pair. The genitive admits neither by this route.
-- connects: Panini.Batch.B027 | Panini.Batch.B020 | comparison_exact | Intersect optional similarity case assignment with the selected instrumental compound grounds.
theorem comparison_exact (q : Input) :
    comparison q = if linked q = true ∧ q.head = "sadṛśa" then both q .instr else [] := by
  by_cases hs : q.head = "sadṛśa"
  · have h : B027.residualCases q.head false = [.gen,.instr] := by rw [hs]; rfl
    unfold comparison
    rw [h]
    simp [instrumental_exact, required, hs]
  by_cases ht : q.head = "tulya"
  · have h : B027.residualCases q.head false = [.gen,.instr] := by rw [ht]; rfl
    simp [comparison, h, instrumental_exact, required, ht]
  have h : .instr ∉ B027.residualCases q.head false := by
    rw [(B027.similarity_options ..).2]
    simp [hs, ht]
  simp only [comparison, hs, and_false, if_false, List.flatMap_eq_nil_iff]
  intro c hc
  have hne : c ≠ .instr := by rintro rfl; exact h hc
  simp [instrumental_exact, hne]


theorem causal_controls :
    instrumental (pair "śaṅkulā" "khaṇḍa") .instr (.causes 0 1) .qualityOrArtha =
      both (pair "śaṅkulā" "khaṇḍa") .instr ∧
    instrumental (pair "śaṅkulā" "khaṇḍa") .instr (.causes 1 0) .qualityOrArtha = [] ∧
    instrumental (pair "akṣi" "kāṇa") .instr .ordinary .qualityOrArtha = [] ∧
    instrumental (pair "dhānya" "artha") .instr .ordinary .qualityOrArtha =
      both (pair "dhānya" "artha") .instr ∧
    instrumental { pair "kiri" "kāṇa" with graph := [] } .instr (.causes 0 1)
      .qualityOrArtha = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Change the external request to the dative singular after identifying
the construction. A free dependent keeps its own instrumental. In this
sample the ordinary short-a dative and instrumental are shared across
masculine and neuter. We use the latter's inflection engine for both. -/
def purvaDative (c : Vibhakti) :=
  (instrumental (pair "māsa" "pūrva") c .ordinary .listed).flatMap fun r =>
    let expanded := r.members.isNone
    (B002.outputs (.purva .fixedByLimit) .dative [.instrumental expanded]).filterMap fun
      | .ya => some (if expanded then
          [Obliques.form "mās" .instr .sg, Obliques.form "pūrv" .dat .sg]
        else [Obliques.form "māsapūrv" .dat .sg])
      | _ => none

-- coverage: 1.1.30 | purva_dative | The case supported by 2.1.31 gives ordinary dative inflection in both joined and expanded forms of the time comparison.
-- connects: Panini.Batch.B002 | Panini.Grammar.Obliques | purva_dative | The construction on each path decides whether ordinary singular dative morphology is available.
theorem purva_dative (c : Vibhakti) :
    purvaDative c = (if c = .instr then [["māsapūrvāya"], ["māsena", "pūrvāya"]] else []) ∧
    B002.outputs (.purva .fixedByLimit) .dative [] = [.smai] := by
  cases c <;> exact ⟨rfl, rfl⟩

/-! ## Ordinary accusative objects and the reproach construction -/

/-- Keep the independent order options for joined forms and restore
one expanded phrase when the ordinary construction authorizes it. -/
def object (q : Input) (k : Coreference.Kta) (c : Vibhakti) : List (Option B022.Members) :=
  if q.head = k.entry.key ∧ linked q = true then
    (Coreference.candidates q.dep k (toCase c)).map some ++
      (if .phrase ∈ B019.dependentForms (.nominal (toTag c)) (.kta k.entry.deva)
       then [none] else [])
  else []

-- coverage: 2.1.24 | object_exact | The seven participles simultaneously license a compound and its expanded phrase, excluding four other kta entries in the lexicon.
-- coverage: 2.2.4 | object_exact | For prāpta or āpanna an additional head-first analysis accompanies the ordinary order and the single phrase alternative.
-- connects: Panini.Derivation.Coreference | Panini.Batch.B019 | object_exact | Compare the order enumerator on an IAST lemma with the free phrase policy on its matching Devanāgarī key.
theorem object_exact (q : Input) (k : Coreference.Kta) (c : Vibhakti) :
    object q k c =
      if q.head = k.entry.key ∧ linked q = true ∧ c = .acc ∧ k ∈ Coreference.seven then
        [some (q.dep, q.head)] ++
          (if k = .prapta ∨ k = .apanna then [some (q.head, q.dep)] else []) ++ [none]
      else [] := by
  have h : (.phrase ∈ B019.dependentForms (.nominal (toTag c)) (.kta k.entry.deva)) ↔
      c = .acc ∧ k ∈ Coreference.seven := by
    cases c <;> cases k <;> decide
  have hc : toCase c = .acc ↔ c = .acc := by cases c <;> decide
  by_cases a : q.head = k.entry.key
  · cases b : linked q <;>
      simp [object, a, b, Coreference.candidates_eq, hc, h] <;> split <;>
        simp_all only [if_true, if_false, List.map_nil, List.map_cons, List.nil_append,
          List.cons_append] <;> split <;> rfl
  · simp [object, a]

def couch (c : Vibhakti) (reproach : Bool) :=
  collect (pair "khaṭvā" "ārūḍha") c
    (B019.dependentForms (.khatva (toTag c) reproach) (.kta "आरूढ"))

def couchStem (c : Vibhakti) (reproach : Bool) :=
  ((couch c reproach).filterMap Result.members).flatMap fun p =>
    if p = ("khaṭvā", "ārūḍha") then
      ["khaṭv" ++ Integration.FirstVowel.render (B128.homogeneous [] .a .long .a .long []) ++ "rūḍha"]
    else []

-- coverage: 2.1.26 | couch_exact | The specialized disparaging reading has a compound without a phrase alternative. The literal reading receives nothing via this rule.
-- coverage: 6.1.101 | couch_exact | The two long ā vowels coalesce after the internal accusative ending is removed.
-- connects: Panini.Batch.B019 | Panini.Batch.B128 | couch_exact | Only the contracted stem of the joined reproach reading survives.
theorem couch_exact (c : Vibhakti) (r : Bool) :
    couch c r = (if c = .acc ∧ r = true then [compound (pair "khaṭvā" "ārūḍha") c]
      else []) ∧ couchStem c r = (if c = .acc ∧ r = true then ["khaṭvārūḍha"] else []) := by
  cases c <;> cases r <;> exact ⟨rfl, rfl⟩

/-! ## Indeclinable first members

Use two attested participles. Treat their kta analysis as an input and
reject a parse without it. The case and number of a purely formal suP
play no part in selecting the compound. The unjoined output lists
separate tokens before external sandhi. For svayam we stop at 8.3.23,
before any further optional nasal assimilation.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
-/

inductive Particle where
  | self | half
  deriving Repr, DecidableEq

def Particle.first : Particle → B019.First
  | .self => .svayam | .half => .sami

def Particle.word : Particle → String
  | .self => "svayam" | .half => "sāmi"

def Particle.key : Particle → String
  | .self => "विलीन" | .half => "कृत"

def Particle.base : Particle → String
  | .self => "vilīn" | .half => "kṛt"

def Particle.initial : Particle → List String
  | .half => ["sāmi"]
  | .self =>
    (B192.nasals B192.ordinary [] .labial (.glide .v) []).filterMap fun
      | .anusvara => some "svayaṃ"
      | _ => none

def particle (p : Particle) (kta : Bool) (c : B031.Case) (n : B031.Num) :=
  let head := if kta then B019.Head.kta p.key else .other p.key
  let last := Obliques.form p.base .nom .sg
  (B019.dependentForms p.first head).flatMap fun
    | .joined .tatpurusa =>
      if (B031.internal .inPratipadika (.sup c n)).visible "suP" = [] then
        p.initial.map fun x => [x ++ last]
      else []
    | .phrase =>
      (B031.external .simpleAvyaya (.sup c n)).map fun a =>
        [p.word] ++ a.visible "suP" ++ [last]
    | _ => []

-- coverage: 2.1.25 | particle_exact | The svayam and vilīna reading gives a joined singular neuter form and an unjoined counterpart independently of any formal case.
-- coverage: 2.1.27 | particle_exact | With kṛta, sāmi gives the two half-completion alternatives, both lost if the kta analysis is withheld.
-- coverage: 2.4.82 | particle_exact | Free indeclinables have no visible suP throughout the seven cases and three numbers in the samples.
-- coverage: 8.3.23 | particle_exact | Svayam at the internal word boundary before v gives anusvāra at this stage.
-- connects: Panini.Batch.B019 | Panini.Batch.B031 | particle_exact | Contrast internal deletion and independent indeclinable deletion for the same formal suffix.
-- connects: Panini.Batch.B192 | Panini.Grammar.Obliques | particle_exact | First-member nasal replacement and neuter head inflection yield the joined svayaṃvilīnam.
theorem particle_exact (p : Particle) (kta : Bool) (c : B031.Case) (n : B031.Num) :
    particle p kta c n =
      if kta then match p with
        | .self => [["svayaṃvilīnam"],["svayam","vilīnam"]]
        | .half => [["sāmikṛtam"],["sāmi","kṛtam"]]
      else [] := by
  cases p <;> cases kta <;> rfl

/-! ## External river names

These three left members are attested in the proper-name construction.
Use the final long vowel of gaṅgā as the input to neuter shortening.
The resulting short-a stem takes am in the nominative singular slot.
Contraction uses the first vowel of the junction and keeps final m.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.83.htm
-/

inductive NamePart where
  | unmatta | lohita | krsna
  deriving DecidableEq, Repr

def NamePart.key : NamePart → String
  | .unmatta => "unmatta" | .lohita => "lohita" | .krsna => "kṛṣṇa"

def riverName (p : NamePart) (external name : Bool) :=
  let f := if external then B019.Sense.external name else .description
  (B019.grouping (B119.numeral p.key) .river f).flatMap fun
    | .joined .avyayibhava =>
      (B028.genders .avyayibhava (.other .fem)).flatMap fun
        | .neuter =>
          let stem := B007.realize (.compound .simple .simple) .neuter true .none
            p.key (.bare "gaṅg" .longA)
          (B031.external (.avyayibhava stem .river) (.sup .nom .sg)).filterMap fun
            | .replaceAm =>
              let j := Integration.FirstVowel.amJunction (String.mk stem.toList.dropLast)
                .a .short
              some (String.join (j.surface j.left))
            | _ => none
        | _ => []
    | _ => []

-- coverage: 2.1.21 | river_exact | Three non-numeral first members with gaṅgā yield only the compound under an external proper-name reading.
-- coverage: 2.4.18 | river_exact | Neuter assignment enables final long ā shortening for the sampled external names.
-- coverage: 2.4.83 | river_exact | The shortened avyayībhāva receives am in the nominative singular and the two short vowels share one slot.
-- connects: Panini.Batch.B019 | Panini.Batch.B028 | river_exact | A non-numeral external name enters neuter inflection via its compound type.
-- connects: Panini.Batch.B007 | Panini.Batch.B031 | river_exact | The shortened final determines whether am survives after the river compound.
theorem river_exact (p : NamePart) (external name : Bool) :
    riverName p external name =
      if external && name then [p.key ++ "gaṅgam"] else [] := by
  cases p <;> cases external <;> cases name <;> rfl

/-! ## Counting herds

B019 keeps the two analyses. Only a joined dvigu proceeds to the
compound-final suffix. Compare its eligibility test with B119's actual
suffix and stem, before specializing to the two attested neuter
collectives. The other histories are tests of suffix selection only.
For the inflected words we take internal suP loss. One countable unit
is the whole specified group of cattle.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.92.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.17.htm
-/

def cattle (w : String) := B019.grouping (B119.numeral w) .cattle .aggregate

def cattleStems (w : String) (h : B119.History) :=
  (cattle w).filterMap fun
    | .joined .dvigu =>
      match B119.derive { first := w, construction := .collectiveDvigu, history := h } .go with
      | some (.tac, stem) => some (w ++ stem)
      | _ => none
    | _ => none

-- coverage: 2.1.23 | cattle_exact | The joined cattle dvigu inherits the tatpuruṣa condition on ṭac, with the free phrase kept separately.
-- coverage: 5.4.92 | cattle_exact | A recognized numeral yields the gava member except under secondary suffix elision. Internal suP loss does not prevent it.
-- connects: Panini.Batch.B019 | Panini.Batch.B119 | cattle_exact | The independent ṭac eligibility predicate matches the presence of a realized compound stem for all four histories.
theorem cattle_exact (w : String) (h : B119.History) :
    cattleStems w h =
      (if B119.numeral w = true ∧ h ≠ .taddhitaLuk then [w ++ "gava"] else []) ∧
    ((cattle w).any (B019.cowTac .cattle (h == .taddhitaLuk)) = true ↔
      cattleStems w h ≠ []) ∧
    (.phrase ∈ cattle w ↔ B119.numeral w = true) := by
  unfold cattleStems cattle
  cases h <;> cases B119.numeral w <;>
    simp [B019.grouping, B019.options, B019.cowTac, B019.Form.isTatpurusa,
      B119.derive, B119.choose, B119.acTest, B119.tacTest, B119.tacLocal,
      B119.Construction.tat, B119.Construction.dvigu] <;> rfl

inductive Herd where
  | five | ten
  deriving Repr, DecidableEq

def Herd.word : Herd → String
  | .five => "pañca" | .ten => "daśa"

def Herd.size : Herd → Nat
  | .five => 5 | .ten => 10

def herdForms (g : Herd) (total : Nat) :=
  (cattleStems g.word .supLuk).filterMap fun stem => do
    let n ← B027.agreement {} (.dvigu g.size) total
    let v := match n with
      | .singular => B063.Count.sg | .dual => .du | .plural => .pl
    return Obliques.form (String.mk stem.toList.dropLast) .nom v

-- coverage: 2.4.1 | herd_number | In the two collective cattle compounds agreement counts entire herds, with no form at zero copies.
-- coverage: 2.4.17 | herd_number | Use the neuter inflection of pañcagava and daśagava for one or more copies of the collective.
-- connects: Panini.Batch.B027 | Panini.Grammar.Obliques | herd_number | The number of whole groups selects the nominative ending of the neuter stem.
-- connects: Panini.Batch.B119 | Panini.Grammar.Obliques | herd_number | Inflect the gava result of compound-final ṭac after actual suP loss.
theorem herd_number (g : Herd) (copies : Nat) :
    herdForms g (copies * g.size) =
      match copies with
      | 0 => []
      | 1 => [g.word ++ "gavam"]
      | 2 => [g.word ++ "gave"]
      | _ + 3 => [g.word ++ "gavāni"] := by
  have hs : 2 ≤ g.size := by cases g <;> decide
  unfold herdForms
  simp only [B027.collective_count {} g.size copies hs]
  match copies with
  | 0 | 1 | 2 | _ + 3 => cases g <;> rfl

theorem herd_controls :
    herdForms .five 10 = ["pañcagave"] ∧ herdForms .ten 10 = ["daśagavam"] ∧
    herdForms .five 6 = [] ∧ cattleStems "kṛṣṇa" .supLuk = [] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Inversion also covers totals that are not a multiple of the group
size. The singular surface recovers the precise inner cardinal. -/
theorem herd_inverse (g : Herd) (total : Nat) :
    (herdForms g total ≠ [] ↔ 0 < total ∧ total % g.size = 0) ∧
    (g.word ++ "gavam" ∈ herdForms g total ↔ total = g.size) := by
  by_cases h : total % g.size = 0
  · have ht : total = (total / g.size) * g.size := by
      simpa [h, Nat.mul_comm] using (Nat.mod_add_div total g.size).symm
    simp only [h, and_true]
    rw [ht, herd_number]
    generalize total / g.size = n
    cases g <;> match n with
      | 0 | 1 | 2 => decide
      | k + 3 =>
        simp [Herd.size, Herd.word]
        omega
  · have hne : total ≠ g.size := by rintro rfl; simp at h
    have hs : 2 ≤ g.size := by cases g <;> decide
    simp [herdForms, B027.agreement, B027.groupSize, hs, h, hne]

/-- The positive duration example from 2.1.29. In the expanded phrase
muhūrta is masculine accusative and sukha neuter nominative. Print
tokens before any external sandhi. -/
def happiness (cells : List Bool) :=
  (extent (pair "muhūrta" "sukha") .happiness cells false false).flatMap fun x =>
    if x.members.isSome then [[Obliques.form "muhūrtasukh" .nom .sg]]
    else (Integration.FirstVowel.amForms "muhūrt" .a .short .masc).map fun a =>
      [a, Obliques.form "sukh" .nom .sg]

-- connects: Panini.Integration.FirstVowel | Panini.Grammar.Obliques | happiness_exact | The separate temporal accusative survives only on the expanded path under full coverage.
theorem happiness_exact (cells : List Bool) :
    happiness cells = if cells ≠ [] ∧ ∀ b ∈ cells, b = true then
      [["muhūrtasukham"], ["muhūrtam","sukham"]] else [] := by
  have lnk : linked (pair "muhūrta" "sukha") = true := rfl
  have key : (pair "muhūrta" "sukha").head = Temporal.happiness.word := rfl
  simp only [happiness, extent_exact, lnk, key, true_and, Bool.false_eq_true,
    and_false, not_false_eq_true, and_true]
  split <;> rfl

end Panini.Derivation.CaseCompounds
