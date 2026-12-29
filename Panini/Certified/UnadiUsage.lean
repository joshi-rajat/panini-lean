import Panini.RuleExact

/-!
# Uṇādi and time, 3.3.1–3

Reading the [Kāśikā](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/), with the
[Padamañjarī](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः)
on the two directions of inference under 1 and the mixed sources of
the gami series under 3. For 3 also see the
[Nyāsa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.3.htm).
The separate [Uṇādipāṭha with Kaumudī examples](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/dhAtu-pratyaya-vidhiH/kRt/uNAdi-pAThaH/)
illustrates the kind of independent evidence used in 1 and 2.
I follow the derivational account adopted in these comments. There
is also an analysis treating the words as underived prātipadikas,
discussed by [Puṣpā Dīkṣita](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/dhAtu-prakriyA/articles/dIxita-puShpA/3_kRdanta-prakaraNa/137_tRtIyAdhyAye_tRtIya_pAda/).

The question here is which **use of a primary suffix after a verbal
base** receives sanction. The separate text gives root classes and
suffixes. It need not give every root, suffix or operation. Conversely
a formally imaginable combination need not have currency. I take
bahulam distributively, requiring the evidence of an established
designation, whether from the exemplified inventory itself, Vedic
usage or conventional speech. For past time the Kāśikā explicitly
requires evidence of the retrospective interpretation. These are
positive tests, conditional on a full source for the site. Missing
evidence yields no sanction here, never a universal prohibition.

For 1 and 2, supply citations from accepted usage in the Uṇādi
inquiry. These include the lexical exemplifications of the lessons
and the residual inherited names whose formation still needs to be
explained (the Padamañjarī on yan na padārthaviśeṣasamuttham).
The corpus is not a raw list of all nouns. In particular an already
accounted-for ordinary derivative cannot be supplied as an unexplained
name to justify a second etymology from a chance resemblance. The
inventory itself only gives technical affixes and their base classes.

The lexicographer supplies the dhātu (including homonym identity),
preverbs, lexical sense with its naming status, and the event of the
verbal paraphrase. The intervals are semantic input, with a unit of
time coarse enough for the intended reading, including generic
present. The citation contains the whole normalized stem, an
independent morphological boundary in characters and diagnostics.
It has no prescribed suffix, temporal label or decision. As usual in
comparing analysed stems, inflection is removed, junctions undone
and suffix material restored to its post-it form. Root allomorphy,
including anomalous operations, stays visible. Different possible
segmentations or interpretations supply distinct citations.
The split and the source's etymology are critical assumptions.
Kāraka assignments, general accent rules and the derivation of the
allomorphs are separate from these three rules.
-/

namespace Panini.Certified.UnadiUsage

inductive Time where
  | past | present | future
  deriving DecidableEq

structure Event where
  start : Nat
  duration : Nat
  now : Nat

def time (e : Event) : Time :=
  if e.start + e.duration < e.now then .past
  else if e.now < e.start then .future else .present

def At (e : Event) : Time → Prop
  | .past => e.start + e.duration < e.now
  | .present => e.start ≤ e.now ∧ e.now ≤ e.start + e.duration
  | .future => e.now < e.start

theorem time_iff (e : Event) (t : Time) : time e = t ↔ At e t := by
  cases t <;> by_cases h : e.start + e.duration < e.now <;>
    by_cases g : e.now < e.start <;> simp [time,At,h,g] <;> omega

structure Base where
  preverbs : List String
  root : String
  deriving DecidableEq

inductive Use where
  | traditional (sense : String)
  | otherName (sense : String)
  | description (sense : String)
  deriving DecidableEq

structure Context where
  base : Base
  use : Use
  deriving DecidableEq

/-- A lesson of the independent Uṇādi collection. Use one row per
reading of its qualifications at this site, including any special
preverbs. For example sarvadhātubhyo manin has universal domain.
A suffix is identified by its residue and ordered technical markers.
History here is relative to the chosen inventory and its recension. -/
structure Suffix where
  residue : String
  markers : List Char
  deriving DecidableEq

inductive Domain where
  | allRoots
  | specified (bases : List Base)

structure Lesson where
  domain : Domain
  affix : Suffix

structure Sources where
  lessons : List Lesson
  /-- Independently recognized realizations of verbal bases. -/
  bases : List (Base × String)

/-- A diagnostic for k is the otherwise unexplained blocking of
guṇa in the Padamañjarī's reconstruction of ṛ-phiḍa and ṛ-phiḍḍa.
It presupposes that other explanations of that blocking have been
excluded. Other marker identities come from a separate analysis
of effects or direct upadeśa. A merely unchanged vowel by itself
is insufficient. -/
inductive Diagnostic where
  | blockedGuna
  | identified (it : Char)

def marker : Diagnostic → Char
  | .blockedGuna => 'k'
  | .identified m => m

structure Citation where
  gloss : Context
  event : Event
  stem : List Char
  boundary : Nat
  evidence : List Diagnostic

inductive Route where
  | taught | newBase | newAffix
  deriving DecidableEq

inductive Bearer where
  | suffix | root | wholeWord
  deriving DecidableEq

structure Analysis where
  base : Base
  left : String
  krt : Suffix
  route : Route
  bearer : Bearer
  sense : Time
  deriving DecidableEq

def Analysis.stem (a : Analysis) := a.left ++ a.krt.residue

def applies (b : Base) : Domain → Bool
  | .allRoots => true
  | .specified bs => bs.contains b

def Covers (b : Base) : Domain → Prop
  | .allRoots => True
  | .specified bs => b ∈ bs

theorem applies_iff (b : Base) (d : Domain) : applies b d = true ↔ Covers b d := by
  cases d <;> simp [applies,Covers]

/-- The second path starts with a recognized ending and infers its
combination with a different base. The third starts with a recognized
base and infers the remaining material as suffix. Inference is limited
to inherited names (anādiprayukta), following the Padamañjarī. -/
def trace (s : Sources) (x : Context) (left : String) (f : Suffix) : Option Route :=
  let rows := s.lessons.filter fun l => l.affix == f
  if rows.any (fun l => applies x.base l.domain) then some .taught
  else match x.use with
  | .traditional _ =>
    if !rows.isEmpty then some .newBase
    else if s.bases.contains (x.base,left) then some .newAffix else none
  | _ => none

def Listed (s : Sources) (x : Context) (f : Suffix) :=
  ∃ l ∈ s.lessons, l.affix = f ∧ Covers x.base l.domain

def Known (s : Sources) (f : Suffix) :=
  ∃ l ∈ s.lessons, l.affix = f

def RouteSpec (s : Sources) (x : Context) (left : String) (f : Suffix) : Route → Prop
  | .taught => Listed s x f
  | .newBase => (∃ p, x.use = .traditional p) ∧ Known s f ∧ ¬ Listed s x f
  | .newAffix => (∃ p, x.use = .traditional p) ∧ (x.base,left) ∈ s.bases ∧ ¬ Known s f


theorem trace_iff (s : Sources) (x : Context) (left : String) (f : Suffix) (r : Route) :
    trace s x left f = some r ↔ RouteSpec s x left f r := by
  let rows := s.lessons.filter (fun l => l.affix == f)
  have ha : rows.any (fun l => applies x.base l.domain) = true ↔ Listed s x f := by
    simp [rows,List.any_eq_true,applies_iff,Listed,and_assoc]
  have hn : (!rows.isEmpty) = true ↔ Known s f := by
    rw [Bool.not_eq_true',List.isEmpty_eq_false_iff_exists_mem]
    simp [rows,Known]
  have hk : Listed s x f → Known s f := by
    rintro ⟨l,hm,he,_⟩
    exact ⟨l,hm,he⟩
  unfold trace
  dsimp only
  by_cases h : Listed s x f
  · rw [if_pos (ha.mpr h)]
    cases r <;> simp [RouteSpec,h,hk h]
  rw [if_neg (mt ha.mp h)]
  cases hu : x.use
  · dsimp only
    by_cases k : Known s f
    · rw [if_pos (hn.mpr k)]
      cases r <;> simp [RouteSpec,h,k,hu]
    · rw [if_neg (mt hn.mp k)]
      cases r <;> simp [RouteSpec,h,k,hu] <;> split <;> simp_all
  · cases r <;> simp [RouteSpec,h,hu]
  · cases r <;> simp [RouteSpec,h,hu]

def readStem (s : Sources) (x : Context) (t : Time) (c : Citation) : Option Analysis :=
  if c.gloss == x && time c.event == t && c.boundary ≤ c.stem.length then
    let left := String.mk (c.stem.take c.boundary)
    let f := Suffix.mk (String.mk (c.stem.drop c.boundary)) (c.evidence.map marker)
    (trace s x left f).map fun r => ⟨x.base,left,f,r,.suffix,t⟩
  else none

/-- The declarative test goes in the other direction, checking that a
proposed base followed by this suffix exactly accounts for the citation. -/
def Attested (s : Sources) (x : Context) (t : Time) (c : Citation) (a : Analysis) :=
  c.gloss = x ∧ At c.event t ∧
  c.stem = a.left.toList ++ a.krt.residue.toList ∧ c.boundary = a.left.toList.length ∧
  a.krt.markers = c.evidence.map marker ∧
  RouteSpec s x a.left a.krt a.route ∧
  a.base = x.base ∧ a.bearer = .suffix ∧ a.sense = t

theorem readStem_iff (s : Sources) (x : Context) (t : Time) (c : Citation) (a : Analysis) :
    readStem s x t c = some a ↔ Attested s x t c a := by
  unfold readStem
  have hv : (c.gloss == x && time c.event == t && c.boundary ≤ c.stem.length) = true ↔
      c.gloss = x ∧ At c.event t ∧ c.boundary ≤ c.stem.length := by
    simp [time_iff,and_assoc]
  constructor
  · split
    · rename_i h'
      have h := hv.mp h'
      intro eq
      obtain ⟨r,hr,rfl⟩ := Option.map_eq_some'.mp eq
      exact ⟨h.1,h.2.1,(List.take_append_drop _ _).symm,
        (List.length_take_of_le h.2.2).symm,rfl,(trace_iff ..).mp hr,rfl,rfl,rfl⟩
    · simp
  · rintro ⟨hg,ht,hw,hb,hm,hr,ha,hf,he⟩
    have hl : c.boundary ≤ c.stem.length := by rw [hw,hb,List.length_append]; omega
    rw [if_pos (hv.mpr ⟨hg,ht,hl⟩),hb,hw,List.take_left,List.drop_left]
    rw [← hm]
    have h := (trace_iff ..).mpr hr
    rw [show Suffix.mk (String.mk a.krt.residue.toList) a.krt.markers = a.krt from rfl,
      show String.mk a.left.toList = a.left from rfl]
    dsimp only
    rw [h]
    simp [← ha,← hf,← he]


structure Query where
  sources : Sources
  citations : List Citation
  context : Context
  event : Event
  proposed : Analysis

def support (q : Query) (t : Time) :=
  time q.event == t &&
    (q.citations.filterMap (readStem q.sources q.context t)).contains q.proposed

def Supported (q : Query) (t : Time) :=
  At q.event t ∧ ∃ c ∈ q.citations, Attested q.sources q.context t c q.proposed

theorem support_iff (q : Query) (t : Time) : support q t = true ↔ Supported q t := by
  simp [support,Supported,time_iff,List.mem_filterMap,readStem_iff]

def named : Use → Bool
  | .description _ => false
  | _ => true

def presentUse (q : Query) := named q.context.use && support q .present

def PresentSpec (q : Query) :=
  ((∃ p, q.context.use = .traditional p) ∨ (∃ p, q.context.use = .otherName p)) ∧
  Supported q .present

def pastUse (q : Query) := support q .past

def PastSpec (q : Query) := Supported q .past

/-!
Small **test fixtures**, independent of the general algorithms. The
first lesson uses all eight bases in the Kāśikā's opening example.
The second is hṛṣer ulac. The Kaumudī gives caṭula under bahulam
there. The third, sarvadhātubhyo manin, supplies an instructive
contrast between the range of a suffix and its attested past uses.
For manin the markers here are the final i and n, leaving man.
The Padamañjarī on 3.3.1 supplies the reconstruction from ṛ.
-/

private def un : Suffix := ⟨"u",['ṇ']⟩
private def ulac : Suffix := ⟨"ula",['c']⟩
private def manin : Suffix := ⟨"man",['i','n']⟩
private def materials : Sources :=
  ⟨[⟨.specified (["kṛ","vā","pā","ji","mi","svad","sādh","aś"].map
       (fun r => ⟨[],r⟩)),un⟩,
    ⟨.specified [⟨[],"hṛṣ"⟩],ulac⟩,
    ⟨.allRoots,manin⟩],
    [(⟨[],"ṛ"⟩,"ṛ")]⟩

private def now : Event := ⟨1,2,2⟩
private def before : Event := ⟨0,1,2⟩

private def sample (root meaning stem : String) (cut : Nat)
    (signals : List Diagnostic) (e : Event) (left : String) (f : Suffix)
    (r : Route) (t : Time) : Query :=
  let x := Context.mk ⟨[],root⟩ (.traditional meaning)
  ⟨materials,[⟨x,e,stem.toList,cut,signals⟩],x,e,⟨x.base,left,f,r,.suffix,t⟩⟩

private def karu := sample "kṛ" "artisan" "kāru" 3 [.identified 'ṇ'] now "kār" un .taught .present
private def catula := sample "caṭ" "caṭula" "caṭula" 3 [.identified 'c'] now
  "caṭ" ulac .newBase .present
private def rphida := sample "ṛ" "ṛphiḍa" "ṛphiḍa" 1 [.blockedGuna] now
  "ṛ" ⟨"phiḍa",['k']⟩ .newAffix .present

private def retrospective (root name left : String) :=
  sample root name name left.toList.length [.identified 'i',.identified 'n']
    before left manin .taught .past

private def vartman := retrospective "vṛt" "vartman" "vart"
private def carman := retrospective "car" "carman" "car"
private def bhasman := retrospective "bhas" "bhasman" "bhas"

private def regloss (q : Query) (u : Use) :=
  let x := {q.context with use := u}
  {q with context := x, citations := q.citations.map fun (c : Citation) => {c with gloss := x}}

private def asDescription (q : Query) := regloss q (.description "incidental activity")

-- coverage: 3.3.1 | exactPresent | Sanction a present naming use with the recovered post-root uṇādi suffix, distinguishing taught combinations, additional bases and inferred suffixes.
-- reading: 3.3.1 | exactPresent | Kāśikā retaining present and saṃjñā, with Padamañjarī on bahulam and inference confined to inherited names. | Separate Uṇādi lessons, recognizable allomorphs and normalized citations with lexical gloss, boundary, marker diagnostics and event interval. Proposed derivation and context. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactPresent : RuleExact "3.3.1" presentUse PresentSpec := by
  refine ⟨?_,⟨karu,by decide⟩,⟨asDescription karu,by decide⟩⟩
  intro q
  rw [presentUse,Bool.and_eq_true,support_iff]
  cases h : q.context.use <;> simp [PresentSpec,h,named]

-- coverage: 3.3.2 | exactPast | Extend the post-root uṇādi sanction to a past interpretation precisely with corresponding retrospective usage.
-- reading: 3.3.2 | exactPast | Kāśikā on dṛśyante requiring a corresponding past use. Api adds this reading to the preceding one. No new naming test for taught suffixes, with inference still confined to inherited names. | Independent Uṇādi and allomorph inventories, citations with contexts, boundaries, marker diagnostics and the relative time of their verbal paraphrases. Proposed derivation and context. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactPast : RuleExact "3.3.2" pastUse PastSpec := by
  exact ⟨fun q => support_iff q .past,⟨vartman,by decide⟩,
    ⟨{vartman with citations := []},by decide⟩⟩


/-- Api preserves the original permission on the same evidence.
The same contextualized event cannot be both present and past. -/
theorem combined (q : Query) :
    (presentUse q || pastUse q) = true ↔
      (PresentSpec q ∧ ¬ PastSpec q) ∨ (PastSpec q ∧ ¬ PresentSpec q) := by
  have h : PresentSpec q → ¬ PastSpec q := by
    intro hp hb
    exact Nat.not_lt_of_le hp.2.1.2 hb.1
  rw [Bool.or_eq_true,exactPresent.iff_spec,exactPast.iff_spec]
  constructor
  · rintro (hp | hb)
    · exact .inl ⟨hp,h hp⟩
    · exact .inr ⟨hb,fun hp => h hp hb⟩
  · exact fun h' => h'.imp And.left And.left

theorem threePaths :
    presentUse karu = true ∧ presentUse catula = true ∧ presentUse rphida = true ∧
    presentUse (regloss catula (.otherName "new designation")) = false ∧
    presentUse {catula with sources := ⟨[],[]⟩} = false ∧
    presentUse {catula with proposed := {catula.proposed with route := .taught}} = false ∧
    presentUse {rphida with sources := {materials with bases := []}} = false ∧
    presentUse {rphida with proposed := {rphida.proposed with krt := ⟨"phiḍa",[]⟩}} = false ∧
    presentUse {karu with proposed := {karu.proposed with left := "kar"}} = false ∧
    presentUse {karu with citations := []} = false ∧
    presentUse (asDescription catula) = false := by decide

private def retime (q : Query) (e : Event) (t : Time) :=
  {q with event := e, proposed := {q.proposed with sense := t}}

theorem pastControls :
    pastUse carman = true ∧ pastUse bhasman = true ∧
    pastUse (retime karu before .past) = false ∧
    presentUse (retime vartman now .present) = false ∧
    pastUse {carman with citations := bhasman.citations} = false ∧
    pastUse {carman with proposed := {carman.proposed with krt := ⟨"ma",['i','n']⟩}} = false ∧
    pastUse {vartman with proposed := {vartman.proposed with bearer := .root}} = false ∧
    pastUse {vartman with citations := vartman.citations.map fun (c : Citation) =>
      {c with boundary := 10}} = false := by decide

/-- A retrospective gloss is necessary even with the same root,
the right normalized word and the universal manin instruction. -/
theorem eventContrast :
    pastUse {vartman with citations := vartman.citations.map fun (c : Citation) =>
      {c with event := now}} = false ∧
    pastUse {vartman with event := now} = false ∧
    pastUse {vartman with proposed := {vartman.proposed with sense := .present}} = false ∧
    pastUse {vartman with citations := (retrospective "vṛt" "vartman" "vart").citations} = true := by
  decide


/-!
## Bhaviṣyati gamyādayaḥ

For 3 I take the Puṣpā text (āyāyī in the ninth position) and
its explicit anadyatana supplement. The future indication resides
in the pratyaya. It retains the action of the prakṛti. In particular
the rule does not first modify gam to a future stem or turn the
whole derivative into a synonym of 'future'. What is sanctioned is
a temporal use of an independently formed word. For that reason the
input includes an actual kṛt analysis. As the Padamañjarī explains,
some have Uṇādi suffixes and some have Aṣṭādhyāyī suffixes. The
pinned inheritance of uṇādayaḥ cannot serve as an exclusive test.
Alternative derivations of a word (e.g. pratiyogin) are left intact.

All ten Kāśikā words are included by their verbal bases and normalized
stems. The lexical key is the word in that derivation, with homonymy
resolved in the base. The ādi expression is read as a lexical series.
For any further items use the same test of identity against separately
transmitted lists headed by gamin. Lists contain only lexical data,
with no time, application conditions, or proposals. An empty additional
inventory gives just the ten cited words. This interface assumes an
independent source for any further members, without asserting that
there are further members or that arbitrary in-stems qualify.

The second use of bhaviṣyati is as heading. The Kāśikā expressly
continues it in 4 and 15 and ends it at 16. The check concerns the
heading contributed at a subsequent rule, before that rule's more
specific conditions. In particular it does not decide between lṛṭ
and luṭ. The rule's own direct contribution is tested separately.
-/

inductive Kind where
  | unadi | otherKrt | ting | secondary
  deriving DecidableEq

structure Word where
  base : Base
  left : String
  affix : Suffix
  source : Kind
  deriving DecidableEq

abbrev Key := Base × String

def Word.key (w : Word) : Key := (w.base, w.left ++ w.affix.residue)

structure Series where
  first : Key
  others : List Key

def gamin : Key := (⟨[],"gam"⟩,"gamin")

def quoted : List Key :=
  [gamin, (⟨["ā"],"gam"⟩,"āgāmin"), (⟨["pra"],"sthā"⟩,"prasthāyin"),
   (⟨["prati"],"rudh"⟩,"pratirodhin"), (⟨["prati"],"budh"⟩,"pratibodhin"),
   (⟨["prati"],"yudh"⟩,"pratiyodhin"), (⟨["prati"],"yuj"⟩,"pratiyogin"),
   (⟨["prati"],"yā"⟩,"pratiyāyin"), (⟨["ā"],"yā"⟩,"āyāyin"),
   (⟨[],"bhū"⟩,"bhāvin")]

def further (lists : List Series) :=
  (lists.filter fun l => l.first == gamin).flatMap Series.others

def inSeries (lists : List Series) (w : Word) :=
  (w.source == .unadi || w.source == .otherKrt) &&
    ((w.affix.residue == "in" && quoted.contains w.key) ||
      (further lists).contains w.key)

def Cited (k : Key) :=
  k = (⟨[],"gam"⟩,"gamin") ∨ k = (⟨["ā"],"gam"⟩,"āgāmin") ∨
  k = (⟨["pra"],"sthā"⟩,"prasthāyin") ∨
  k = (⟨["prati"],"rudh"⟩,"pratirodhin") ∨
  k = (⟨["prati"],"budh"⟩,"pratibodhin") ∨
  k = (⟨["prati"],"yudh"⟩,"pratiyodhin") ∨
  k = (⟨["prati"],"yuj"⟩,"pratiyogin") ∨
  k = (⟨["prati"],"yā"⟩,"pratiyāyin") ∨
  k = (⟨["ā"],"yā"⟩,"āyāyin") ∨ k = (⟨[],"bhū"⟩,"bhāvin")

def Member (lists : List Series) (w : Word) :=
  (w.source = .unadi ∨ w.source = .otherKrt) ∧
  ((w.affix.residue = "in" ∧ Cited (w.base,w.left ++ "in")) ∨
   ∃ s ∈ lists, s.first = gamin ∧ (w.base,w.left ++ w.affix.residue) ∈ s.others)

theorem inSeries_iff (lists : List Series) (w : Word) :
    inSeries lists w = true ↔ Member lists w := by
  have hq (k : Key) : k ∈ quoted ↔ Cited k := by
    simp [quoted,gamin,Cited]
  have hf (k : Key) :
      k ∈ further lists ↔ ∃ s ∈ lists, s.first = gamin ∧ k ∈ s.others := by
    simp [further,List.mem_flatMap,and_assoc]
  by_cases h : w.affix.residue = "in" <;>
    simp only [inSeries,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,
      beq_iff_eq,hq,hf,Word.key,Member] <;> simp [h]

structure Location where
  chapter : Nat
  quarter : Nat
  rule : Nat
  deriving DecidableEq

inductive Request where
  | direct (lexicon : List Series) (word : Word) (event : Event)
  | inheritAt (site : Location)

inductive Outcome where
  | construe (word : Word) (bearer : Bearer) (sense : Time)
  | transmit (site : Location) (heading : Time)
  deriving DecidableEq

def futureEffect : Request → Option Outcome
  | .direct lex w e =>
    if time e == .future && inSeries lex w then some (.construe w .suffix .future) else none
  | .inheritAt site =>
    if site.chapter == 3 && site.quarter == 3 && 4 ≤ site.rule && site.rule ≤ 15
    then some (.transmit site .future) else none

def futureUse (q : Request × Outcome) := futureEffect q.1 == some q.2

def FutureSpec : Request × Outcome → Prop
  | (.direct lex w e,out) =>
    e.now < e.start ∧ Member lex w ∧ out = .construe w .suffix .future
  | (.inheritAt s,out) =>
    s.chapter = 3 ∧ s.quarter = 3 ∧ 3 < s.rule ∧ s.rule < 16 ∧ out = .transmit s .future

private def gami : Word := ⟨⟨[],"gam"⟩,"gam",⟨"in",['i']⟩,.unadi⟩
private def later : Event := ⟨25,1,1⟩

-- coverage: 3.3.3 | exactFuture | Assign future force to the suffix of gami-series words, including later-day reference, and carry the future heading through 3.3.15.
-- reading: 3.3.3 | exactFuture | Puṣpā Kāśikā with anadyatana supplement and Padamañjarī on the mixed lexical sources. The ten citations include āyāyin. The heading ceases at 3.3.16. | Independently analysed word, any further transmitted lexical lists keyed by their first item, event timing and proposed construal, or the downstream address and proposed heading. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactFuture : RuleExact "3.3.3" futureUse FutureSpec := by
  refine ⟨?_,⟨(.direct [] gami later,.construe gami .suffix .future),by decide⟩,
    ⟨(.direct [] gami later,.construe gami .root .future),by decide⟩⟩
  rintro ⟨req,out⟩
  cases req with
  | direct lex w e =>
    simp only [futureUse,futureEffect,FutureSpec,beq_iff_eq]
    split
    · rename_i h
      simp only [Bool.and_eq_true,beq_iff_eq,time_iff,inSeries_iff,At] at h
      simp [h.1,h.2,eq_comm]
    · rename_i h
      simp only [Bool.and_eq_true,beq_iff_eq,time_iff,inSeries_iff,At] at h
      simp
      exact fun ht hm _ => h ⟨ht,hm⟩
  | inheritAt s =>
    simp only [futureUse,futureEffect,FutureSpec,beq_iff_eq]
    split
    · rename_i h
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      have l : 3 < s.rule := by omega
      have u : s.rule < 16 := by omega
      simp [h.1.1.1,h.1.1.2,l,u,eq_comm]
    · rename_i h
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      simp
      omega


/-- No constraint of same day survives in the nominal clause.
The supplied boundary may mark the end of today. -/
theorem beyondToday (lex : List Series) (w : Word) (e : Event) (endToday : Nat)
    (h1 : e.now ≤ endToday) (h2 : endToday < e.start) :
    futureEffect (.direct lex w e) = some (.construe w .suffix .future) ↔ Member lex w := by
  simpa [futureUse,FutureSpec,Nat.lt_of_le_of_lt h1 h2] using
    exactFuture.iff_spec (.direct lex w e,.construe w .suffix .future)

private def inheritFuture (s : Location) :=
  futureUse (.inheritAt s,.transmit s .future)

theorem scopeControls :
    inheritFuture ⟨3,3,4⟩ = true ∧ inheritFuture ⟨3,3,15⟩ = true ∧
    inheritFuture ⟨3,3,3⟩ = false ∧ inheritFuture ⟨3,3,16⟩ = false ∧
    inheritFuture ⟨3,2,10⟩ = false ∧ inheritFuture ⟨4,3,10⟩ = false ∧
    futureUse (.inheritAt ⟨3,3,4⟩,.transmit ⟨3,3,4⟩ .present) = false := by decide

/-- These use ini and the ṇini account. The markers recorded are
those of the affix itself. The additional ṇit treatment of ini
after ā-gam and bhū is reflected in the supplied allomorphs. -/
private def ini (pre : List String) (root left : String) : Word :=
  ⟨⟨pre,root⟩,left,⟨"in",['i']⟩,.unadi⟩
private def nini (pre : List String) (root left : String) : Word :=
  ⟨⟨pre,root⟩,left,⟨"in",['ṇ','i']⟩,.otherKrt⟩

private def futureReading (w : Word) :=
  futureUse (.direct [] w later,.construe w .suffix .future)

theorem citedSeries :
    futureReading gami = true ∧ futureReading (ini ["ā"] "gam" "āgām") = true ∧
    futureReading (nini ["pra"] "sthā" "prasthāy") = true ∧
    futureReading (nini ["prati"] "rudh" "pratirodh") = true ∧
    futureReading (nini ["prati"] "budh" "pratibodh") = true ∧
    futureReading (nini ["prati"] "yudh" "pratiyodh") = true ∧
    futureReading (nini ["prati"] "yuj" "pratiyog") = true ∧
    futureReading (nini ["prati"] "yā" "pratiyāy") = true ∧
    futureReading (nini ["ā"] "yā" "āyāy") = true ∧
    futureReading (ini [] "bhū" "bhāv") = true := by decide

theorem lexicalControls :
    futureReading (ini ["ā"] "gam" "āgam") = false ∧
    futureReading (ini [] "gam" "āgām") = false ∧
    futureReading (ini [] "gam" "gamiṣy") = false ∧
    futureReading {gami with source := .ting} = false ∧
    futureReading {gami with source := .secondary} = false ∧
    futureUse (.direct [] gami now,.construe gami .suffix .future) = false ∧
    futureUse (.direct [] gami later,.construe gami .wholeWord .future) = false ∧
    futureUse (.direct [] gami later,.construe gami .suffix .past) = false ∧
    futureUse (.direct [] gami later,.construe (ini ["ā"] "gam" "āgām") .suffix .future) = false := by
  decide

/-- An uncited member needs the right lexical series, even for a
well-formed kṛt word with future reference. -/
theorem furtherMember (w : Word) (other : Key) (h : ¬Cited w.key)
    (k : w.source = .unadi ∨ w.source = .otherKrt) :
    futureReading w = false ∧
    (futureUse (.direct [⟨other,[w.key]⟩] w later,.construe w .suffix .future) = true ↔
      other = gamin) := by
  have hn : ¬(w.affix.residue = "in" ∧ Cited (w.base,w.left ++ "in")) := by
    rintro ⟨he,hc⟩
    exact h (by simpa [Word.key,he] using hc)
  rw [futureReading,← Bool.not_eq_true,exactFuture.iff_spec,exactFuture.iff_spec]
  simp [FutureSpec,Member,hn,k,Word.key,later]

end Panini.Certified.UnadiUsage
