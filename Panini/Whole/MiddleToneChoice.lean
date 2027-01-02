import Panini.Certified.CompoundPitch
import Panini.Certified.AccentRemainders
import Panini.Whole.Pass

/-!
# When can the ending of a compound take the accent?

We use the readings and examples of `CompoundPitch` (6.2.55–57,
61–63, 69–73, 79–80, 87–89, 93–95, 97–98 and 102), and
`AccentRemainders` (6.1.223 and 169). See Puṣpā Kāśikā under
[6.2](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/)
and [6.1](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/).

Two already analysed members have IAST lexical identities and SLP1
spellings at the accent stage. Supplied information includes compound
licensing, uses, derivational histories, technical vṛddha, lexical
pitches and any outer case ending. We check vowel alignment separately
on each member. We assume no vowel loss or fusion across the cuts.
Output is one primary pitch per vowel, before dependent pitch rules.

Only the cited proposals compete here. The ordinary contour is built
afresh on the joined stem by 6.1.223. We query optional retention on
its lexical alternative only. This makes the input beats' prior fields
irrelevant. On declining, the actual compound default is used. We
leave overlaps of optional and mandatory families, and *disagreeing*
mandatory assignments, outside this comparison. For a monosyllabic
first member the two mandatory placements agree, recorded once as
initial. No further relative strength between special rules is assumed.

The compound contour, including the result of declining an option, is
then split at the member boundary. This gives the actual last-member
input for 6.1.169. In particular an acute lexical head in isolation
cannot supply its own prior after the pitch has moved to the left.
-/

namespace Panini.Whole.MiddleToneChoice
open Panini.Certified Panini.Batch
open CompoundPitch
open B132 (nuclei Pattern acute lows)

/-! ## Three families of proposals at one boundary -/

def retain (b : Boundary) : Bool :=
  let test := fun g => applyPitch .lexical true g ⟨b, score b .lexical⟩
  test gold || test newStatus || test (apposition ["katara","katama"]) ||
    test continuous || test (byArtisan "grāma") || test praised

def Retention (b : Boundary) :=
  (b.y.key = "dhana" ∧ b.measures = some .gold) ∨
  (b.x.key = "prathama" ∧ b.sense = .recent) ∨
  (b.form = .karmadharaya ∧ (b.x.key = "katara" ∨ b.x.key = "katama")) ∨
  (b.sense = .continual ∧ b.secondAffix = .kta) ∨
  (b.x.key = "grāma" ∧ b.secondSense = .artisan) ∨
  (b.x.key = "rājan" ∧ b.secondSense = .artisan ∧ b.intent = .praise ∧
    (b.form = .karmadharaya ∨ b.form = .genitive))

theorem retain_iff (b : Boundary) : retain b = true ↔ Retention b := by
  simp only [retain, Bool.or_eq_true, exactGold.iff_spec, exactRecent.iff_spec,
    exactWhich.iff_spec, exactContinual.iff_spec, exactVillage.iff_spec,
    exactPraised.iff_spec, Allow, realizes_iff, or_true, and_true, Retention, or_assoc]

def first (b : Boundary) : Bool :=
  let q : Query := ⟨b, score b .initial⟩
  let test := fun g => applyPitch .initial false g q
  test blame || test brewing || test food || test analogy || test (withUse .aka .livelihood) ||
    (test ordinaryNin || test comparedNin) || test prastha ||
    test (withHead mala "prastha") || test city

def Initial (b : Boundary) :=
  (b.intent = .disparagement ∧ (b.secondSense = .lineage ∨ b.secondSense = .student ∨
    b.y.key = "māṇava" ∨ b.y.key = "brāhmaṇa")) ∨
  (b.link = .ingredient ∧ b.y.key = "maireya") ∨
  (b.firstSense = .food ∧ b.link = .purpose) ∨
  (b.link = .secondModel ∧ (b.y.key = "go" ∨ b.y.key = "biḍāla" ∨
    b.y.key = "siṃha" ∨ b.y.key = "saindhava")) ∨
  (b.secondAffix = .aka ∧ Employment.livelihood ∈ b.uses) ∨
  (b.secondAffix = .nin ∧ (b.link = .firstModel → b.bareSoundMeaning = true)) ∨
  (b.y.key = "prastha" ∧ b.vrddha = false ∧ b.x.key ∉ karki) ∨ Mala b ∨
  (b.y.key = "nagara" ∧ b.region ≠ .north ∧ b.x.key ≠ "mahat" ∧ b.x.key ≠ "nava")

theorem first_iff (b : Boundary) : first b = true ↔ Initial b := by
  unfold first
  dsimp only
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, nin_combined]
  simp only [Bool.or_eq_true, exactBlame.iff_spec, exactIngredient.iff_spec,
    exactFood.iff_spec, exactAnalogy.iff_spec, exactWork.iff_spec, exactPrastha.iff_spec,
    exactMala.iff_spec, exactCity.iff_spec, Assign, realizes_iff, and_true, Used,
    Initial, or_assoc]

def last (b : Boundary) : Bool :=
  let test := fun g => applyPitch .final false g ⟨b, score b .final⟩
  test allQuality || test namedGroup || test kumari || test rite || test assembly ||
    test (withHead ["kusūla","kūpa","kumbha","śālā"] "bila")

def Final (b : Boundary) :=
  (b.x.key = "sarva" ∧ b.sense = .quality ∧ b.whole = true) ∨
  (b.named = true ∧ (b.y.key = "giri" ∨ b.y.key = "nikāya")) ∨
  (b.y.key = "kumārī" ∧ b.sense = .age) ∨
  (b.sense = .rite ∧ b.dviguHead = true) ∨
  (b.y.key = "sabhā" ∧ b.gender = .neuter ∧ b.genderSource = .prescribed) ∨
  (b.y.key = "bila" ∧ (b.x.key = "kusūla" ∨ b.x.key = "kūpa" ∨
    b.x.key = "kumbha" ∨ b.x.key = "śālā"))

theorem last_iff (b : Boundary) : last b = true ↔ Final b := by
  simp only [last, Bool.or_eq_true, exactEntirety.iff_spec, exactMountain.iff_spec,
    exactAge.iff_spec, exactRite.iff_spec, exactHall.iff_spec, exactHole.iff_spec,
    Assign, realizes_iff, and_true, Final, or_assoc]

/-! ## Compatibility and the ordinary accent -/

structure Input where
  b : Boundary
  left : String
  right : String
  built : AccentRemainders.Built := .elsewhere
  ending : String := ""
  caseNo : Nat := 0

def Input.base (i : Input) := i.left ++ i.right

def Aligned (i : Input) :=
  nuclei i.left = i.b.x.all.length ∧ nuclei i.right = i.b.y.all.length

theorem width (i : Input) : nuclei i.base = nuclei i.left + nuclei i.right := by
  simp [Input.base, nuclei, List.filter_append]

theorem positive {i : Input} (h : Aligned i) :
    0 < nuclei i.left ∧ 0 < nuclei i.right ∧ 0 < nuclei i.base := by
  rw [width, h.1, h.2]
  simp [Member.all]
  omega

def defaultStem (i : Input) := acute (nuclei i.base - 1) 0

def ordinary (i : Input) : AccentRemainders.Samasa :=
  ⟨⟨{base := i.base}, defaultStem i⟩, i.built, i.right, []⟩

def check (i : Input) : Bool :=
  nuclei i.left == i.b.x.all.length && nuclei i.right == i.b.y.all.length &&
    AccentRemainders.compound (ordinary i)

def Valid (i : Input) := Aligned i ∧ i.built ≠ .simplex

theorem check_iff (i : Input) : check i = true ↔ Valid i := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, AccentRemainders.exactCompound.iff_spec]
  change Aligned i ∧ _ ↔ _
  refine and_congr_right fun h => ?_
  have pos := (positive h).2.2
  have ok : AccentBases.BeforeSuffix (ordinary i).q := by
    refine ⟨Nat.ne_of_gt pos, ?_, ?_⟩ <;>
      simp only [AccentBases.size, ordinary, defaultStem, show nuclei "" = 0 by rfl,
        Nat.add_zero]
    · omega
    · congr 1
      omega
  rw [AccentRemainders.Compound, and_iff_left ok]
  change (i.built = .nityaHeading ∨ i.built = .elsewhere) ↔ _
  cases i.built <;> decide

def Compatible (b : Boundary) :=
  (Retention b → ¬Initial b ∧ ¬Final b) ∧ (Initial b → Final b → b.x.tail = [])

def compatible (b : Boundary) : Bool :=
  (!(retain b && (first b || last b))) &&
    (!(first b && last b) || b.x.tail.isEmpty)

theorem compatible_iff (b : Boundary) : compatible b = true ↔ Compatible b := by
  have neg (x : Bool) : (!x) = true ↔ ¬ x = true := by cases x <;> decide
  simp only [compatible, Bool.and_eq_true, neg, Bool.or_eq_true, retain_iff, first_iff,
    last_iff, List.isEmpty_iff, Compatible]
  simp only [not_and, not_or]
  refine and_congr_right fun _ => ?_
  by_cases f : Initial b <;> by_cases l : Final b <;> simp [f, l]

def Admissible (i : Input) := Valid i ∧ Compatible i.b

def choose (i : Input) : List Accent :=
  if check i && compatible i.b then
    if first i.b then [.initial]
    else if last i.b then [.final]
    else if retain i.b then [.lexical, .earlier] else [.earlier]
  else []

def Selected (b : Boundary) : Accent → Prop
  | .initial => Initial b
  | .final => ¬Initial b ∧ Final b
  | .lexical => Retention b
  | .earlier => ¬Initial b ∧ ¬Final b

theorem choose_iff (i : Input) (a : Accent) :
    a ∈ choose i ↔ Admissible i ∧ Selected i.b a := by
  classical
  have test : (check i && compatible i.b) = true ↔ Admissible i := by
    rw [Bool.and_eq_true, check_iff, compatible_iff, Admissible]
  simp only [choose, test, first_iff, last_iff, retain_iff]
  by_cases ok : Admissible i
  · by_cases h : Retention i.b
    · obtain ⟨u,v⟩ := ok.2.1 h
      cases a <;> simp [Selected, ok, h, u, v]
    · by_cases f : Initial i.b <;> by_cases l : Final i.b <;>
        cases a <;> simp [Selected, ok, h, f, l]
  · simp [ok]

/-! ## Reading the right member from the realized contour -/

def translate : Pitch → B132.Tone
  | .low => .low
  | .high => .udatta
  | .svarita => .svarita

def contour (i : Input) (a : Accent) : Pattern :=
  if a = .earlier then defaultStem i else (score i.b a).map translate

def leftTier (i : Input) : Accent → Pattern
  | .lexical => i.b.x.all.map (translate ∘ Beat.lexical)
  | .initial => acute 0 (nuclei i.left - 1)
  | .final => acute (nuclei i.left - 1) 0
  | .earlier => lows (nuclei i.left)

def rightTier (i : Input) : Accent → Pattern
  | .earlier => acute (nuclei i.right - 1) 0
  | _ => lows (nuclei i.right)

private theorem silence_eq (xs : List Beat) :
    (silence xs).map translate = lows xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change B132.Tone.low :: (silence xs).map translate = _
    rw [ih, List.length_cons, B132.lows, B132.lows, List.replicate_succ]

theorem contour_eq {i : Input} (h : Aligned i) (a : Accent) :
    contour i a = leftTier i a ++ rightTier i a := by
  have pos := (positive h).2.1
  have x : nuclei i.left - 1 = i.b.x.tail.length := by simp [h.1, Member.all]
  cases a with
  | lexical =>
    simp [contour, score, leftTier, rightTier, silence_eq, h.2]
  | initial =>
    simp [contour, score, leftTier, rightTier, silence_eq, x, h.2, translate,
      B132.acute, B132.lows]
  | final =>
    simp [contour, score, leftTier, rightTier, silence_eq, x, h.2, translate,
      B132.acute, B132.lows]
  | earlier =>
    have split : nuclei i.base - 1 = nuclei i.left + (nuclei i.right - 1) := by
      rw [width]
      omega
    simp [contour, leftTier, rightTier, defaultStem, split, B132.acute,
      B132.lows, ← List.append_assoc]

theorem agreement {i : Input} (h : Aligned i) :
    contour i .initial = contour i .final ↔ i.b.x.tail = [] := by
  rw [contour_eq h, contour_eq h]
  simp only [leftTier, rightTier, List.append_cancel_right_eq, h.1, Member.all,
    List.length_cons, Nat.add_sub_cancel]
  constructor
  · intro e
    have idx := congrArg (List.idxOf B132.Tone.udatta) e
    rw [(B132.one_peak ..).2.1, (B132.one_peak ..).2.1] at idx
    exact List.length_eq_zero_iff.mp idx.symm
  · intro e
    rw [e]
    rfl

theorem left_count {i : Input} (h : Aligned i) (a : Accent) :
    (leftTier i a).length = nuclei i.left := by
  have pos := (positive h).1
  cases a <;> simp [leftTier, h.1, Member.all, B132.acute, B132.lows]

theorem heard {i : Input} (h : Aligned i) (a : Accent) :
    (contour i a).drop (nuclei i.left) = rightTier i a := by
  rw [contour_eq h]
  exact (left_count h a) ▸ List.drop_left

def endingTier (i : Input) := acute (nuclei i.base + nuclei i.ending - 1) 0

def inflected (i : Input) (p : Pattern) : AccentRemainders.Samasa :=
  ⟨⟨{base := i.base, ending := i.ending, caseNo := i.caseNo}, endingTier i⟩,
    i.built, i.right, p.drop (nuclei i.left)⟩

def mobile (i : Input) (a : Accent) :=
  AccentRemainders.obliqueChoice (inflected i (contour i a))

def Environment (i : Input) :=
  i.built = .elsewhere ∧ nuclei i.right = 1 ∧ AccentBases.Oblique i.caseNo ∧
    nuclei i.ending ≠ 0

theorem mobile_iff {i : Input} (h : Aligned i) (a : Accent) :
    mobile i a = true ↔ Environment i ∧ a = .earlier := by
  have pos := (positive h).2.2
  have ult : AccentBases.Ult (inflected i (contour i a)).q := by
    simp only [AccentBases.Ult, AccentBases.Peak, AccentBases.size, inflected, endingTier]
    constructor
    · omega
    · congr 1
      omega
  rw [mobile, AccentRemainders.exactObliqueChoice.iff_spec, AccentRemainders.ObliqueChoice]
  simp only [ult, or_true, and_true]
  by_cases one : nuclei i.right = 1
  · cases a <;> simp [inflected, heard h, rightTier, one, Environment, B132.acute, B132.lows]
  · simp [inflected, one, Environment]

/-! ## Full contours and inversion -/

def finish (i : Input) (a : Accent) : List Pattern :=
  let unchanged := contour i a ++ lows (nuclei i.ending)
  if mobile i a then [unchanged, endingTier i] else [unchanged]

def run (i : Input) : List (Accent × Pattern) :=
  (choose i).flatMap fun a => (finish i a).map (Prod.mk a)

def Reading (i : Input) (a : Accent) (t : Pattern) :=
  t = leftTier i a ++ rightTier i a ++ lows (nuclei i.ending) ∨
  (Environment i ∧ a = .earlier ∧
    t = acute (nuclei i.left + nuclei i.right + nuclei i.ending - 1) 0)

def Derives (i : Input) (a : Accent) (t : Pattern) :=
  Admissible i ∧ Selected i.b a ∧ Reading i a t

theorem finish_iff {i : Input} (h : Aligned i) (a : Accent) (t : Pattern) :
    t ∈ finish i a ↔ Reading i a t := by
  unfold finish
  dsimp only
  split
  · rename_i m
    obtain ⟨e, rfl⟩ := (mobile_iff h a).mp m
    simp [Reading, e, contour_eq h, endingTier, width]
  · rename_i m
    have blocked := mt (mobile_iff h a).mpr m
    simp [Reading, contour_eq h, ← and_assoc, blocked]

-- connects: Panini.Certified.CompoundPitch | Panini.Certified.AccentRemainders | run_iff | The realized right member governs the optional oblique peak after retention or reassignment competes with the compound default.
theorem run_iff (i : Input) (a : Accent) (t : Pattern) :
    (a,t) ∈ run i ↔ Derives i a t := by
  simp only [run, List.mem_flatMap, List.mem_map, Prod.mk.injEq, choose_iff]
  constructor
  · rintro ⟨a',⟨h,s⟩,t',f,rfl,rfl⟩
    exact ⟨h,s,(finish_iff h.1.1 _ _).mp f⟩
  · rintro ⟨h,s,f⟩
    exact ⟨a,⟨h,s⟩,t,(finish_iff h.1.1 a t).mpr f,rfl,rfl⟩

theorem progress (i : Input) : Admissible i ↔ ∃ a t, Derives i a t := by
  constructor
  · intro h
    have grant : ∃ a, Selected i.b a := by
      by_cases f : Initial i.b
      · exact ⟨.initial,f⟩
      by_cases l : Final i.b
      · exact ⟨.final,f,l⟩
      exact ⟨.earlier,f,l⟩
    obtain ⟨a,g⟩ := grant
    exact ⟨a,_,h,g,.inl rfl⟩
  · rintro ⟨_,_,h,_⟩
    exact h

def grammar : Pass Input Accent Pattern where
  accepts := Admissible
  allows := Derives
  run := run
  checked := run_iff
  progress := progress

theorem complete (i : Input) (t : Pattern) :
    t ∈ grammar.outputs i ↔ ∃ a, Derives i a t :=
  grammar.realizes _ _

theorem count {i : Input} {t : Pattern} (h : t ∈ grammar.outputs i) :
    t.length = nuclei i.base + nuclei i.ending := by
  obtain ⟨a,ok,_,rfl | ⟨_,_,rfl⟩⟩ := (complete i t).mp h
  · have y := (positive ok.1.1).2.1
    rw [List.length_append, List.length_append, left_count ok.1.1, width]
    cases a <;> simp [rightTier, B132.acute, B132.lows] <;> omega
  · have pos := (positive ok.1.1).2.2
    rw [width] at pos
    rw [(B132.one_peak ..).1, width]
    omega

/-- Observe a final high without access to any derivation trace. If the
ending has a vowel, only the ordinary branch can have fed that reading.
In particular the existence of a retention option never precludes it. -/
theorem ending_iff (i : Input) (v : nuclei i.ending ≠ 0) :
    (∃ t ∈ grammar.outputs i, t.getLast? = some .udatta) ↔
    Admissible i ∧ ¬Initial i.b ∧ ¬Final i.b ∧ Environment i := by
  constructor
  · rintro ⟨t,m,e⟩
    obtain ⟨a,ok,s,r⟩ := (complete i t).mp m
    rcases r with rfl | ⟨env,rfl,_⟩
    · obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero v
      simp [eq, B132.lows, List.replicate_succ'] at e
    · exact ⟨ok,s.1,s.2,env⟩
  · rintro ⟨ok,f,l,env⟩
    refine ⟨_, (complete i _).mpr ⟨.earlier,ok,⟨f,l⟩,.inr ⟨env,rfl,rfl⟩⟩,?_⟩
    simp [B132.acute, B132.lows]

private theorem different {i : Input} (h : Aligned i) :
    contour i .lexical ≠ contour i .earlier := by
  intro eq
  have same := congrArg (fun p : Pattern => (p.drop (nuclei i.left)).getLast?) eq
  simp [heard h, rightTier, h.2, Member.all, B132.acute, B132.lows,
    List.replicate_succ'] at same

private theorem distinct_ending {i : Input} (e : Environment i) (a : Accent) :
    contour i a ++ lows (nuclei i.ending) ≠ endingTier i := by
  intro eq
  have same := congrArg List.getLast? eq
  obtain ⟨n,v⟩ := Nat.exists_eq_succ_of_ne_zero e.2.2.2
  simp [endingTier, v, B132.acute, B132.lows, List.replicate_succ'] at same

/-- Exactly three *distinct* contours when both options are available.
Only one of the two stem readings can split again at the outer ending. -/
theorem alternatives (i : Input) :
    (grammar.outputs i).Nodup ∧ (grammar.outputs i).length ≤ 3 ∧
    ((grammar.outputs i).length = 3 ↔ Admissible i ∧ Retention i.b ∧ Environment i) := by
  classical
  have project : grammar.outputs i = (choose i).flatMap (finish i) := by
    simp [Pass.outputs, grammar, run, List.map_flatMap, Function.comp_def]
  rw [project]
  have test : (check i && compatible i.b) = true ↔ Admissible i := by
    rw [Bool.and_eq_true, check_iff, compatible_iff, Admissible]
  simp only [choose, test, first_iff, last_iff, retain_iff]
  by_cases ok : Admissible i
  · have h := ok.1.1
    by_cases r : Retention i.b
    · obtain ⟨f,l⟩ := ok.2.1 r
      by_cases e : Environment i
      · simp [finish, mobile_iff h, ok, r, f, l, e, different h, distinct_ending e]
      · simp [finish, mobile_iff h, ok, r, f, l, e, different h]
    · by_cases e : Environment i
      · by_cases f : Initial i.b <;> by_cases l : Final i.b <;>
          simp [finish, mobile_iff h, ok, r, f, l, e, distinct_ending e]
      · by_cases f : Initial i.b <;> by_cases l : Final i.b <;>
          simp [finish, mobile_iff h, ok, r, f, l, e]
  · simp [ok]

/-! ## Controls

Dvisuvarṇa-dhana, the two nāpita examples, mālā-prastha and
śālā-bila follow the cited local witnesses. Parama-vāc with ā
follows the 6.1.169 witness. Changes to the parses, substituted
heads or dependents and artificial overlaps test the analysis.
They carry no separate claim of attestation.
-/

private def dim : Beat := ⟨.low,.low⟩
private def high : Beat := ⟨.high,.low⟩

private def wealth : Input :=
  { left := "dvisuvarRa", right := "Dana"
    b := { x := ⟨"dvisuvarṇa",dim,[dim,dim,high]⟩, y := ⟨"dhana",high,[dim]⟩
           form := .bahuvrihi, measures := some .gold } }

theorem measure :
    run wealth = [(.lexical,[.low,.low,.low,.udatta,.low,.low]),
                  (.earlier,[.low,.low,.low,.low,.low,.udatta])] ∧
    run {wealth with b.measures := some .other} =
      [(.earlier,[.low,.low,.low,.low,.low,.udatta])] := by
  exact ⟨rfl,rfl⟩

private def barber : Input :=
  { left := "grAma", right := "nApita"
    b := { x := ⟨"grāma",high,[dim]⟩, y := ⟨"nāpita",high,[dim,dim]⟩,
           form := .genitive, secondSense := .artisan } }

private def royal := {barber with left := "rAja", b.x.key := "rājan"}

theorem artisan :
    run barber = [(.lexical,[.udatta,.low,.low,.low,.low]),
                  (.earlier,[.low,.low,.low,.low,.udatta])] ∧
    run royal = [(.earlier,[.low,.low,.low,.low,.udatta])] ∧
    run {royal with b.intent := .praise} = run barber := by
  exact ⟨rfl,rfl,rfl⟩

private def garland : Input :=
  { left := "mAlA", right := "prasTa"
    b := { x := ⟨"mālā",dim,[high]⟩, y := ⟨"prastha",high,[dim]⟩, vrddha := true } }

private def hollow : Input :=
  { left := "SAlA", right := "bila"
    b := { x := ⟨"śālā",high,[dim]⟩, y := ⟨"bila",high,[dim]⟩ } }

theorem placements :
    prastha garland.b = false ∧
    run garland = [(.initial,[.udatta,.low,.low,.low])] ∧
    run {garland with left := "dAkzi", b.x.key := "dākṣi"} =
      [(.earlier,[.low,.low,.low,.udatta])] ∧
    run hollow = [(.final,[.low,.udatta,.low,.low])] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def speech : Input :=
  { left := "parama", right := "vAc", caseNo := 3, ending := "A"
    b := { x := ⟨"parama",dim,[dim,high]⟩, y := ⟨"vāc",high,[]⟩ } }

private def which := {speech with left := "katara", b.x.key := "katara", b.form := .karmadharaya}

theorem three_readings :
    run speech = [(.earlier,[.low,.low,.low,.udatta,.low]),
                  (.earlier,[.low,.low,.low,.low,.udatta])] ∧
    run which = [(.lexical,[.low,.low,.udatta,.low,.low]),
                 (.earlier,[.low,.low,.low,.udatta,.low]),
                 (.earlier,[.low,.low,.low,.low,.udatta])] ∧
    run {which with built := .nityaHeading} =
      [(.lexical,[.low,.low,.udatta,.low,.low]),(.earlier,[.low,.low,.low,.udatta,.low])] ∧
    run {which with b.form := .genitive} = run speech := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def comparison : Input :=
  { left := "tfRa", right := "go", caseNo := 3, ending := "A"
    b := { x := ⟨"tṛṇa",dim,[high]⟩, y := ⟨"go",high,[]⟩, link := .secondModel } }

theorem direction :
    run comparison = [(.initial,[.udatta,.low,.low,.low])] ∧
    run {comparison with b.link := .firstModel} =
      [(.earlier,[.low,.low,.udatta,.low]),(.earlier,[.low,.low,.low,.udatta])] := by
  exact ⟨rfl,rfl⟩

private def overlap :=
  {barber with
    right := "leKaka", b.y.key := "lekhaka", b.secondAffix := .aka,
    b.uses := [.livelihood]}

theorem rejected :
    retain overlap.b = true ∧ first overlap.b = true ∧ run overlap = [] ∧
    run {wealth with left := "str"} = [] ∧
    run {speech with built := .simplex} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.MiddleToneChoice
