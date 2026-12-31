import Panini.Certified.NominalUsage
import Panini.Whole.YuVuStem
import Panini.Whole.Nominal

/-!
# Two ways to displace khal and the two sites for ṇ

In the ordinary language a direct dur or su construction can express the
object of transitive knowing (jñā), seeing (dṛś), enduring (mṛṣ) or holding
(dhṛ). The caller supplies the lexical sense, the linked adverb and its
force, the presence of a second companion, the requested role and the
external agreement features. The four entries are simple and non-motion.
The interface takes dur before the voiced onsets here. No other preverb,
additional affix, competing special sense, pitch or external junction.
Only the ordinary masculine and neuter short-a paradigms at pause.

The Kāśikā distinguishes the force of each adverb, the exception on ā
and the bhāṣā supplement for five other verbs. Follow the Nyāsa under
130 for the last grant. The cited durdarśana and durmarṣaṇa contrast
the two sibilants. The su series is a prediction of these readings.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.126.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.128.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.130.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.70.htm
For the two other adjectival readings see the dictionary entries
* https://www.wisdomlib.org/definition/durjnana
* https://www.wisdomlib.org/definition/durdhara

Assume the usual free ārdhadhātuka analysis, nasal y in the recitation
of yuc and the ordinary internal junction. For marker treatment see
Derivation.Markers. Grade, contraction and the two nasal scans follow
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm

The four roots are outside PlaceNames.effort. YuVuStem supplies only
a phone reader. Neither its ci/lū pairs nor its ec expansion recur.
Unlike the preverb and anīyar problem of CompoundN, the first n here
is supplied by yuc itself. Its dental or retroflex realization then
blocks transmission to the inflection. Khal leaves a live r in dhara.

Three bounded local tests, one marked citation, one grade and one
root/suffix contact, then at most one ordinary nominal request. All
scans are structural on finite strings or lists. Cardinality is an
input to column selection, never a recursion or fuel parameter.
-/

namespace Panini.Whole.YucName

open Batch Certified Derivation Grammar Integration
open ActionRelations (Sense Support)
open VerbAlternation (Text)
open B008 (Phone oral)

inductive Root where | know | see | endure | hold
  deriving DecidableEq

def key : Root → String
  | .know => "jñā" | .see => "dṛś" | .endure => "mṛṣ" | .hold => "dhṛ"

inductive Cue where | su | dur
  deriving DecidableEq

def Cue.text : Cue → String
  | .su => "su" | .dur => "dur"

structure Input where
  root : Root
  cue : Cue
  force : NominalUsage.Force
  companion : Support := .none
  role : Sense := .object
  gender : Paradigm.Gender := .masc
  cas : B063.Case := .nom
  count : Nat := 1

def Fits (x : Input) :=
  x.role = .object ∧
  ((x.cue = .dur ∧ x.force = .difficult) ∨
   (x.cue = .su ∧ x.force = .lightEffort)) ∧ x.companion = .none

def Domain (x : Input) := Fits x ∧ 0 < x.count

def facts : NominalUsage.Force → List ActionRelations.Fact
  | .difficult => [.difficulty]
  | .lightEffort => [.ease]
  | _ => []

def frame (x : Input) : ActionRelations.Input :=
  {key := key x.root, sounds := key x.root, sense := x.role, transitive := true
   gender := if x.gender == .masc then .masc else .neut
   left := {adverb := if x.cue == .dur then .dur else .su, companion := x.companion}
   facts := facts x.force}

def ask (x : Input) (a : ActionRelations.Suffix) : ActionRelations.Query :=
  ⟨frame x,(frame x).left,(frame x).sounds,ActionRelations.add a⟩

def general (x : Input) :=
  ActionRelations.applyOne ActionRelations.easeTest .khal .ordinary (ask x .khal)

def vocalic (x : Input) :=
  ActionRelations.applyOne ActionRelations.longYucTest .yuc .ordinary (ask x .yuc)

/-- In the bhāṣā arm no citation is used. Supplying an empty register
makes the independence of the positive lexical list explicit. -/
def lexical (x : Input) :=
  NominalUsage.issue NominalUsage.extension .yuc ⟨ask x .yuc,⟨"","",[]⟩⟩

theorem direct_iff (x : Input) : ActionRelations.Direct (frame x) ↔ Fits x := by
  cases c : x.cue <;> cases f : x.force <;>
    simp [ActionRelations.Direct,ActionRelations.KhalSense,ActionRelations.Manner,
      frame,Fits,c,f,facts]

theorem general_iff (x : Input) : general x = true ↔ Fits x := by
  rw [general,ActionRelations.exactEase.iff_spec]
  simp [ActionRelations.EaseReading,ask,direct_iff,ActionRelations.Gives,ActionRelations.Result,
    ActionRelations.add]

theorem vocalic_iff (x : Input) : vocalic x = true ↔ Fits x ∧ x.root = .know := by
  have h : ActionRelations.LongA (frame x) ↔ x.root = .know := by
    rw [← ActionRelations.long_iff]
    change ((key x.root).data.getLast? == some 'ā') = true ↔ _
    cases x.root <;> decide
  rw [vocalic,ActionRelations.exactLongYuc.iff_spec]
  simp [ActionRelations.LongYucReading,ask,direct_iff,h,ActionRelations.Gives,
    ActionRelations.Result,ActionRelations.add]

theorem lexical_iff (x : Input) :
    lexical x = true ↔ Fits x ∧ (x.root = .see ∨ x.root = .endure) := by
  have hm : ActionRelations.Fact.motion ∉ (frame x).facts := by
    change _ ∉ facts x.force
    cases x.force <;> decide
  have hv : ActionRelations.Fact.vedic ∉ (frame x).facts := by
    change _ ∉ facts x.force
    cases x.force <;> decide
  have hf : NominalUsage.Five (frame x).key ↔ (x.root = .see ∨ x.root = .endure) := by
    change NominalUsage.Five (key x.root) ↔ _
    cases x.root <;> simp [NominalUsage.Five,key] <;> decide
  rw [lexical,NominalUsage.exactExtension.iff_spec]
  simp [NominalUsage.ExtensionReading,ask,direct_iff,hm,hv,hf,ActionRelations.Gives,
    ActionRelations.Result,ActionRelations.add]

inductive Affix where | yuc | khal
  deriving DecidableEq

def Wins (r : Root) (a : Affix) := a = .yuc ↔ r ≠ .hold

def choose (x : Input) : Affix :=
  if vocalic x || lexical x then .yuc else .khal

-- connects: Panini.Certified.ActionRelations | Panini.Certified.NominalUsage | priority | The long vowel and the ordinary lexical supplement separately defeat a licensed khal before any spelling is tested.
theorem priority (x : Input) (a : Affix) :
    general x = true ∧ choose x = a ↔ Fits x ∧ Wins x.root a := by
  rw [general_iff]
  by_cases h : Fits x
  · simp only [choose,Bool.or_eq_true,vocalic_iff,lexical_iff,h,true_and,Wins]
    cases x.root <;> cases a <;> decide
  · simp [h]

/-! The two citations differ in both what is lost and what is left.
In the SLP1 representation of the residues every segment is also
spelled with that single character in IAST. -/

def citation : Affix → List Phone
  | .yuc => [.c .y,oral .u,.c (.stop .palatal .voiceless)]
  | .khal => [.c (.stop .velar .voicelessAsp),oral .a,.c .l]

def parsed (a : Affix) := Markers.parse (.affix false false) (citation a)
def residue (a : Affix) := (Markers.spell (Markers.audible (parsed a))).data

theorem markers (a : Affix) :
    Markers.source (parsed a) = citation a ∧
    Markers.spell (citation a) = (if a = .yuc then "yuc" else "khal") ∧
    Markers.spell (Markers.deleted (parsed a)) = (if a = .yuc then "c" else "khl") ∧
    residue a = (if a = .yuc then ['y','u'] else ['a']) := by
  refine ⟨(Markers.accounting _ _).1,?_⟩
  cases a <;> exact ⟨rfl,rfl,rfl⟩

def trial (a : Affix) (b : Text) : EndingChanges.Glide :=
  ⟨.afterRoot,residue a,if a = .yuc then [0] else [],b⟩

def Exposed (a : Affix) (b : Text) :=
  EndingChanges.YuVu (trial a b) ∨ (a = .khal ∧ b = residue a)

def expose (a : Affix) :=
  if EndingChanges.glideRun (trial a ['a','n','a']) then ['a','n','a'] else residue a

theorem expose_iff (a : Affix) (b : Text) : Exposed a b ↔ b = expose a := by
  simp only [Exposed,← EndingChanges.exactYuVu.iff_spec,expose]
  cases a <;> simp [EndingChanges.glideRun,trial,(markers _).2.2.2]

def onset : Root → Text
  | .know => ['j','Y'] | .see => ['d'] | .endure => ['m'] | .hold => ['D']

def vowel : Root → Char
  | .know => 'A' | _ => 'f'

def coda : Root → Text
  | .see => ['S'] | .endure => ['z'] | _ => []

def raw (r : Root) := onset r ++ [vowel r] ++ coda r
def candidate (r : Root) := onset r ++ B175.guna (vowel r) ++ coda r
def site (r : Root) (b g : Text) : VerbAlternation.Site :=
  {left := onset r, trial := vowel r, right := coda r, a := {cls := .ardha,text := b}, out := g}

def Grant (r : Root) (b g : Text) :=
  VerbAlternation.Regular (site r b g) ∨ VerbAlternation.Internal (site r b g)

def applies (r : Root) (b : Text) :=
  VerbAlternation.regularRun (site r b (candidate r)) ||
  VerbAlternation.internalRun (site r b (candidate r))

theorem grant_iff (r : Root) (b g : Text) :
    Grant r b g ↔ applies r b = true ∧ g = candidate r := by
  simp only [Grant,← VerbAlternation.exactRegular.iff_spec,← VerbAlternation.exactInternal.iff_spec,
    applies,VerbAlternation.regularRun,VerbAlternation.internalRun,VerbAlternation.applyGrade,
    VerbAlternation.light,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,site,candidate,
    and_true,and_assoc,or_and_right]

def Grade (r : Root) (b g : Text) :=
  Grant r b g ∨ ((¬∃ t, Grant r b t) ∧ g = raw r)

def grade (r : Root) (b : Text) := if applies r b then candidate r else raw r

theorem grade_iff (r : Root) (b g : Text) : Grade r b g ↔ g = grade r b := by
  cases h : applies r b <;> simp [Grade,grant_iff,grade,h]

/-- The only vowel pair reachable here is ā + a. The right side is
the first phone of the current exponent. An unexpanded yu cannot feed it. -/
def window (g b : Text) : Sandhi.Window :=
  ⟨YuVuStem.read g.getLast?,YuVuStem.read b.head?,true,[Sandhi.aa]⟩

def Joined (g b z : Text) :=
  (Sandhi.Homogeneous (window g b) ∧ z = g.dropLast ++ ['A'] ++ b.tail) ∨
  (¬Sandhi.Homogeneous (window g b) ∧ z = g ++ b)

def join (g b : Text) :=
  if Sandhi.homogeneous (window g b) then g.dropLast ++ ['A'] ++ b.tail else g ++ b

theorem join_iff (g b z : Text) : Joined g b z ↔ z = join g b := by
  cases h : Sandhi.homogeneous (window g b) <;>
    simp [Joined,← Sandhi.exactHomogeneous.iff_spec,join,h]

-- connects: Panini.Certified.EndingChanges | Panini.Certified.Sandhi | exposed_contact | Only the replacement of yu opens the double-vowel contraction in jñā plus yuc.
theorem exposed_contact (b : Text) (h : Exposed .yuc b) :
    Sandhi.Homogeneous (window (raw .know) b) ∧
    ¬Sandhi.Homogeneous (window (raw .know) (residue .yuc)) := by
  rw [(expose_iff ..).mp h,← Sandhi.exactHomogeneous.iff_spec,← Sandhi.exactHomogeneous.iff_spec]
  exact ⟨rfl,Bool.false_ne_true⟩

/-- Transliterate just the possible SLP1 segments. -/
def render (s : Text) : String :=
  String.join (s.map fun
    | 'D' => "dh" | 'Y' => "ñ" | 'S' => "ś" | 'z' => "ṣ" | 'A' => "ā"
    | 'f' => "ṛ" | c => String.singleton c)

theorem lexical_keys (r : Root) : render (raw r) = key r := by cases r <;> rfl

/-- Only a nonfinal n in the actual -na can be a target. The left part
of the final member supplies the complete relevant internal context. -/
def Nasalized (s t : String) :=
  match s.data.reverse with
  | 'a' :: 'n' :: rev =>
    let pre := String.mk rev.reverse
    (Retroflex.Live pre ∧ t = pre ++ "ṇa") ∨ (¬Retroflex.Live pre ∧ t = pre ++ "na")
  | _ => t = s

def nasalize (s : String) : String :=
  match s.data.reverse with
  | 'a' :: 'n' :: rev =>
    let pre := String.mk rev.reverse
    pre ++ (if Retroflex.nasalAfter pre = 'R' then "ṇa" else "na")
  | _ => s

theorem nasal_iff (s t : String) : Nasalized s t ↔ t = nasalize s := by
  unfold Nasalized nasalize
  split
  · rename_i rev _
    by_cases h : Retroflex.Live (String.mk rev.reverse) <;>
      simp [Retroflex.live_iff,h]
  · rfl

structure Trace where
  suffix : Affix
  exponent : Text
  graded : Text
  contact : Text
  member : String

def Formed (r : Root) (t : Trace) :=
  Exposed t.suffix t.exponent ∧ Grade r t.exponent t.graded ∧
  Joined t.graded t.exponent t.contact ∧ Nasalized (render t.contact) t.member

def make (r : Root) (a : Affix) : Trace :=
  let b := expose a
  let g := grade r b
  let z := join g b
  ⟨a,b,g,z,nasalize (render z)⟩

theorem formed_iff (r : Root) (t : Trace) :
    Formed r t ↔ t = make r t.suffix := by
  rcases t with ⟨a,b,g,z,s⟩
  simp only [Formed,expose_iff,grade_iff,join_iff,nasal_iff,make,Trace.mk.injEq,true_and]
  constructor <;> rintro ⟨rfl,rfl,rfl,rfl⟩ <;> exact ⟨rfl,rfl,rfl,rfl⟩

def request (x : Input) (t : Trace) : Nominal.Request :=
  ⟨x.cue.text ++ t.member,x.gender,x.cas,x.count⟩

def Prepared (x : Input) (t : Trace) (m : Nominal.Request) :=
  Domain x ∧ Wins x.root t.suffix ∧ Formed x.root t ∧ m = request x t

def start (x : Input) : List (Trace × Nominal.Request) :=
  if general x && decide (0 < x.count) then
    let t := make x.root (choose x)
    [(t,request x t)]
  else []

theorem enabled (x : Input) :
    (general x && decide (0 < x.count)) = true ↔ Domain x := by
  simp [general_iff,Domain]

-- connects: Panini.Certified.NominalUsage | Panini.Certified.VerbAlternation | prepared_iff | An ordinary lexical exception feeds its actual exponent to light-penultimate grade, retaining the coda for the nasal scan.
-- connects: Panini.Certified.Sandhi | Panini.Integration.Retroflex | prepared_iff | The scan starts from the member after a possible contraction with the first vowel of ana.
theorem prepared_iff (x : Input) (t : Trace) (m : Nominal.Request) :
    (t,m) ∈ start x ↔ Prepared x t m := by
  constructor
  · unfold start
    split
    · rename_i e
      simp only [List.mem_singleton,Prod.mk.injEq]
      rintro ⟨rfl,rfl⟩
      have d := (enabled x).mp e
      have w := ((priority x (choose x)).mp ⟨(general_iff x).mpr d.1,rfl⟩).2
      exact ⟨d,w,(formed_iff ..).mpr rfl,rfl⟩
    · simp
  · rintro ⟨d,w,f,rfl⟩
    have a := ((priority x _).mpr ⟨d.1,w⟩).2
    rw [start,if_pos ((enabled x).mpr d),a,← (formed_iff ..).mp f]
    exact List.mem_singleton_self _

theorem available (x : Input) : Domain x ↔ ∃ t m, Prepared x t m := by
  constructor
  · intro d
    simp only [← prepared_iff,start,if_pos ((enabled x).mpr d)]
    exact ⟨_,_,List.mem_singleton_self _⟩
  · rintro ⟨_,_,h⟩
    exact h.1

def first : Pass Input Trace Nominal.Request :=
  ⟨Domain,Prepared,start,prepared_iff,available⟩

/-! The output of the first pass is checked at both edges of the
inflectional interface. Removing the final short a succeeds and the
remaining left context is live exactly on the khal path. -/

def stem (c : Cue) (t : Trace) := c.text ++ t.member
def base (c : Cue) (t : Trace) := (stem c t).dropRight 1

private def normal : Root → String
  | .know => "jñāna"
  | .see => "darśana"
  | .endure => "marṣaṇa"
  | .hold => "dhara"

private theorem member_eq (r : Root) (a : Affix) (w : Wins r a) :
    (make r a).member = normal r := by
  cases r <;> cases a <;> simp [Wins] at w <;> rfl

private def Ready (s : String) (a : Affix) :=
  Retroflex.base? s = some (s.dropRight 1) ∧
  (Retroflex.nasalAfter (s.dropRight 1) = 'R' ↔ a = .khal)

private theorem ready (r : Root) (c : Cue) (a : Affix) (w : Wins r a) :
    Ready (c.text ++ normal r) a := by
  unfold Ready
  cases r <;> cases a <;> simp [Wins] at w
  all_goals cases c <;> decide

theorem transfer (r : Root) (c : Cue) (t : Trace) (w : Wins r t.suffix)
    (f : Formed r t) :
    Nominal.BaseOf (stem c t) (base c t) ∧
      (Retroflex.Live (base c t) ↔ t.suffix = .khal) := by
  rw [← Nominal.parse_iff,← Retroflex.live_iff]
  change Ready (c.text ++ t.member) t.suffix
  have h := congrArg Trace.member ((formed_iff r t).mp f)
  rw [h,member_eq r _ w]
  exact ready r c _ w

theorem safe : first.Feeds (Nominal.grammar false) := by
  intro x t m h
  change Prepared x t m at h
  rcases h with ⟨d,w,f,rfl⟩
  exact ⟨⟨base x.cue t,(transfer _ _ _ w f).1⟩,d.2⟩

def grammar := first.chain (Nominal.grammar false) safe

theorem continues {x : Input} {t : Trace} {m : Nominal.Request} (h : (t,m) ∈ start x) :
    ∃ u w, ((t,m,u),w) ∈ grammar.run x :=
  first.continues (Nominal.grammar false) safe h

/-- Independent witnesses range over intermediate spellings, number
and the readings of a proposed word in the resulting paradigm. -/
def Word (x : Input) (w : String) :=
  ∃ t : Trace, Domain x ∧ Wins x.root t.suffix ∧ Formed x.root t ∧
    ∃ n, Nominal.Numbered x.count n ∧
      (x.cas,n) ∈ Paradigm.analyze (stem x.cue t) x.gender w

-- connects: Panini.Certified.ActionRelations | Panini.Whole.Nominal | sound_complete | Inflection and the inverse reader operate on the adverb with the actual yuc or khal member that survived competition.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Word x w := by
  rw [grammar.realizes]
  change (∃ p : Trace × Nominal.Request × Nominal.History,
    Prepared x p.1 p.2.1 ∧ Nominal.Licenses p.2.1 p.2.2 w) ↔ _
  constructor
  · rintro ⟨⟨t,m,h⟩,⟨d,a,f,e⟩,g⟩
    change m = request x t at e
    subst m
    exact ⟨t,d,a,f,(Nominal.inverse _ _).mp ⟨h,g⟩⟩
  · rintro ⟨t,d,a,f,g⟩
    obtain ⟨h,hh⟩ := (Nominal.inverse (request x t) w).mpr g
    exact ⟨⟨t,request x t,h⟩,⟨d,a,f,rfl⟩,hh⟩

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  simp only [grammar.realizes]
  exact (grammar.progress x).trans exists_comm

theorem outputs (x : Input) :
    grammar.outputs x =
      if general x && decide (0 < x.count) then
        (Nominal.grammar false).outputs (request x (make x.root (choose x)))
      else [] := by
  rw [grammar,Pass.outputs_chain]
  change ((start x).map Prod.snd).flatMap _ = _
  unfold start
  split <;> simp

theorem bound (x : Input) : (grammar.outputs x).length ≤ 2 := by
  rw [outputs]
  split
  · rw [Nominal.agreement]
    generalize request x _ = m
    unfold Paradigm.derive?
    cases h : Retroflex.base? m.stem <;> cases k : NumberCase.number? m.count <;>
      simp [Paradigm.alternatives]
    split <;> decide
  · decide

theorem distinct (x : Input) : (grammar.outputs x).Nodup := by
  rw [outputs]
  split
  · exact Nominal.distinct _ _
  · simp

-- connects: Panini.Integration.Retroflex | Panini.Grammar.Paradigm | instrumental | The n or ṇ supplied by yuc resets the scan, while the r left by dhṛ with khal changes the later ending to eṇa.
theorem instrumental {x : Input} {t : Trace} {m : Nominal.Request}
    (h : (t,m) ∈ start x) (c : x.cas = .instr) (n : x.count = 1) :
    grammar.outputs x =
      [base x.cue t ++ (if t.suffix = .khal then "eṇa" else "ena")] := by
  obtain ⟨d,a,f,rfl⟩ := (prepared_iff ..).mp h
  obtain ⟨p,l⟩ := transfer _ x.cue _ a f
  have e : make x.root (choose x) = t := by
    rw [((priority ..).mpr ⟨d.1,a⟩).2,← (formed_iff ..).mp f]
  rw [outputs,if_pos ((enabled x).mpr d),e,Nominal.agreement]
  change (Paradigm.derive? (stem x.cue t) x.gender x.cas x.count).getD [] = _
  rw [c,n,Paradigm.count_forms ((Nominal.parse_iff ..).mpr p)]
  change Paradigm.forms (base x.cue t) x.gender .instr .sg = _
  rw [(Paradigm.oblique_nasals ..).1,Paradigm.transparent_e]
  simp only [Retroflex.live_iff,l]

def hard (r : Root) : Input := {root := r,cue := .dur,force := .difficult}

theorem examples :
    grammar.outputs (hard .know) = ["durjñānaḥ"] ∧
    grammar.outputs (hard .see) = ["durdarśanaḥ"] ∧
    grammar.outputs (hard .endure) = ["durmarṣaṇaḥ"] ∧
    grammar.outputs (hard .hold) = ["durdharaḥ"] ∧
    grammar.outputs {hard .endure with cas := .instr} = ["durmarṣaṇena"] ∧
    grammar.outputs {hard .hold with cas := .instr} = ["durdhareṇa"] ∧
    grammar.outputs {hard .see with cue := .su,force := .lightEffort,cas := .abl} =
      ["sudarśanāt","sudarśanād"] ∧
    grammar.outputs {hard .hold with gender := .neuter,count := 5} = ["durdharāṇi"] := by
  simp only [outputs,Nominal.agreement]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {hard .know with cue := .su} = [] ∧
    grammar.outputs {hard .know with force := .slightDegree} = [] ∧
    grammar.outputs {hard .hold with role := .action} = [] ∧
    grammar.outputs {hard .see with companion := .noun "go" .object} = [] ∧
    grammar.outputs {hard .endure with count := 0} = [] ∧
    ¬Word (hard .know) "durjñāḥ" ∧
    ¬Word (hard .see) "durdarśaṇaḥ" ∧
    ¬Word (hard .endure) "durmarṣanaḥ" ∧
    ¬Word {hard .hold with cas := .instr} "durdharena" := by
  obtain ⟨p,q,r,_,_,s,_,_⟩ := examples
  simp only [← sound_complete,p,q,r,s]
  exact ⟨rfl,rfl,rfl,rfl,rfl,by decide,by decide,by decide,by decide⟩

end Panini.Whole.YucName
