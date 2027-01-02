import Panini.Whole.YucName
import Panini.Whole.DesireName

/-!
# Reading the suffix after competition in selected 3.3 constructions

Start with an arbitrary analyzed dhātu in Certified.ActionRelations. Retain the
left context, current (possibly stipulated) host and instructions. Analyze the
chosen citation into markers and a body. The removed ś distinguishes śa from
the other a residues at 3.4.113–114. Apply 7.1.1 to nasal yu and vu only,
after removal. The result is a record for further derivation, before ordinary
root changes, juncture, feminine extensions, inflection or pitch realization.
A final specialization takes the ā-nī member through vṛddhi and vowel
contact to ānāya. It assumes the current host is still nī and spells only
the prefixed stem, as in Derivation.PlaceNames.priority.

We compute **local** alternatives in three windows. The feminine window starts
with the special offers of 95–97, 99–100, 103 and 105–107. It includes the
principal protected ktin construction of 95 against 106, with mantra accent
taking precedence on pac. This does not exclude independent aṅ formations.
Other overlapping special offers remain available for further competition.
Inquiry or reply can pass to any of these offers. A curse with nañ requires
ani. As in B054.contextual, the intended discourse uses are distinct. For an
inconsistent analysis asserting both, we test the obligatory restriction first.
There is no catch-all ktin or treatment of other intervening prescriptions.

The second window records the neuter action use of lyuṭ with its obligatory
compound subcase and the masculine net name with ghañ. The third handles
paired and direct ease/difficulty before the independent extensions from
130 onward. No competition **between** windows is asserted.

Readings and lexical examples follow Certified.ActionRelations, B053–055
and their sources. In particular see the Kāśikā and Nyāsa under
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.95.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.110.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.129.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm

As in YuVuStem and YucName, glide nasality belongs to the marker-free
recitation. We supply it for yuc, lyuṭ and ṇvul. No other suffix here
has one of those whole residues.
-/

namespace Panini.Whole.RelationSuffix

open Certified ActionRelations Derivation Batch
open B008 (Phone oral)

def offer (x : Input) (a : Suffix) (i : Instruction := .ordinary) : Product :=
  ⟨x.left,x.sounds,.add a i⟩

theorem result_iff (x : Input) (p : Product) (s : String) (t : Tail) :
    Result ⟨x,p⟩ s t ↔ p = ⟨x.left,s,t⟩ := by
  cases p
  simp [Result]

theorem gives_iff (x : Input) (p : Product) (a : Suffix) (i : Instruction) :
    Gives ⟨x,p⟩ a i ↔ p = offer x a i := result_iff ..

/-- A probe for availability always asks for the prescription's own
product. It cannot be defeated by submitting a competing suffix. -/
def standing (x : Input) :=
  applyOne standingTest .ktin .ordinary ⟨x,offer x .ktin⟩

def high (x : Input) :=
  applyOne mantraTest .ktin .highOnSuffix ⟨x,offer x .ktin .highOnSuffix⟩

theorem standing_iff (x : Input) :
    standing x = true ↔ ∃ p, StandingReading ⟨x,p⟩ := by
  simp [standing,exactStanding.iff_spec,StandingReading,gives_iff]

theorem high_iff (x : Input) :
    high x = true ↔ ∃ p, MantraReading ⟨x,p⟩ := by
  simp [high,exactMantra.iff_spec,MantraReading,gives_iff]

def protectedGrant (q : Query) :=
  applyOne mantraTest .ktin .highOnSuffix q ||
  (!high q.x && applyOne standingTest .ktin .ordinary q) ||
  (!standing q.x && applyOne prefixedLongATest .ang .ordinary q)

def Protected (q : Query) :=
  MantraReading q ∨
  (¬(∃ p, MantraReading ⟨q.x,p⟩) ∧ StandingReading q) ∨
  (¬(∃ p, StandingReading ⟨q.x,p⟩) ∧ PrefixedLongAReading q)

theorem protected_iff (q : Query) :
    protectedGrant q = true ↔ Protected q := by
  simp only [protectedGrant,Protected,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,high_iff,standing_iff,or_assoc,
    exactMantra.iff_spec,exactStanding.iff_spec,exactPrefixedLongA.iff_spec]

/-- 105 preserves yuc. Its shared route through 107 should not
duplicate the product or suppress the alternative aṅ. -/
def special (q : Query) :=
  protectedGrant q || fixedHigh q ||
  applyOne convention .kyap .highOnSuffix q || doing q ||
  applyOne heavyRootTest .shortA .ordinary q ||
  applyTwo thinkingTest .ang .yuc q || applyOne yucTest .yuc .ordinary q

def Special (q : Query) :=
  Protected q ∨ FixedHighReading q ∨ ConventionReading q ∨ DoingReading q ∨
  HeavyRootReading q ∨ ThinkingReading q ∨ YucReading q

theorem special_iff (q : Query) : special q = true ↔ Special q := by
  simp only [special,Special,Bool.or_eq_true,or_assoc,protected_iff,
    exactFixedHigh.iff_spec,exactConvention.iff_spec,exactDoing.iff_spec,
    exactHeavyRoot.iff_spec,exactThinking.iff_spec,exactYuc.iff_spec]

def unchanged (x : Input) : Product := ⟨x.left,x.sounds,.pass⟩

def imprecation (x : Input) :=
  applyOne curseTest .ani .ordinary ⟨x,offer x .ani⟩

def contextual (q : Query) :=
  if imprecation q.x then applyOne curseTest .ani .ordinary q
  else if dialogue q.x then
    (inquire q && q.y.tail != .pass) ||
    (inquire ⟨q.x,unchanged q.x⟩ && special q)
  else special q

def Contextual (q : Query) :=
  CurseReading q ∨
  (¬(∃ p, CurseReading ⟨q.x,p⟩) ∧
    ((InquiryReading q ∧ q.y.tail ≠ .pass) ∨ Special q))

theorem imprecation_iff (x : Input) :
    imprecation x = true ↔ ∃ p, CurseReading ⟨x,p⟩ := by
  simp [imprecation,exactCurse.iff_spec,CurseReading,gives_iff]

theorem dialogue_iff (x : Input) :
    dialogue x = true ↔ Feminine x ∧ (.question ∈ x.facts ∨ .reply ∈ x.facts) := by
  simp [dialogue,fem_iff,has]

theorem contextual_iff (q : Query) : contextual q = true ↔ Contextual q := by
  unfold contextual Contextual
  split
  · rename_i h
    simp only [exactCurse.iff_spec, (imprecation_iff _).mp h, not_true_eq_false,
      false_and,or_false]
  · rename_i h
    have absent := mt (imprecation_iff _).mpr h
    have no : ¬ CurseReading q := fun e => absent ⟨q.y,e⟩
    simp only [absent,no,false_or,not_false_eq_true,true_and]
    split
    · rename_i d
      have pass : inquire ⟨q.x,unchanged q.x⟩ = true := by
        obtain ⟨f,r⟩ := (dialogue_iff _).mp d
        exact (exactInquiry.iff_spec _).mpr ⟨f,r,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩
      simp [pass,exactInquiry.iff_spec,special_iff]
    · rename_i d
      have n : ¬ InquiryReading q := fun k => d ((dialogue_iff _).mpr ⟨k.1,k.2.1⟩)
      simp only [n,false_and,false_or,special_iff]

/-! The ordinary lyuṭ grant survives in the compound, but the
unqualified product must no longer escape. -/

def required (x : Input) :=
  applyOne bodilyPleasureTest .lyut .compound ⟨x,offer x .lyut .compound⟩

def nominal (q : Query) :=
  applyOne netTest .ghan .ordinary q ||
  if required q.x then applyOne bodilyPleasureTest .lyut .compound q
  else applyOne neuterLyutTest .lyut .ordinary q

def Nominal (q : Query) :=
  NetReading q ∨ BodilyPleasureReading q ∨
    (NeuterLyutReading q ∧ ¬∃ p, BodilyPleasureReading ⟨q.x,p⟩)

theorem required_iff (x : Input) :
    required x = true ↔ ∃ p, BodilyPleasureReading ⟨x,p⟩ := by
  simp [required,exactBodilyPleasure.iff_spec,BodilyPleasureReading,gives_iff]

theorem nominal_iff (q : Query) : nominal q = true ↔ Nominal q := by
  rw [nominal,Nominal,Bool.or_eq_true,exactNet.iff_spec]
  split
  · rename_i h
    simp [exactBodilyPleasure.iff_spec,(required_iff _).mp h]
  · rename_i h
    have absent := mt (required_iff _).mpr h
    have no : ¬ BodilyPleasureReading q := fun e => absent ⟨q.y,e⟩
    simp [absent,no,exactNeuterLyut.iff_spec]

/-! The direct construction changes suffix for either of two reasons.
The paired change-of-state construction cannot satisfy the direct test. -/

def Exception (x : Input) :=
  LongA x ∨ (.vedic ∈ x.facts ∧ .motion ∈ x.facts)

def MannerGrant (q : Query) :=
  (Direct q.x ∧ Exception q.x ∧ Gives q .yuc) ∨
  (EaseReading q ∧ ¬ Exception q.x) ∨ NewPropertyReading q

theorem strength_iff (q : Query) :
    strength q = true ↔ Direct q.x ∧ Exception q.x ∧ Gives q .yuc := by
  simp only [strength,Bool.or_eq_true,exactLongYuc.iff_spec,exactMotion.iff_spec,
    LongYucReading,MotionReading,Exception,or_and_right,and_or_left,and_assoc]

theorem paired (q : Query) (h : NewPropertyReading q) : ¬Direct q.x := by
  intro d
  rcases h.2.2.2.2.1 with ⟨_,w,e⟩ | ⟨_,w,e⟩ <;> rw [d.2.2] at e <;> contradiction

theorem resolve_iff (q : Query) : resolve q = true ↔ MannerGrant q := by
  change (if strength ⟨q.x,offer q.x .yuc⟩ then strength q else
    applyOne easeTest .khal .ordinary q || applyOne newPropertyTest .khal .ordinary q) =
      true ↔ MannerGrant q
  have test : strength ⟨q.x,offer q.x .yuc⟩ = true ↔ Direct q.x ∧ Exception q.x := by
    simp [strength_iff,gives_iff]
  unfold MannerGrant
  split
  · rename_i h
    have e := test.mp h
    have n : ¬ NewPropertyReading q := fun k => paired q k e.1
    simp [strength_iff,e.2,n]
  · rename_i h
    rw [Bool.or_eq_true,exactEase.iff_spec,exactNewProperty.iff_spec]
    by_cases d : Direct q.x
    · simp [show ¬Exception q.x from fun e => h (test.mpr ⟨d,e⟩)]
    · simp [EaseReading,d]

/-! Finite search at the three interfaces. The bounds come from the
licensed tails and the six exceptional hosts, independently of the length
of any feature list or spelling. In particular pass is never printed. -/

def highHost (x : Input) (s : String) : Product := ⟨x.left,s,.add .ktin .highOnSuffix⟩

def femininePool (x : Input) :=
  [offer x .ani, offer x .inj, offer x .nvul, offer x .ktin, offer x .ktin .highOnSuffix,
   offer x .kyap .highOnSuffix, offer x .sha, offer x .shortA, offer x .ang, offer x .yuc] ++
  (["ū","yū","jū","sā","he","kīr"].map (highHost x))

theorem fixed_mem (x : Input) (p : Product) (h : FixedHighReading ⟨x,p⟩) :
    p ∈ femininePool x := by
  apply List.mem_append_right
  apply List.mem_map.mpr
  rcases h.2.2 with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,_,e⟩
  all_goals
    rw [KtinHost,result_iff] at e
    exact ⟨_,by simp,e.symm⟩

theorem special_mem (x : Input) (p : Product) (h : Special ⟨x,p⟩) :
    p ∈ femininePool x := by
  rcases h with h|h|h|h|h|h|h
  · rcases h with h|⟨_,h⟩|⟨_,h⟩
    · rw [(gives_iff ..).mp h.2.2.2]
      simp [femininePool]
    · rw [(gives_iff ..).mp h.2.2]
      simp [femininePool]
    · rw [(gives_iff ..).mp h.2.2.2]
      simp [femininePool]
  · exact fixed_mem x p h
  · rw [(gives_iff ..).mp h.2.2.2]
    simp [femininePool]
  · rcases h.2.2 with e|e|e <;> rw [(gives_iff ..).mp e] <;> simp [femininePool]
  · rw [(gives_iff ..).mp h.2.2.2]
    simp [femininePool]
  · rcases h.2.2.2 with e|e <;> rw [(gives_iff ..).mp e] <;> simp [femininePool]
  · rw [(gives_iff ..).mp h.2.2]
    simp [femininePool]

/-- The current spelling can itself be one of the fixed hosts. -/
def unique : List Product → List Product
  | [] => []
  | p :: ps => if ps.contains p then unique ps else p :: unique ps

theorem unique_mem (p : Product) (ps : List Product) : p ∈ unique ps ↔ p ∈ ps := by
  induction ps with
  | nil => simp [unique]
  | cons q qs ih =>
    rw [unique]
    split
    · rename_i e
      rw [ih,List.mem_cons]
      exact ⟨Or.inr, by rintro (rfl|h); exact List.contains_iff_mem.mp e; exact h⟩
    · simp [ih]

theorem unique_nodup (ps : List Product) : (unique ps).Nodup := by
  induction ps with
  | nil => simp [unique]
  | cons q qs ih =>
    rw [unique]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun e => h (List.contains_iff_mem.mpr
        ((unique_mem ..).mp e)),ih⟩

def feminineOffers (x : Input) :=
  (unique (femininePool x)).filter (fun p => contextual ⟨x,p⟩)

theorem feminine_iff (x : Input) (p : Product) :
    p ∈ feminineOffers x ↔ Contextual ⟨x,p⟩ := by
  rw [feminineOffers,List.mem_filter,contextual_iff,unique_mem]
  apply and_iff_right_of_imp
  rintro (h|⟨_,⟨h,n⟩|h⟩)
  · rw [(gives_iff ..).mp h.2.2.2]
    simp [femininePool]
  · rcases h.2.2 with e|e|e
    · rw [(gives_iff ..).mp e]
      simp [femininePool]
    · rw [(gives_iff ..).mp e]
      simp [femininePool]
    · exact False.elim (n e.2.2)
  · exact special_mem x p h

def nominalOffers (x : Input) :=
  [offer x .lyut,offer x .lyut .compound,offer x .ghan].filter (fun p => nominal ⟨x,p⟩)

theorem nominalOffers_iff (x : Input) (p : Product) :
    p ∈ nominalOffers x ↔ Nominal ⟨x,p⟩ := by
  rw [nominalOffers,List.mem_filter,nominal_iff]
  apply and_iff_right_of_imp
  rintro (h|h|⟨h,_⟩)
  · rw [(gives_iff ..).mp h.2.2.2.2.2.2]
    simp
  · rw [(gives_iff ..).mp h.2.2.2.2.2.2]
    simp
  · rw [(gives_iff ..).mp h.2]
    simp

def mannerOffers (x : Input) :=
  [offer x .khal,offer x .yuc].filter (fun p => resolve ⟨x,p⟩)

theorem mannerOffers_iff (x : Input) (p : Product) :
    p ∈ mannerOffers x ↔ MannerGrant ⟨x,p⟩ := by
  rw [mannerOffers,List.mem_filter,resolve_iff]
  apply and_iff_right_of_imp
  rintro (⟨_,_,h⟩|⟨h,_⟩|h)
  · rw [(gives_iff ..).mp h]
    simp
  · rw [(gives_iff ..).mp h.2]
    simp
  · rw [(gives_iff ..).mp h.2.2.2.2.2]
    simp

/-! Keep both projections of the parse. The śit test needs what was
*removed*, whereas 7.1.1 needs the complete *surviving* suffix. -/

open Derivation.AbstractNouns (nga na) in
def citation (t : Tail) : List Phone :=
  match t with
  | .add .ktin _ | .add .kyap _ | .add .sha _ => DesireName.taught t
  | .add .shortA _ => [oral .a]
  | .add .ang _ => [oral .a,nga]
  | .add .yuc _ => YucName.citation .yuc
  | .add .nvul _ => YuVuStem.citation .nvul
  | .add .inj _ => [oral .i,.c (.stop .palatal .nasal)]
  | .add .ani _ => [oral .a,na,oral .i]
  | .add .lyut _ => YuVuStem.citation .lyut
  | .add .ghan _ => [.c (.stop .velar .voicedAsp),oral .a,.c (.stop .palatal .nasal)]
  | .add .khal _ => YucName.citation .khal
  | _ => []

def nasalAt : Tail → List Nat
  | .add .yuc _ | .add .lyut _ | .add .nvul _ => [0]
  | _ => []

def designation (m : List Char) (c : B063.Class) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := m,out := [c]}

def assign (m : List Char) : B063.Class :=
  if Absolutives.assigns (designation m .sarvadhatuka) .sarvadhatuka
  then .sarvadhatuka else .ardhadhatuka

def Classified (m : List Char) (c : B063.Class) :=
  Absolutives.SarvaSpec (designation m c) ∨ Absolutives.RemainderSpec (designation m c)

theorem class_iff (m : List Char) (c : B063.Class) : Classified m c ↔ c = assign m := by
  rw [Classified,← Absolutives.exactSarva.iff_spec,← Absolutives.exactRemainder.iff_spec]
  cases c <;> by_cases h : 'ś' ∈ m <;>
    simp [assign,Absolutives.assigns,designation,Absolutives.primary,h]

def trial (t : Tail) (s z : List Char) : EndingChanges.Glide := ⟨.afterRoot,s,nasalAt t,z⟩

def expand (t : Tail) (s : List Char) :=
  if EndingChanges.glideRun (trial t s ['a','n','a']) then ['a','n','a']
  else if EndingChanges.glideRun (trial t s ['a','k','a']) then ['a','k','a']
  else s

def Expanded (t : Tail) (s z : List Char) :=
  EndingChanges.YuVu (trial t s z) ∨
  (¬(∃ r, EndingChanges.YuVu (trial t s r)) ∧ z = s)

theorem expanded_iff (t : Tail) (s z : List Char) : Expanded t s z ↔ z = expand t s := by
  simp only [Expanded,expand,EndingChanges.exactYuVu.iff_spec,EndingChanges.YuVu,trial]
  by_cases y : s = ['y','u']
  · by_cases n : 0 ∈ nasalAt t <;> simp [y,n]
  · by_cases v : s = ['v','u']
    · by_cases n : 0 ∈ nasalAt t <;> simp [v,n]
    · simp [y,v]

/-- The marker name of the winning suffix is *not* a field of the
output. In particular both lyuṭ and yuc can yield ana. -/
structure Form where
  context : Context
  host : String
  instruction : Instruction
  marks : List Char
  category : B063.Class
  body : List Char
  deriving DecidableEq

def instruction : Tail → Instruction
  | .add _ i => i
  | .pass => .ordinary

def read (p : Product) : Form :=
  let log := Markers.parse (.affix false false) (citation p.tail)
  let m := (Markers.spell (Markers.deleted log)).data
  let s := (Markers.spell (Markers.audible log)).data
  ⟨p.context,p.host,instruction p.tail,m,assign m,expand p.tail s⟩

def Exposed (p : Product) (v : Form) :=
  v.context = p.context ∧ v.host = p.host ∧
  (∃ a, p.tail = .add a v.instruction) ∧
  v.marks = (Markers.spell
    ((B008.analyse (.affix false false) (citation p.tail)).flatMap B008.Piece.lost)).data ∧
  Classified v.marks v.category ∧
  Expanded p.tail (Markers.spell (B008.surface (.affix false false) (citation p.tail))).data v.body

theorem exposed_iff (p : Product) (v : Form) (h : p.tail ≠ .pass) :
    Exposed p v ↔ v = read p := by
  have kept : (∃ a, p.tail = .add a v.instruction) ↔ v.instruction = instruction p.tail := by
    cases ht : p.tail <;> simp [ht,instruction,eq_comm] at h ⊢
  rw [Exposed,kept,class_iff,expanded_iff]
  rcases v with ⟨c,w,i,m,k,s⟩
  simp only [read,Markers.deleted,Markers.parse_eq,(Markers.accounting _ _).2.1,
    Form.mk.injEq]
  constructor <;> rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def Ready (ps : List Product) := ∀ p ∈ ps, citation p.tail ≠ []

def filled (p : Product) := !(citation p.tail).isEmpty

theorem ready_of_all {ps : List Product} (h : ps.all filled = true) : Ready ps := by
  intro p hp
  have e := List.all_eq_true.mp h p hp
  simpa [filled] using e

theorem feminine_ready (x : Input) : Ready (feminineOffers x) := by
  intro p hp
  have bound : (femininePool x).all filled = true := rfl
  exact ready_of_all bound p ((unique_mem ..).mp (List.mem_filter.mp hp).1)

theorem nominal_ready (x : Input) : Ready (nominalOffers x) := by
  intro p hp
  have bound : [offer x .lyut,offer x .lyut .compound,offer x .ghan].all filled = true := rfl
  exact ready_of_all bound p (List.mem_filter.mp hp).1

theorem manner_ready (x : Input) : Ready (mannerOffers x) := by
  intro p hp
  have bound : [offer x .khal,offer x .yuc].all filled = true := rfl
  exact ready_of_all bound p (List.mem_filter.mp hp).1

def Reading (R : Query → Prop) (x : Input) (v : Form) :=
  ∃ p, R ⟨x,p⟩ ∧ Exposed p v

theorem read_iff (x : Input) (ps : List Product) (R : Query → Prop)
    (ready : Ready ps) (admits : ∀ p, p ∈ ps ↔ R ⟨x,p⟩) (v : Form) :
    v ∈ ps.map read ↔ Reading R x v := by
  have live (p : Product) (h : p ∈ ps) : p.tail ≠ .pass := by
    intro e
    exact ready p h (by rw [e]; rfl)
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact ⟨p,(admits _).mp hp,(exposed_iff _ _ (live _ hp)).mpr rfl⟩
  · rintro ⟨p,g,e⟩
    have h := (admits _).mpr g
    exact List.mem_map.mpr ⟨p,h,((exposed_iff _ _ (live _ h)).mp e).symm⟩

def feminineForms (x : Input) := (feminineOffers x).map read
def nominalForms (x : Input) := (nominalOffers x).map read
def mannerForms (x : Input) := (mannerOffers x).map read

-- connects: Panini.Certified.ActionRelations | Panini.Certified.Absolutives | feminine_forms | The same kṛ alternatives expose śa as sārvadhātuka and both kit suffixes as ārdhadhātuka after a dialogue can pass to them.
-- connects: Panini.Certified.ActionRelations | Panini.Certified.EndingChanges | feminine_forms | The inquiry can introduce ṇvul with aka or preserve a curādi yuc whose yu yields ana.
theorem feminine_forms (x : Input) (v : Form) :
    v ∈ feminineForms x ↔ Reading Contextual x v :=
  read_iff x _ _ (feminine_ready x) (feminine_iff x) v

-- connects: Panini.Certified.ActionRelations | Panini.Certified.EndingChanges | nominal_forms | Obligatory compounding survives the replacement of yu in the lyuṭ residue while the net name retains ghañ markers and a.
theorem nominal_forms (x : Input) (v : Form) :
    v ∈ nominalForms x ↔ Reading Nominal x v :=
  read_iff x _ _ (nominal_ready x) (nominalOffers_iff x) v

-- connects: Panini.Certified.ActionRelations | Panini.Certified.EndingChanges | manner_forms | The direct yuc exceptions feed 7.1.1 and the paired change of state retains the a residue of khal.
theorem manner_forms (x : Input) (v : Form) :
    v ∈ mannerForms x ↔ Reading MannerGrant x v :=
  read_iff x _ _ (manner_ready x) (mannerOffers_iff x) v

/-! Inversion on the range of these passes. Either half alone is
ambiguous. For instance short a and ani have no markers, and aṅ, śa,
khal and ghañ all surface as a. This decoder is for intermediate records,
not an analyzer of inflected words. -/

def identify : List Char → List Char → Option Suffix
  | ['k','n'], ['t','i'] => some .ktin
  | ['k','p'], ['y','a'] => some .kyap
  | ['ś'], ['a'] => some .sha
  | [], ['a'] => some .shortA
  | ['ṅ'], ['a'] => some .ang
  | ['c'], ['a','n','a'] => some .yuc
  | ['ṇ','l'], ['a','k','a'] => some .nvul
  | ['ñ'], ['i'] => some .inj
  | [], ['a','n','i'] => some .ani
  | ['l','ṭ'], ['a','n','a'] => some .lyut
  | ['g','h','ñ'], ['a'] => some .ghan
  | ['k','h','l'], ['a'] => some .khal
  | _,_ => none

def recover (v : Form) : Option Product :=
  if v.category == assign v.marks then
    (identify v.marks v.body).map fun a => ⟨v.context,v.host,.add a v.instruction⟩
  else none

theorem recover_read (p : Product) (h : citation p.tail ≠ []) :
    recover (read p) = some p := by
  rcases p with ⟨c,w,⟨a,i⟩|_⟩
  · cases a <;> first | rfl | exact absurd rfl h
  · exact absurd rfl h

theorem read_distinct (ps : List Product) (hr : Ready ps) (hn : ps.Nodup) :
    (ps.map read).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ hn
  intro a b ha hb ne e
  have h := congrArg recover e
  rw [recover_read _ (hr _ ha),recover_read _ (hr _ hb)] at h
  exact ne (Option.some.inj h)

theorem no_repetitions (x : Input) : (feminineForms x).Nodup :=
  read_distinct _ (feminine_ready x) (List.Nodup.sublist List.filter_sublist (unique_nodup _))

/-- Decoding the actual output returns precisely its licensed product.
Even a forged class or a mismatched marker/body pair is rejected. -/
theorem inverse (x : Input) (v : Form) :
    v ∈ feminineForms x ↔ ∃ p, recover v = some p ∧ Contextual ⟨x,p⟩ ∧ Exposed p v := by
  constructor
  · intro h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    have ok := feminine_ready x p hp
    have live : p.tail ≠ .pass := fun e => ok (by rw [e]; rfl)
    exact ⟨p,recover_read p ok,(feminine_iff ..).mp hp,(exposed_iff _ _ live).mpr rfl⟩
  · rintro ⟨p,_,g,e⟩
    exact (feminine_forms ..).mpr ⟨p,g,e⟩

/-! Consequences for arbitrary analyses. -/

/-- The unchanged path in a dialogue contributes every previous special
formation, never a bare stem. The two additions have different markers
and only the second undergoes glide replacement. -/
theorem dialogue_forms (x : Input) (f : Feminine x)
    (d : .question ∈ x.facts ∨ .reply ∈ x.facts)
    (n : ¬∃ p, CurseReading ⟨x,p⟩) (v : Form) :
    v ∈ feminineForms x ↔
      v = ⟨x.left,x.sounds,.ordinary,['ñ'],.ardhadhatuka,['i']⟩ ∨
      v = ⟨x.left,x.sounds,.ordinary,['ṇ','l'],.ardhadhatuka,['a','k','a']⟩ ∨
      Reading Special x v := by
  have ctx (p : Product) :
      Contextual ⟨x,p⟩ ↔ p = offer x .inj ∨ p = offer x .nvul ∨ Special ⟨x,p⟩ := by
    have no : ¬ CurseReading ⟨x,p⟩ := fun e => n ⟨p,e⟩
    simp only [Contextual,no,n,InquiryReading,f,d,false_or,not_false_eq_true,true_and,
      gives_iff,Passes,result_iff,or_and_right]
    constructor
    · rintro ((⟨e,_⟩|⟨e,_⟩|⟨rfl,h⟩)|e)
      · exact .inl e
      · exact .inr (.inl e)
      · exact False.elim (h rfl)
      · exact .inr (.inr e)
    · rintro (rfl|rfl|e)
      · exact .inl (.inl ⟨rfl,by simp [offer]⟩)
      · exact .inl (.inr (.inl ⟨rfl,by simp [offer]⟩))
      · exact .inr e
  simp only [feminine_forms,Reading,ctx,or_and_right,exists_or,exists_eq_left]
  rw [exposed_iff _ _ (by simp [offer]),exposed_iff _ _ (by simp [offer])]
  rfl

theorem curse_only (x : Input) (h : ∃ p, CurseReading ⟨x,p⟩) (v : Form) :
    v ∈ feminineForms x ↔
    v = ⟨x.left,x.sounds,.ordinary,[],.ardhadhatuka,['a','n','i']⟩ := by
  obtain ⟨p,f,w,c,_⟩ := h
  have forced (q : Product) : Contextual ⟨x,q⟩ ↔ q = offer x .ani := by
    have h : ∃ r, CurseReading ⟨x,r⟩ :=
      ⟨offer x .ani,f,w,c,(gives_iff ..).mpr rfl⟩
    simp only [Contextual,h,not_true_eq_false,false_and,or_false]
    exact ⟨fun e => (gives_iff ..).mp e.2.2.2,fun e => ⟨f,w,c,(gives_iff ..).mpr e⟩⟩
  simp only [feminine_forms,Reading,forced,exists_eq_left]
  rw [exposed_iff _ _ (by simp [offer])]
  rfl

/-- Even in the presence of the general lyuṭ grant, no output can
silently omit the compulsory object member. -/
theorem compulsory (x : Input) (h : ∃ p, BodilyPleasureReading ⟨x,p⟩) :
    NeuterLyutReading ⟨x,offer x .lyut⟩ ∧
    ∀ v, v ∈ nominalForms x ↔
      v = ⟨x.left,x.sounds,.compound,['l','ṭ'],.ardhadhatuka,['a','n','a']⟩ := by
  obtain ⟨p,act,obj,c,pl,b,a,_⟩ := h
  refine ⟨⟨act,(gives_iff ..).mpr rfl⟩,?_⟩
  intro v
  have one (q : Product) : Nominal ⟨x,q⟩ ↔ q = offer x .lyut .compound := by
    have e : ∃ r, BodilyPleasureReading ⟨x,r⟩ :=
      ⟨offer x .lyut .compound,act,obj,c,pl,b,a,(gives_iff ..).mpr rfl⟩
    have n : ¬ NetReading ⟨x,q⟩ := by
      intro k
      have wrong : Gender.neut = Gender.masc := act.1.symm.trans k.2.2.1
      contradiction
    simp only [Nominal,n,e,not_true_eq_false,and_false,false_or,or_false]
    exact ⟨fun j => (gives_iff ..).mp j.2.2.2.2.2.2,
      fun j => ⟨act,obj,c,pl,b,a,(gives_iff ..).mpr j⟩⟩
  simp only [nominal_forms,Reading,one,exists_eq_left]
  rw [exposed_iff _ _ (by simp [offer])]
  rfl

/-! Controls using the lexical keys and examples of ActionRelations.
The strings below are still the host and suffix separately. -/

private def fem (k s : String) : Input := {key := k,sounds := s,gender := .fem}

private def bodies (vs : List Form) := vs.map (fun v => String.mk v.body)

private def prefixed : Input := {fem "gai" "gā" with left.chain := [.sam]}
private def pac : Input := {fem "pac" "pac" with facts := [.mantra]}
private def fame : Input := {fem "kṝt sound" "kīrti" with history := ["ṇi"]}
private def maintain : Input := {fem "bhṛñ" "bhṛ" with name := true}
private def thinking : Input := {fem "citi" "cinti" with history := ["ṇi"]}

/-- Both ordinary offers exist in the protected case. The ordinary
ktin of pac likewise cannot erase the specific accent in a mantra. -/
theorem protection :
    applyOne prefixedLongATest .ang .ordinary ⟨prefixed,offer prefixed .ang⟩ = true ∧
    bodies (feminineForms prefixed) = ["ti"] ∧
    bodies (feminineForms {prefixed with key := "dhā",sounds := "dhā"}) = ["a"] ∧
    standing pac = true ∧
    (feminineForms pac).map Form.instruction = [.highOnSuffix] ∧
    (feminineForms {pac with facts := []}).map Form.instruction = [.ordinary] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem histories :
    (feminineForms fame).map Form.host = ["kīrti","kīr"] ∧
    feminineForms {fame with history := []} = [] ∧
    bodies (feminineForms maintain) = ["ya"] ∧
    feminineForms {maintain with sense := .object} = [] ∧
    bodies (feminineForms {fem "īh" "īh" with facts := [.heavy]}) = ["a"] ∧
    feminineForms {fem "nī" "nī" with facts := [.heavy]} = [] ∧
    bodies (feminineForms thinking) = ["a","ana"] ∧
    feminineForms {thinking with history := []} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def ask : Input := {fem "kṛ" "kṛ" with facts := [.question]}
private def curse : Input := {ask with left.companion := .negation,facts := [.curse]}

theorem context_controls :
    bodies (feminineForms ask) = ["i","aka","ti","ya","a"] ∧
    (feminineForms ask).map Form.category =
      [.ardhadhatuka,.ardhadhatuka,.ardhadhatuka,.ardhadhatuka,.sarvadhatuka] ∧
    bodies (feminineForms {thinking with facts := [.reply]}) = ["i","aka","a","ana"] ∧
    bodies (feminineForms curse) = ["ani"] ∧
    bodies (feminineForms {curse with facts := []}) = ["ti","ya","a"] ∧
    bodies (feminineForms {curse with left.companion := .none}) = ["ti","ya","a"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private def meal : Input :=
  {key := "bhuj",sounds := "bhuj",gender := .neut,transitive := true,
   left.companion := .noun "odana" .object,
   facts := [.contact,.pleasure,.bodily,.experiencerAgent]}

private def net : Input :=
  {key := "nī",sounds := "nī",left.chain := [.aa],sense := .means,name := true,facts := [.net]}

theorem noun_controls :
    (nominalForms meal).map Form.instruction = [.compound] ∧
    (nominalForms {meal with facts := [.contact,.pleasure,.bodily]}).map Form.instruction =
      [.ordinary] ∧
    nominalForms net = [⟨net.left,"nī",.ordinary,['g','h','ñ'],.ardhadhatuka,['a']⟩] ∧
    nominalForms {net with name := false} = [] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def approach : Input :=
  {key := "sad",sounds := "sad",sense := .object,transitive := true,
   left.chain := [.upa],left.adverb := .su,facts := [.ease,.motion,.vedic]}

private def enrich : Input :=
  {key := "kṛ",sounds := "kṛ",sense := .object,transitive := true,
   left.companion := .noun "āḍhya" .object,left.adverb := .su,facts := [.ease,.newProperty]}

theorem manner_controls :
    bodies (mannerForms approach) = ["ana"] ∧
    bodies (mannerForms {approach with facts := [.ease,.motion]}) = ["a"] ∧
    bodies (mannerForms {approach with key := "dā",sounds := "dā",facts := [.ease]}) = ["ana"] ∧
    bodies (mannerForms enrich) = ["a"] ∧
    mannerForms {enrich with left.companion := .noun "āḍhya" .agent} = [] ∧
    mannerForms {enrich with facts := [.ease]} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## The two pieces of ghañ cooperate in ānāya

Only the ñ marker permits the grade in this window. Use YuVuStem's
contact relation on the result and the *overt* suffix body. Here nī
is spelled nI in the SLP1 grade query. The only possible bodies in
nominalForms use the same characters in both transliterations.
-/

def niSite (v : Form) (g : List Char) : VerbAlternation.Site :=
  {left := ['n'],trial := 'I',right := [],out := g,
   a := {cls := if v.category == .ardhadhatuka then .ardha else .sarva,
         text := v.body,marks := if v.marks.contains 'ñ' then [.ny] else []}}

def raised := 'n' :: VerbAlternation.vrddhi 'I'

theorem ni_grade (v : Form) (g : List Char) :
    VerbAlternation.Last (niSite v g) ↔ 'ñ' ∈ v.marks ∧ g = raised := by
  rw [← VerbAlternation.exactLast.iff_spec]
  have vowel : B175.vowels.contains 'I' = true := rfl
  by_cases n : 'ñ' ∈ v.marks <;>
    simp only [niSite,VerbAlternation.lastRun,VerbAlternation.marked,
      VerbAlternation.raiseSite,vowel,raised,List.contains_iff_mem,n] <;> simp

def extend (v : Form) : List String :=
  if v.host == "nī" && v.context.chain == [.aa] &&
      VerbAlternation.lastRun (niSite v raised) && Sandhi.ac (YuVuStem.read v.body.head?) then
    (YuVuStem.pieces raised).toList.map (fun z =>
      "ā" ++ YucName.render (raised.dropLast ++ YuVuStem.write z ++ v.body))
  else []

def Extended (v : Form) (w : String) :=
  v.host = "nī" ∧ v.context.chain = [.aa] ∧
  ∃ g z, VerbAlternation.Last (niSite v g) ∧ YuVuStem.Contact g v.body z ∧
    w = "ā" ++ YucName.render z

theorem extend_iff (v : Form) (w : String) : w ∈ extend v ↔ Extended v w := by
  simp only [extend,Extended,Bool.and_eq_true,beq_iff_eq,VerbAlternation.exactLast.iff_spec,
    ni_grade,and_true,YuVuStem.contact_iff,YuVuStem.Onset]
  constructor
  · split
    · rename_i h
      intro hw
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
      exact ⟨h.1.1.1,h.1.1.2,raised,_,⟨h.1.2,rfl⟩,
        ⟨h.2,z,Option.mem_toList.mp hz,rfl⟩,rfl⟩
    · simp
  · rintro ⟨s,c,_,_,⟨n,rfl⟩,⟨o,z,hz,rfl⟩,rfl⟩
    rw [if_pos ⟨⟨⟨s,c⟩,n⟩,o⟩]
    exact List.mem_map.mpr ⟨z,Option.mem_toList.mpr hz,rfl⟩

def netStems (x : Input) := (nominalForms x).flatMap extend

-- connects: Panini.Certified.ActionRelations | Panini.Certified.VerbAlternation | net_name | Only ghañ in the nominal selection supplies the deleted ñ for vṛddhi on nī.
-- connects: Panini.Certified.VerbAlternation | Panini.Certified.Sandhi | net_name | The resulting ai expands before the actual unmarked residue a to give the final āya of ānāya.
theorem net_name (x : Input) (w : String) :
    w ∈ netStems x ↔ x.sounds = "nī" ∧ (∃ p, NetReading ⟨x,p⟩) ∧ w = "ānāya" := by
  have result (s : x.sounds = "nī") (c : x.left.chain = [.aa]) :
      extend (read (offer x .ghan)) = ["ānāya"] := by
    have a : (read (offer x .ghan)).host = "nī" := s
    have b : (read (offer x .ghan)).context.chain = [.aa] := c
    rw [extend,a,b]
    rfl
  rw [netStems,List.mem_flatMap]
  constructor
  · rintro ⟨v,hv,e⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    have ext := (extend_iff ..).mp e
    have s : p.host = "nī" := ext.1
    obtain ⟨g,z,hg,_⟩ := ext.2.2
    have n := ((ni_grade ..).mp hg).1
    rcases (nominalOffers_iff ..).mp hp with h|h|⟨h,_⟩
    · have t := (gives_iff ..).mp h.2.2.2.2.2.2
      rw [t] at s e
      rw [result s h.2.1,List.mem_singleton] at e
      exact ⟨s,⟨p,h⟩,e⟩
    · rw [(gives_iff ..).mp h.2.2.2.2.2.2] at n
      exact False.elim ((by decide : 'ñ' ∉ ['l','ṭ']) n)
    · rw [(gives_iff ..).mp h.2] at n
      exact False.elim ((by decide : 'ñ' ∉ ['l','ṭ']) n)
  · rintro ⟨s,⟨p,h⟩,rfl⟩
    refine ⟨read p,List.mem_map.mpr ⟨p,(nominalOffers_iff ..).mpr (.inl h),rfl⟩,?_⟩
    rw [(gives_iff ..).mp h.2.2.2.2.2.2,result s h.2.1]
    exact List.mem_singleton_self _

theorem net_controls :
    netStems net = ["ānāya"] ∧ netStems {net with sounds := "ni"} = [] ∧
    netStems {net with facts := []} = [] := ⟨rfl,rfl,rfl⟩

end Panini.Whole.RelationSuffix
