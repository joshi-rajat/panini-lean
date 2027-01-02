import Panini.Certified.AgentNouns
import Panini.Certified.ItMarkers
import Panini.Certified.RemainingVoices
import Panini.Certified.Absolutives
import Panini.Certified.PastStems

/-!
# Which agent grants can open the śap slot?

Enumerate special grants of ka, ac, ṭa, in and khaś for one analyzed
upapada and verbal base. Preserve the marked formation, including the
fixed agre of 3.2.18. Process the citation of the *granted* affix at
its original positions, erase its markers, and carry the marker history
into the initial classification under 3.4.113–114. Four affixes leave
a. Only one carries ś and can occasion the agent śap proposal.

The lexical keys, roles, preverb order and semantic features are those
of Certified.AgentNouns. The scope is the positive instructions listed
in License, prior to competition with other grants. Equal proposals
have one output even when both the measure and lexical conditions hold.
The analysis supplies any incumbent in the class-sign slot. Stop at the
ordinary proposal of 3.1.68, before class-specific overrides. Even in
a Vedic example the designation reported is the primary one, before
3.4.117. No inference of a final stem, case retention, mum or accent.

* Kāśikā and Padamañjarī readings and control pairs under the individual
  instructions in Panini/Certified/AgentNouns.lean, especially the extra
  preverb exclusion at 6 and the two independent pac grounds at 33–34.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.18.htm
  Nyāsa fixes agre irrespective of the underlying case relation.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
-/

namespace Panini.Whole.AgentGrant
open Certified AgentNouns Batch
open B008 (Phone oral)

inductive Affix where
  | ka | ac | ta | inAff | khash
  deriving DecidableEq

/-- Use one citation for both the lexical key and the two inventories of
the marker rules. K is one aspirated stop in the one-character log. -/
inductive Letter where
  | k | a | c | tt | i | n | kh | sh
  deriving DecidableEq

def Letter.sound : Letter → Sound
  | .k => .k | .a => .a | .c => .c | .tt => .«ṭ»
  | .i => .i | .n => .n | .kh => .kh | .sh => .«ś»

def Letter.phone : Letter → Phone
  | .k => .c (.stop .velar .voiceless)
  | .a => oral .a
  | .c => .c (.stop .palatal .voiceless)
  | .tt => .c (.stop .retroflex .voiceless)
  | .i => oral .i
  | .n => .c (.stop .dental .nasal)
  | .kh => .c (.stop .velar .voicelessAsp)
  | .sh => .c .sh

def Letter.code : Letter → Char
  | .k => 'k' | .a => 'a' | .c => 'c' | .tt => 'ṭ'
  | .i => 'i' | .n => 'n' | .kh => 'K' | .sh => 'ś'

def citation : Affix → List Letter
  | .ka => [.k,.a] | .ac => [.a,.c] | .ta => [.tt,.a]
  | .inAff => [.i,.n] | .khash => [.kh,.a,.sh]

def key (a : Affix) : String :=
  String.join ((citation a).map fun l => if l = .kh then "kh" else String.singleton l.code)

/-- Search by affix. Each test still judges a whole proposed formation. -/
def offerAt (q : Query) : Affix → Bool
  | .ka => idle q || pra q || count q
  | .ac => carry q || age q || worthy q || whisper q || lie q
  | .ta => advance q || prior q || paid q
  | .inAff => clump q || vedicIn q
  | .khash => shake q || bank q || lick q || measure q || nail q

def License (q : Query) : Affix → Prop
  | .ka => IdleSpec q ∨ PraSpec q ∨ CountSpec q
  | .ac => CarrySpec q ∨ AgeSpec q ∨ WorthySpec q ∨ WhisperSpec q ∨ LieSpec q
  | .ta => AdvanceSpec q ∨ PriorSpec q ∨ PaidSpec q
  | .inAff => ClumpSpec q ∨ VedicInSpec q
  | .khash => ShakeSpec q ∨ BankSpec q ∨ LickSpec q ∨ MeasureSpec q ∨ NailSpec q

theorem offerAt_iff (q : Query) (a : Affix) : offerAt q a = true ↔ License q a := by
  cases a <;> simp only [offerAt,License,Bool.or_eq_true,or_assoc,
    exactIdle.iff_spec,exactPra.iff_spec,exactCount.iff_spec,
    exactCarry.iff_spec,exactAge.iff_spec,exactWorthy.iff_spec,exactWhisper.iff_spec,
    exactLie.iff_spec,exactAdvance.iff_spec,exactPrior.iff_spec,exactPaid.iff_spec,
    exactClump.iff_spec,exactVedicIn.iff_spec,exactShake.iff_spec,exactBank.iff_spec,
    exactLick.iff_spec,exactMeasure.iff_spec,exactNail.iff_spec]

def proposed (f : Frame) (a : Affix) : List Part :=
  let g := if a = .ta ∧ f.word = "agra" then {f with word := "agre"} else f
  build g (key a)

private theorem ordinary {f : Frame} {xs : List Part} {s : String}
    (h : Takes ⟨f,.grant xs⟩ s) : xs = build f s := by
  simpa only [Takes,Decision.grant.injEq,formation_iff,exists_eq_left'] using h

private theorem changed {f : Frame} {xs : List Part} {w : String}
    (h : WithHead ⟨f,.grant xs⟩ w "ṭa") : xs = build {f with word := w} "ṭa" := by
  simpa only [WithHead,Decision.grant.injEq,formation_iff,exists_eq_left'] using h

/-- Completeness of the candidate shapes. In particular the only grant
that can change the nominal head must inspect its *original* lexical key. -/
theorem reconstruct {f : Frame} {xs : List Part} {a : Affix}
    (h : License ⟨f,.grant xs⟩ a) : xs = proposed f a := by
  cases a with
  | ka =>
    simp only [proposed,key,reduceCtorEq,false_and,if_false]
    rcases h with h | h | h
    · exact ordinary h.2
    · exact ordinary h.2.2
    · exact ordinary h.2.2
  | ac =>
    simp only [proposed,key,reduceCtorEq,false_and,if_false]
    rcases h with h | h | h | h | h
    · exact ordinary h.2.2.2
    · exact ordinary h.2.2.2.2
    · exact ordinary h.2.2
    · exact ordinary h.2.2
    · exact ordinary h.2.2.2
  | ta =>
    simp only [proposed,key,true_and]
    rcases h with ⟨_,_,⟨e,t⟩|⟨e,t⟩|⟨e,t⟩⟩ | ⟨_,_,_,e,t⟩ | ⟨_,_,e,_,t⟩
    · change f.word = "puras" at e
      simp only [e,if_neg (by decide : "puras" ≠ "agra")]
      simpa only [← e] using changed t
    · change f.word = "agratas" at e
      simp only [e,if_neg (by decide : "agratas" ≠ "agra")]
      simpa only [← e] using changed t
    · change f.word = "agra" at e
      simpa [e] using changed t
    · change f.word = "pūrva" at e
      simpa [e] using ordinary t
    · change f.word = "karman" at e
      simpa [e] using ordinary t
  | inAff =>
    simp only [proposed,key,reduceCtorEq,false_and,if_false]
    rcases h with h | h
    · exact ordinary h.2.2.2
    · exact ordinary h.2.2.2
  | khash =>
    simp only [proposed,key,reduceCtorEq,false_and,if_false]
    rcases h with h | h | h | h | h
    · exact ordinary h.2.2
    · exact ordinary h.2.2.2
    · exact ordinary h.2.2.2
    · exact ordinary h.2.2.2
    · exact ordinary h.2.2.2

def inventory : List Affix := [.ka,.ac,.ta,.inAff,.khash]

def grants (f : Frame) : List (Affix × List Part) :=
  (inventory.filter fun a => offerAt ⟨f,.grant (proposed f a)⟩ a).map
    fun a => (a,proposed f a)

theorem grants_iff (f : Frame) (a : Affix) (xs : List Part) :
    (a,xs) ∈ grants f ↔ License ⟨f,.grant xs⟩ a := by
  have listed (b : Affix) : b ∈ inventory := by cases b <;> decide
  simp only [grants,List.mem_map,List.mem_filter,listed,true_and,offerAt_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨b,h,rfl,rfl⟩
    exact h
  · intro h
    obtain rfl := reconstruct h
    exact ⟨a,h,rfl,rfl⟩

/-! ## One simultaneous scan of the original citation -/

abbrev Position := Letter × Nat

def site (a : Affix) (z : Position) : ItMarkers.Site :=
  {domain := .affix false false, text := (citation a).map Letter.phone,
   pos := z.2, span := [z.1.phone]}

def initial (a : Affix) (z : Position) : RemainingVoices.MarkQuery :=
  ⟨.affix .other,true,(citation a).map Letter.sound,z.2,z.1.sound⟩

def mark (a : Affix) (z : Position) :=
  ItMarkers.atEnd .mark (site a z) || RemainingVoices.markRun (initial a z) ||
    ItMarkers.affixStart ItMarkers.lashaku (site a z)

def IsIt (a : Affix) (z : Position) :=
  ItMarkers.finalSpec (site a z) ∨ RemainingVoices.markSpec (initial a z) ∨
    ItMarkers.startSpec ItMarkers.lashakuSpec (site a z)

-- connects: Panini.Certified.ItMarkers | Panini.Certified.RemainingVoices | mark_iff | Judge a single original position by the final and both applicable onset rules before removing anything.
theorem mark_iff (a : Affix) (z : Position) : mark a z = true ↔ IsIt a z := by
  simp only [mark,IsIt,Bool.or_eq_true,ItMarkers.exactFinal.iff_spec,
    RemainingVoices.exactCutu.iff_spec,ItMarkers.exactLashaku.iff_spec,or_assoc]

inductive Cell where
  | it (l : Letter)
  | keep (l : Letter)
  deriving DecidableEq

def Cell.asBlock : Cell → ItMarkers.Block
  | .it l => .it l.phone []
  | .keep l => .sound l.phone

def Cell.marker : Cell → Option Char
  | .it l => some l.code
  | .keep _ => none

def scan (a : Affix) (zs : List Position) : List Cell :=
  zs.map fun z => if mark a z then .it z.1 else .keep z.1

def log (a : Affix) := scan a (citation a).zipIdx

inductive Segmented (a : Affix) : List Position → List Cell → Prop where
  | nil : Segmented a [] []
  | drop {z zs cs} : IsIt a z → Segmented a zs cs →
      Segmented a (z :: zs) (.it z.1 :: cs)
  | keep {z zs cs} : ¬ IsIt a z → Segmented a zs cs →
      Segmented a (z :: zs) (.keep z.1 :: cs)

theorem segmented_iff (a : Affix) (zs : List Position) (cs : List Cell) :
    Segmented a zs cs ↔ cs = scan a zs := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | drop m _ ih => simp [scan,mark_iff,m,ih]
    | keep m _ ih => simp [scan,mark_iff,m,ih]
  · rintro rfl
    induction zs with
    | nil => exact .nil
    | cons z zs ih =>
      by_cases m : IsIt a z
      · simpa [scan,mark_iff,m] using Segmented.drop m ih
      · simpa [scan,mark_iff,m] using Segmented.keep m ih

def residue (cs : List Cell) :=
  (cs.map Cell.asBlock).flatMap ItMarkers.Block.overt

theorem deletion_iff (a : Affix) (v : List Phone) :
    ItMarkers.deletionSpec ⟨(log a).map Cell.asBlock,v⟩ ↔ residue (log a) = v := by
  have present : ((log a).map Cell.asBlock).any (fun b => b.overt.isEmpty) = true := by
    cases a <;> rfl
  rw [← ItMarkers.exactDeletion.iff_spec]
  simp only [ItMarkers.erase,present,Bool.true_and,decide_eq_true_eq,residue]

def inventoryOf (cs : List Cell) := cs.filterMap Cell.marker

def designation (cs : List Cell) (c : B063.Class) : Absolutives.Designation :=
  {basis := .dhatoh, personal := none, markers := inventoryOf cs, out := [c]}

def classify (cs : List Cell) (c : B063.Class) :=
  Absolutives.assigns (designation cs c) c

def Classified (ms : List Char) (c : B063.Class) :=
  (c = .sarvadhatuka ∧ 'ś' ∈ ms) ∨ (c = .ardhadhatuka ∧ 'ś' ∉ ms)

theorem classify_iff (cs : List Cell) (c : B063.Class) :
    classify cs c = true ↔ Classified (inventoryOf cs) c := by
  cases c with
  | sarvadhatuka =>
    rw [classify,Absolutives.exactSarva.iff_spec]
    simp [Absolutives.SarvaSpec,designation,Classified]
  | ardhadhatuka =>
    rw [classify,Absolutives.exactRemainder.iff_spec]
    simp [Absolutives.RemainderSpec,designation,Classified]

/-! ## The initial śap proposal -/

def verb : Base → PastStems.Base
  | .root r => .lex r
  | .derived r a => if a = "ṇic" then .nic r else .other (r ++ "+" ++ a)

def useOf : Meaning → PastStems.Use
  | .agent => .agent
  | .action => .action
  | _ => .other

abbrev Slot := Option PastStems.Marker

def stemSite (f : Frame) (m : Slot) (a : Affix) (c : B063.Class) : PastStems.Input :=
  {root := verb f.base, preverbs := f.prep.reverse, meaning := useOf f.meaning,
   vedic := f.vedic, current := m, next := .other (key a), sarva := c == .sarvadhatuka}

def proposeSap (f : Frame) (m : Slot) (a : Affix) (c : B063.Class) :=
  PastStems.run PastStems.sap (PastStems.trial (stemSite f m a c) .sap)

theorem proposeSap_iff (f : Frame) (m : Slot) (a : Affix) (c : B063.Class) :
    proposeSap f m a c = true ↔
      c = .sarvadhatuka ∧ m = none ∧ f.meaning = .agent := by
  have g : PastStems.Gives (PastStems.trial (stemSite f m a c) .sap) .sap :=
    (PastStems.shape_iff _ _ _ _ _).mp rfl
  rw [proposeSap,PastStems.exactSap.iff_spec,PastStems.Sap,and_iff_left g]
  cases e : f.meaning <;>
    simp [PastStems.Stem,PastStems.Vacant,PastStems.Agent,PastStems.trial,
      stemSite,useOf,e,and_assoc]

structure Result where
  parts : List Part
  markers : List Char
  body : List Phone
  label : B063.Class
  offersSap : Bool
  deriving DecidableEq

def complete (f : Frame) (m : Slot) (p : Affix × List Part) (c : B063.Class) : Result :=
  let cs := log p.1
  ⟨p.2,inventoryOf cs,residue cs,c,proposeSap f m p.1 c⟩

def labels : List B063.Class := [.sarvadhatuka,.ardhadhatuka]

def run (f : Frame) (m : Slot := none) : List Result :=
  (grants f).flatMap fun p =>
    (labels.filter (classify (log p.1))).map (complete f m p)

/-- An explanation starts from the proposed full formation. The marker
list and the remaining phones must come from a single segmentation. -/
def Reading (f : Frame) (m : Slot) (r : Result) : Prop :=
  ∃ a cs, License ⟨f,.grant r.parts⟩ a ∧ Segmented a (citation a).zipIdx cs ∧
    r.markers = inventoryOf cs ∧
    ItMarkers.deletionSpec ⟨cs.map Cell.asBlock,r.body⟩ ∧
    Classified r.markers r.label ∧
    (r.offersSap = true ↔ r.label = .sarvadhatuka ∧ m = none ∧ f.meaning = .agent)

-- connects: Panini.Certified.AgentNouns | Panini.Certified.ItMarkers | run_iff | A licensed formation supplies the original citation for simultaneous marking and deletion.
-- connects: Panini.Certified.Absolutives | Panini.Certified.PastStems | run_iff | Pass each classification from the deleted markers to the agent śap test on the same verbal base.
theorem run_iff (f : Frame) (m : Slot) (r : Result) :
    r ∈ run f m ↔ Reading f m r := by
  simp only [run,List.mem_flatMap,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨a,xs⟩,grant,c,⟨_,cl⟩,rfl⟩
    exact ⟨a,log a,(grants_iff f a xs).mp grant,
      (segmented_iff ..).mpr rfl,rfl,(deletion_iff ..).mpr rfl,
      (classify_iff ..).mp cl,proposeSap_iff f m a c⟩
  · rcases r with ⟨xs,ms,ys,c,b⟩
    rintro ⟨a,cs,grant,parse,markers,heard,cl,sap⟩
    have e : cs = log a := (segmented_iff ..).mp parse
    subst cs
    change ms = inventoryOf (log a) at markers
    subst ms
    have v : residue (log a) = ys := (deletion_iff ..).mp heard
    subst ys
    have t : proposeSap f m a c = b :=
      Bool.eq_iff_iff.mpr ((proposeSap_iff f m a c).trans sap.symm)
    refine ⟨(a,xs),(grants_iff f a xs).mpr grant,c,⟨?_,(classify_iff ..).mpr cl⟩,?_⟩
    · cases c <;> decide
    · simp only [complete,t]

/-! ## Recover the lexical grounds from a downstream proposal -/

/-- The productive and lexical conditions for pac can hold together.
Only the kūla branch admits a preverb, and it requires ud alone. -/
def Grounds (f : Frame) :=
  (Prefixed f "ud" ∧ f.word = "kūla" ∧ (f.base = .root "ruj" ∨ f.base = .root "vah")) ∨
  (Object f ∧ (f.base = .derived "ej" "ṇic" ∨
    (f.base = .root "lih" ∧ (f.word = "vaha" ∨ f.word = "abhra")) ∨
    (f.base = .root "pac" ∧
      (.measuredQuantity ∈ f.traits ∨ f.word = "mita" ∨ f.word = "nakha"))))

theorem grounds_iff (f : Frame) (xs : List Part) :
    License ⟨f,.grant xs⟩ .khash ↔ Grounds f ∧ xs = build f "khaś" := by
  simp only [License,ShakeSpec,BankSpec,LickSpec,MeasureSpec,NailSpec,Takes,
    Decision.grant.injEq,formation_iff,exists_eq_left']
  constructor
  · rintro (⟨o,e,r⟩ | ⟨p,w,b,r⟩ | ⟨o,l,w,r⟩ | ⟨o,c,m,r⟩ | ⟨o,c,w,r⟩)
    · exact ⟨.inr ⟨o,.inl e⟩,r⟩
    · exact ⟨.inl ⟨p,w,b⟩,r⟩
    · exact ⟨.inr ⟨o,.inr (.inl ⟨l,w⟩)⟩,r⟩
    · exact ⟨.inr ⟨o,.inr (.inr ⟨c,.inl m⟩)⟩,r⟩
    · exact ⟨.inr ⟨o,.inr (.inr ⟨c,.inr w⟩)⟩,r⟩
  · rintro ⟨⟨p,w,b⟩ | ⟨o,e | ⟨l,w⟩ | ⟨c,m|w⟩⟩,r⟩
    · exact .inr (.inl ⟨p,w,b,r⟩)
    · exact .inl ⟨o,e,r⟩
    · exact .inr (.inr (.inl ⟨o,l,w,r⟩))
    · exact .inr (.inr (.inr (.inl ⟨o,c,m,r⟩)))
    · exact .inr (.inr (.inr (.inr ⟨o,c,w,r⟩)))

def sapResult (f : Frame) : Result :=
  ⟨build f "khaś",['K','ś'],[oral .a],.sarvadhatuka,true⟩

/-- An observable śap proposal fixes the entire marked analysis, even
though its surviving vowel alone would also fit ka, ac and ṭa. -/
theorem sap_iff (f : Frame) (m : Slot) (r : Result) :
    r ∈ run f m ∧ r.offersSap = true ↔ Grounds f ∧ m = none ∧ r = sapResult f := by
  rw [run_iff]
  constructor
  · rcases r with ⟨xs,ms,v,c,b⟩
    rintro ⟨⟨a,cs,g,seg,history,d,cl,s⟩,yes⟩
    obtain ⟨label,slot,_⟩ := s.mp yes
    change c = .sarvadhatuka at label
    change b = true at yes
    have eq : cs = log a := (segmented_iff ..).mp seg
    subst c b cs
    change ms = inventoryOf (log a) at history
    subst ms
    have hasSh : 'ś' ∈ inventoryOf (log a) := by
      rcases cl with h | h
      · exact h.2
      · cases h.1
    have only : a = .khash := by
      have iffSh (k : Affix) : 'ś' ∈ inventoryOf (log k) ↔ k = .khash := by
        cases k <;> decide
      exact (iffSh a).mp hasSh
    subst a
    obtain ⟨grounds,parts⟩ := (grounds_iff f xs).mp g
    have out : residue (log .khash) = v := (deletion_iff ..).mp d
    subst xs v
    exact ⟨grounds,slot,rfl⟩
  · rintro ⟨grounds,rfl,rfl⟩
    have meaning : f.meaning = .agent := by
      rcases grounds with h | h
      · exact h.1.1
      · exact h.1.1.1
    exact ⟨⟨.khash,log .khash,(grounds_iff ..).mpr ⟨grounds,rfl⟩,
      (segmented_iff ..).mpr rfl,rfl,(deletion_iff ..).mpr rfl,
      .inl ⟨rfl,(by decide : 'ś' ∈ ['K','ś'])⟩,iff_of_true rfl ⟨rfl,rfl,meaning⟩⟩,rfl⟩


/-! ## Examples and exclusions

The first five use the lexical analyses cited under 3.2.6, 10, 18, 27
and 31 in AgentNouns. The last test supplies both the lexical key and
the measure feature to check overlapping pac proposals.
-/

private def cow : Frame := {base := .root "dā",word := "go",prep := ["pra"]}
private def armor : Frame :=
  {base := .root "hṛ",word := "kavaca",traits := [.lift,.lifeStage]}
private def front : Frame := {base := .root "sṛ",word := "agra",link := .agent}
private def chant : Frame := {base := .root "san I",word := "go",vedic := true}
private def river : Frame := {base := .root "vah",word := "kūla",prep := ["ud"]}

theorem witnesses :
    run cow = [⟨[.nominal "go",.preverb "pra",.verb (.root "dā"),.krt "ka"],
      ['k'],[oral .a],.ardhadhatuka,false⟩] ∧
    run armor = [⟨[.nominal "kavaca",.verb (.root "hṛ"),.krt "ac"],
      ['c'],[oral .a],.ardhadhatuka,false⟩] ∧
    run front = [⟨[.nominal "agre",.verb (.root "sṛ"),.krt "ṭa"],
      ['ṭ'],[oral .a],.ardhadhatuka,false⟩] ∧
    run chant = [⟨[.nominal "go",.verb (.root "san I"),.krt "in"],
      ['n'],[oral .i],.ardhadhatuka,false⟩] ∧
    run river = [⟨[.nominal "kūla",.preverb "ud",.verb (.root "vah"),.krt "khaś"],
      ['K','ś'],[oral .a],.sarvadhatuka,true⟩] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    run {cow with prep := ["pra","sam"]} = [] ∧
    run {armor with traits := [.lift]} = [] ∧
    run {front with word := "agre"} = [] ∧
    run {front with word := "pūrva",link := .object} = [] ∧
    run {chant with vedic := false} = [] ∧
    run {river with prep := []} = [] ∧
    run river (some .sap) = [{sapResult river with offersSap := false}] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def both : Frame :=
  {base := .root "pac",word := "mita",traits := [.measuredQuantity]}

theorem overlap :
    measure (attach both "khaś") = true ∧ nail (attach both "khaś") = true ∧
    run both = [sapResult both] ∧
    run {both with traits := []} = [sapResult both] ∧
    run {both with word := "prastha"} = [sapResult {both with word := "prastha"}] ∧
    run {both with word := "prastha",traits := []} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.AgentGrant
