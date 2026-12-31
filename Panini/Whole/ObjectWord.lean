import Panini.Whole.LostStop
import Panini.Whole.KrtRole
import Panini.Whole.PartJoin

/-!
# A tree driven by the wind

LostStop ends with the phonological alternatives of nud. KrtRole needs
a formed participle and PartJoin starts with a supplied kta head and
dependency. Here the original affix phones, calendar and root contact
supply both the lexical history and the actual head of the dependent
construction. The kṛt expression on the patient closes that very slot
before the choice of dependent. We retain the compound stem and its
new nominative, or the free head stem and both independent words.

Scope: unprefixed nud 'impel', ordinary past, no intervening augment,
intended object, no inception, special motion or locus reading. Input
gives the prepared root, gap, predicate, actor and patient occurrence
IDs, earlier expressions, proposed dependent seat and grouping. Only
the two participant seats are tested, with no additional case grounds.
The agent is an ordinary masculine or neuter short-a stem, with an
arbitrary number. The head agrees with a singular masculine or neuter
patient. Assume the ordinary descriptive reading of PartJoin, simple
internal contact without special stem change, aluk or samāsānta.
We conservatively exclude a first member containing any ṇatva trigger.
No accent, external sandhi, account of iṭ choice or free patient syntax.
A rejection concerns this construction alone.

* Kāśikā and Nyāsa on nud in the sense of impelling and its two forms
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.56.htm
* Kāśikā on the object denoted by ordinary transitive kta
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.70.htm
* Bālamanoramā's kta reading of kartṛkaraṇe kṛtā bahulam (2.1.32
  in the Kāśikā), as in PartJoin and AttestedLimits
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.31.htm
* Mahābhārata 7.141.30 has vātanunna before iva in the simile of
  the tree. We construe the wind as agent. The pause forms below
  are predictions, including the other consonant alternative.
  https://gretil.sub.uni-goettingen.de/gretil/1_sanskr/2_epic/mbh/sas/b07/b07c141.htm
-/

namespace Panini.Whole.ObjectWord
open Batch Certified Grammar
open B063 (Case Count)
open CaseAssignment (Expression Unexpressed)
open LostStop (Text)

structure Input where
  lex : LostStop.Input
  valency : Absolutives.Valency
  event : Nat
  actor : Nat
  patient : Nat
  seat : KrtRole.Seat
  left : String
  gender : Paradigm.Gender
  num : Count
  headGender : Paradigm.Gender
  leftUnit : Nat := 0
  headUnit : Nat := 0
  prior : List Expression := []

def frame (x : Input) (z : LostStop.Trace) (w : Text) : KrtRole.Frame :=
  { family := .kta .past, verb := {key := .other}, stem := String.mk w,
    valency := x.valency, event := x.event, actor := x.actor, patient := x.patient,
    ending := z.suffix, prior := x.prior }

/-- Only a labelled kta undergoing the ordinary object analysis can
supply the bare participial history required by the second study. -/
def gate (x : Input) (z : LostStop.Trace) (w : Text) : Bool :=
  x.lex.root == .nud && x.lex.affix == .kta &&
  !(x.left.data.any Integration.Retroflex.trigger) &&
  (KrtRole.roles (frame x z w)).contains .object

def request (x : Input) (z : LostStop.Trace) (w : Text) : PartJoin.Input :=
  let f := frame x z w
  { arg := ⟨KrtRole.slot f x.seat,KrtRole.marks f .object⟩,
    left := x.left, gender := x.gender, num := x.num,
    head := f.stem, headGender := x.headGender,
    leftUnit := x.leftUnit, headUnit := x.headUnit }

/-- Keep the suffix residue and the pre-devoicing joint alongside the
audible head. The latter, not the former, enters both spelling paths. -/
abbrev Trace := (LostStop.Trace × Text) × PartJoin.Trace
abbrev Result := String × List String

def visit (x : Input) (p : LostStop.Trace × Text) : List (Trace × Result) :=
  if gate x p.1 p.2 then
    (PartJoin.run (request x p.1 p.2)).map fun q =>
      let stem := if q.1.2 then x.left ++ String.mk p.2 else String.mk p.2
      ((p,q.1),stem,q.2)
  else []

def run (x : Input) := (LostStop.run x.lex).flatMap (visit x)

/-! Independent evidence in terms of the teaching, two sound histories,
the original expression records and ordinary inverse nominal analyses. -/

def Source (x : Input) :=
  x.lex.root = .nud ∧ x.lex.affix = .kta ∧
  x.lex.citation = [LostStop.k,LostStop.t,B008.oral .a] ∧
  Tense.Past x.lex.time ∧ x.lex.gap = [] ∧ x.valency = .objectIntended ∧
  ¬ ∃ c ∈ x.left.data, Integration.Retroflex.trigger c = true

def Material (z : LostStop.Trace) (w : Text) :=
  z.suffix = ['t','a'] ∧
    ((z.joint = "nunna".toList ∧ w = "nunna".toList) ∨
     (z.joint = "nudta".toList ∧ w = "nutta".toList))

def Agent (x : Input) :=
  x.seat = .actor ∧ x.actor ≠ x.event ∧
  Unexpressed ⟨⟨x.event,x.actor,.agent⟩,x.prior⟩ ∧
  PartJoin.Admitted x.left

def Domain (x : Input) := Source x ∧ Agent x

def Surface (x : Input) (w : Text) (joined : Bool) (s : String) (ws : List String) :=
  if joined then
    s = x.left ++ String.mk w ∧
    ∃ r, (.nom,.sg) ∈ Paradigm.analyze s x.headGender r ∧ [r] = ws
  else
    s = String.mk w ∧
    ∃ l, (.instr,x.num) ∈ Paradigm.analyze x.left x.gender l ∧
      ∃ r, (.nom,.sg) ∈ Paradigm.analyze s x.headGender r ∧ [l,r] = ws

def Allows (x : Input) (t : Trace) (r : Result) :=
  Domain x ∧ Material t.1.1 t.1.2 ∧ t.2.1 = .instr ∧
  (t.2.2 = true → x.leftUnit = x.headUnit) ∧
  Surface x t.1.2 t.2.2 r.1 r.2

/-- The interfaces do not match on arbitrary SLP1 words. In particular
the capital C of chid is outside the lower-case IAST stem alphabet. -/
theorem chid_obstruction (z : LostStop.Trace) (w : Text)
    (h : (z,w) ∈ LostStop.run (LostStop.short .chid)) :
    ¬ PartJoin.Admitted (String.mk w) := by
  have hw : w ∈ LostStop.grammar.outputs (LostStop.short .chid) :=
    List.mem_map.mpr ⟨(z,w),h,rfl⟩
  rw [LostStop.examples.1,List.mem_singleton] at hw
  subst w
  rintro ⟨b,hb⟩
  have e := (Nominal.parse_iff _ _).mpr hb
  change none = some b at e
  contradiction

theorem gate_iff (x : Input) (z : LostStop.Trace) (w : Text) :
    gate x z w = true ↔ x.lex.root = .nud ∧ x.lex.affix = .kta ∧
      x.valency = .objectIntended ∧
      ¬ ∃ c ∈ x.left.data, Integration.Retroflex.trigger c = true := by
  have role : Absolutives.Denoted.object ∈ KrtRole.roles (frame x z w) ↔
      x.valency = .objectIntended := by
    rw [KrtRole.roles_iff]
    simp [KrtRole.Meaning,KrtRole.Reading,KrtRole.Passive,frame]
  simp only [gate,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,List.any_eq_true,List.contains_iff_mem,role,and_assoc,and_left_comm,and_comm]

-- connects: Panini.Whole.LostStop | Panini.Whole.KrtRole | source_iff | Both post-contact stems and just their proper joint histories survive the transitive object test on the generated kta.
theorem source_iff (x : Input) (z : LostStop.Trace) (w : Text) :
    (z,w) ∈ LostStop.run x.lex ∧ gate x z w = true ↔ Source x ∧ Material z w := by
  rw [LostStop.exact_run,gate_iff]
  by_cases r : x.lex.root = .nud
  · by_cases a : x.lex.affix = .kta
    · have mat : LostStop.Outcome .nud ['a'] z w ↔ Material z w := by
        cases z
        simp only [LostStop.Outcome, Material, LostStop.Trace.mk.injEq, eq_self,
          or_true, true_or, true_and, and_assoc, ← and_or_left]
        rfl
      simp only [LostStop.Derives,r,a,mat,Source,eq_self,reduceCtorEq,false_and,
        true_and,or_false,and_assoc,and_comm,and_left_comm]
    · simp [Source,a]
  · simp [Source,r]

theorem compatible {z : LostStop.Trace} {w : Text} (h : Material z w) :
    PartJoin.Admitted (String.mk w) ∧
      ∃ a ∈ PartJoin.consonants, w.head? = some a := by
  rcases h.2 with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact ⟨⟨"nunn",(Nominal.parse_iff _ _).mp rfl⟩,'n',by decide,rfl⟩
  · exact ⟨⟨"nutt",(Nominal.parse_iff _ _).mp rfl⟩,'n',by decide,rfl⟩

-- connects: Panini.Whole.KrtRole | Panini.Whole.PartJoin | selected_iff | Marking the patient on this occurrence rules out an accusative dependent and leaves only an outstanding agent instrumental.
theorem selected_iff (x : Input) (z : LostStop.Trace) (w : Text) (c : Case)
    (h : Material z w) :
    PartJoin.Selected (request x z w) c ↔ Agent x ∧ c = .instr := by
  have adm := (compatible h).1
  have free : Unexpressed (request x z w).arg ↔
      KrtRole.Free (frame x z w) .object x.seat :=
    KrtRole.expression _ _ _
  simp only [PartJoin.Selected,PartJoin.Domain,PartJoin.Eligible,free]
  cases e : x.seat <;>
    simp [PartJoin.Base,PartJoin.Actor,PartJoin.Restore,request,frame,KrtRole.slot,
      KrtRole.Free,KrtRole.Seat.denotes,Agent,e,adm,and_assoc,and_comm,and_left_comm]

theorem joint_iff (x : Input) (z : LostStop.Trace) (w : Text)
    (h : Material z w) (a : Agent x) :
    PartJoin.Joint (request x z w) .instr ↔ x.leftUnit = x.headUnit := by
  have ct : PartJoin.Contact (request x z w) := (compatible h).2
  have pt : AttestedLimits.Participial (PartJoin.history (request x z w)) := .bare
  simp only [PartJoin.Joint,ct,pt,true_and,and_true,reduceCtorEq,false_and,false_or,eq_self]
  simp [PartJoin.Actor,request,frame,KrtRole.slot,a.1,a.2.1]

private theorem raw_iff (x : Input) (z : LostStop.Trace) (w : Text)
    (c : Case) (b : Bool) (s : String) (ws : List String) :
    (((z,w),c,b),s,ws) ∈ run x ↔
      (Source x ∧ Material z w) ∧
      PartJoin.Allows (request x z w) (c,b) ws ∧
      s = (if b then x.left ++ String.mk w else String.mk w) := by
  rw [← source_iff]
  simp only [run,visit,List.mem_flatMap,List.mem_ite_nil_right,List.mem_map,
    Prod.exists,Prod.mk.injEq,PartJoin.sound_complete]
  constructor
  · rintro ⟨_,_,hz,gg,_,_,_,hp,⟨⟨rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩
    exact ⟨⟨hz,gg⟩,hp,rfl⟩
  · rintro ⟨⟨hz,gg⟩,hp,rfl⟩
    exact ⟨z,w,hz,gg,c,b,ws,hp,⟨⟨rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩

-- connects: Panini.Whole.LostStop | Panini.Whole.PartJoin | sound_complete | The audible stem after optional nasal substitution or devoicing determines the whole nominative or the second word of the phrase, with the original kta history intact.
theorem sound_complete (x : Input) (t : Trace) (r : Result) :
    (t,r) ∈ run x ↔ Allows x t r := by
  rcases t with ⟨⟨z,w⟩,c,b⟩
  rcases r with ⟨s,ws⟩
  rw [raw_iff]
  constructor
  · rintro ⟨⟨src,h⟩,⟨sel,joint,spell⟩,rfl⟩
    obtain ⟨a,rfl⟩ := (selected_iff x z w c h).mp sel
    refine ⟨⟨src,a⟩,h,rfl,fun hb => (joint_iff _ _ _ h a).mp (joint hb),?_⟩
    cases b <;> exact ⟨rfl,spell⟩
  · rintro ⟨⟨src,a⟩,h,hc,joint,spell⟩
    change c = .instr at hc
    subst c
    refine ⟨⟨src,h⟩,⟨(selected_iff _ _ _ _ h).mpr ⟨a,rfl⟩,
      fun hb => (joint_iff _ _ _ h a).mpr (joint hb),?_⟩,?_⟩
    · cases b <;> simp only [Surface,if_true,Bool.false_eq_true,if_false] at spell <;>
        rcases spell with ⟨rfl,hw⟩ <;> exact hw
    · cases b <;> exact spell.1

/-- Both contact histories continue, with both constructions exactly
when the dependency belongs to a common semantic unit. -/
theorem continues (x : Input) (z : LostStop.Trace) (w : Text) (c : Case) (b : Bool) :
    (∃ r, (((z,w),c,b),r) ∈ run x) ↔ Domain x ∧ Material z w ∧
      c = .instr ∧ (b = true → x.leftUnit = x.headUnit) := by
  constructor
  · rintro ⟨r,hr⟩
    have h := (sound_complete _ _ _).mp hr
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  · rintro ⟨⟨src,a⟩,hm,rfl,hj⟩
    obtain ⟨ws,hw⟩ := (PartJoin.continues (request x z w) .instr b).mpr
      ⟨(selected_iff _ _ _ _ hm).mpr ⟨a,rfl⟩,
       fun hb => (joint_iff _ _ _ hm a).mpr (hj hb)⟩
    exact ⟨(_,ws),(raw_iff _ _ _ _ _ _ _).mpr
        ⟨⟨src,hm⟩,(PartJoin.sound_complete _ _ _).mp hw,rfl⟩⟩

def nasal : LostStop.Trace := ⟨"ta".toList,"nunna".toList⟩
def dental : LostStop.Trace := ⟨"ta".toList,"nudta".toList⟩

theorem witness (x : Input) (h : Domain x) :
    ∃ r, (((nasal,"nunna".toList),.instr,false),r) ∈ run x :=
  (continues _ _ _ _ _).mpr ⟨h,⟨rfl,.inl ⟨rfl,rfl⟩⟩,rfl,by simp⟩

theorem progress (x : Input) : Domain x ↔ ∃ t r, Allows x t r := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := witness x h
    exact ⟨_,r,(sound_complete _ _ _).mp hr⟩
  · exact fun ⟨_,_,h⟩ => h.1

def grammar : Pass Input Trace Result :=
  ⟨Domain,Allows,run,sound_complete,progress⟩

/-- Forget the internal history. Recover exactly which *compound stems*
can be inflected, independently of dependent number and head gender. -/
theorem compound_iff (x : Input) (s : String) :
    (∃ t ws, (t,s,ws) ∈ run x ∧ t.2.2 = true) ↔
      Domain x ∧ x.leftUnit = x.headUnit ∧
      (s = x.left ++ "nunna" ∨ s = x.left ++ "nutta") := by
  constructor
  · rintro ⟨⟨⟨z,w⟩,c,b⟩,ws,h,rfl⟩
    have hw := (sound_complete _ _ _).mp h
    have hs : s = x.left ++ String.mk w := hw.2.2.2.2.1
    refine ⟨hw.1,hw.2.2.2.1 rfl,?_⟩
    rcases hw.2.1.2 with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact .inl hs
    · exact .inr hs
  · rintro ⟨h,hj,alt⟩
    have produce (z : LostStop.Trace) (w : Text) (hm : Material z w) :
        ∃ t ws, (t,x.left ++ String.mk w,ws) ∈ run x ∧ t.2.2 = true := by
      obtain ⟨⟨s',ws⟩,hr⟩ := (continues x z w .instr true).mpr
        ⟨h,hm,rfl,fun _ => hj⟩
      have hs : s' = x.left ++ String.mk w := ((raw_iff _ _ _ _ _ _ _).mp hr).2.2
      subst s'
      exact ⟨_,ws,hr,rfl⟩
    rcases alt with rfl|rfl
    · exact produce nasal "nunna".toList ⟨rfl,.inl ⟨rfl,rfl⟩⟩
    · exact produce dental "nutta".toList ⟨rfl,.inr ⟨rfl,rfl⟩⟩

private theorem visit_size (x : Input) (h : Domain x) (z : LostStop.Trace)
    (w : Text) (hm : Material z w) :
    (visit x (z,w)).length = if x.leftUnit = x.headUnit then 2 else 1 := by
  have ok := ((source_iff _ _ _).mpr ⟨h.1,hm⟩).2
  have sel := (selected_iff x z w .instr hm).mpr ⟨h.2,rfl⟩
  obtain ⟨_,hf⟩ := PartJoin.realize_one _ _ false sel
  obtain ⟨_,ht⟩ := PartJoin.realize_one _ _ true sel
  simp only [visit,ok,if_true,List.length_map,PartJoin.run,(PartJoin.select_iff _ _).mpr sel]
  by_cases eq : x.leftUnit = x.headUnit <;>
    simp [PartJoin.branches,PartJoin.join_iff,joint_iff _ _ _ hm h.2,hf,ht,eq]

/-- Two lexical alternatives, two possible groupings, one nominal
history for each of the non-ablative cells. No search with back edges. -/
theorem multiplicity (x : Input) (h : Domain x) :
    (run x).length = if x.leftUnit = x.headUnit then 4 else 2 := by
  obtain ⟨r,a,phones,past,gap,_⟩ := h.1
  have ok := (LostStop.admission x.lex).mpr ⟨past,.inl ⟨a,phones⟩⟩
  have paths : LostStop.run x.lex =
      [(nasal,"nunna".toList),(dental,"nutta".toList)] := by
    rw [LostStop.run,if_pos ok,(LostStop.exposure _ ok).2]
    simp only [LostStop.branches]
    rw [if_pos gap,r,a]
    rfl
  have nn := visit_size x h nasal "nunna".toList ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  have tt := visit_size x h dental "nutta".toList ⟨rfl,.inr ⟨rfl,rfl⟩⟩
  simp only [run,paths,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.length_append,nn,tt]
  split <;> decide

theorem bound (x : Input) : (run x).length ≤ 4 := by
  by_cases h : Domain x
  · rw [multiplicity x h]
    split <;> decide
  · have e : run x = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      rintro ⟨t,r⟩ hr
      exact h ((sound_complete x t r).mp hr).1
    simp [e]

def wind : Input :=
  { lex := LostStop.short .nud, valency := .objectIntended,
    event := 5, actor := 3, patient := 4, seat := .actor,
    left := "vāta", gender := .masc, num := .sg, headGender := .masc }

theorem wind_forms :
    grammar.outputs wind =
      [("nunna",["vātena","nunnaḥ"]),("vātanunna",["vātanunnaḥ"]),
       ("nutta",["vātena","nuttaḥ"]),("vātanutta",["vātanuttaḥ"])] ∧
    grammar.outputs {wind with headUnit := 1} =
      [("nunna",["vātena","nunnaḥ"]),("nutta",["vātena","nuttaḥ"])] := by
  decide +kernel

theorem controls :
    run {wind with seat := .patient} = [] ∧
    run {wind with prior := [⟨⟨5,3,.agent⟩,some .compound⟩]} = [] ∧
    run {wind with valency := .objectUnintended} = [] ∧
    run {wind with lex := LostStop.long .nud} = [] ∧
    run {wind with lex := {wind.lex with citation := [LostStop.t,B008.oral .a]}} = [] ∧
    run {wind with lex := {wind.lex with gap := ['i']}} = [] ∧
    ("vātanudta",["vātanudtaḥ"]) ∉ grammar.outputs wind := by
  rw [wind_forms.1]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide⟩

end Panini.Whole.ObjectWord
