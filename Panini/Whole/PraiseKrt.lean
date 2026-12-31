import Panini.Whole.Arguments
import Panini.Whole.SatChoice
import Panini.Whole.JoinNasal
import Panini.Derivation.ParticipleChoice
import Panini.Certified.Relations

/-!
# Arhann iha and the two sources of arhantam

ParticipleChoice supplies masculine inflection, assumes the praise flag
and compares only middle replacements. PresentWitness treats adhi + iṅ.
Here the root is unprefixed bhvādi arh, active, parasmaipada. An entry in
the ledger records what a particular person deserves on a particular
occasion. Use the two commendatory construals of learning and honour and
the punitive construal of death in Kāśikā 3.2.133. No inference from a
bare object noun, an entitlement belonging to someone else, or silence
about punishment. These are the only senses considered.

Kāśikā gives arhann iha bhavān vidyām and arhann iha bhavān pūjām,
contrasted with finite arhati cauro vadham. Bālamanoramā explains the
commendation conveyed by worthiness of honour.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.133.htm

One masculine singular head has either intrinsic content alone or a
single ordinary object relation to a different matrix predicate. Marks
give prior expressions of roles in that matrix. The participle agrees
with this head. The matrix object is the person, distinct from what he
deserves. Consider the direct grant and the ordinary obligatory oblique
replacement only. In first-case agreement leave laṭ alone on the ordinary
route, as in the basic contrast at 124. We do not extrapolate the
additional first-case examples introduced by kvacit to arh. Finite
inflection, vocatives, signs and causes are outside the fragment. Two
sources here mean two local analyses, without a claim of free variation.

Kāśikā on independence, ordinary case, the present, substitution and sat
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.54.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.2.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.46.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.123.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.124.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.127.htm

Use the actual strong singulars in connected speech before an already
segmented vowel-initial pada. No accent, pauses or changes within that
pada. The accusative continuation is predicted. Kāśikā on num and the
external contacts, especially the vowel counterexample under 23 and the
right-hand augment under 32
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.70.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.32.htm
-/

namespace Panini.Whole.PraiseKrt

open Batch Certified
open B126 (Phone Form)
open CaseAssignment (Expression Argument Unexpressed)
open Sibilants (Ac lit)
open Derivation.ParticipleChoice (inflect direct_cells)

inductive Due where
  | learning | honour | death
  deriving DecidableEq

structure Input where
  time : Tense.Calendar
  act : Nat
  scene : B015.Scene
  person : Nat
  head : Nat
  records : List (Nat × Nat × Due)
  matrix : Option Nat := none
  marks : List Expression := []
  initial : Phone
  rest : Form

def Praised (i : Input) :=
  (i.act,i.person,Due.learning) ∈ i.records ∨ (i.act,i.person,Due.honour) ∈ i.records

def ObjectOf (i : Input) (e : Nat) : Argument := ⟨⟨e,i.head,.object⟩,i.marks⟩

def Oblique (i : Input) := ∃ e, i.matrix = some e ∧ Unexpressed (ObjectOf i e)

def Live (i : Input) :=
  i.matrix ≠ some i.act ∧ i.person = i.head ∧ Ac (.plain i.initial) ∧
  Tense.Present i.time ∧ Relations.Principal i.scene i.person ∧
  (Praised i ∨ (i.act,i.person,Due.death) ∈ i.records)

def Domain (i : Input) := Live i ∧ (Praised i ∨ Oblique i)

def oblique (i : Input) :=
  i.matrix.any fun e => Arguments.ordinary (Cases.canonical (ObjectOf i e) .sg .acc)

theorem oblique_iff (i : Input) : oblique i = true ↔ Oblique i := by
  cases h : i.matrix with
  | none => simp [oblique,Oblique,h]
  | some e =>
    have p : (Cases.canonical (ObjectOf i e) .sg .acc).input.target.role = .object := rfl
    simp [oblique,Oblique,h,Arguments.ordinary_exact,Arguments.Prescribed,p,Arguments.row]
    rfl

def agent (i : Input) := Relations.agentRun ⟨i.scene,i.person,[.kartr]⟩

def merit (i : Input) :=
  [Due.learning,.honour].any fun d => i.records.contains (i.act,i.person,d)

def eligible (i : Input) :=
  i.matrix != some i.act && i.person == i.head && Sibilants.ac (.plain i.initial) &&
  Tense.going i.time && agent i && (merit i || i.records.contains (i.act,i.person,.death))

theorem merit_iff (i : Input) : merit i = true ↔ Praised i := by
  simp [merit,Praised]

theorem agent_iff (i : Input) : agent i = true ↔ Relations.Principal i.scene i.person := by
  simp [agent,Relations.exactAgent.iff_spec,Relations.agentSpec]

theorem eligible_iff (i : Input) : eligible i = true ↔ Live i := by
  simp [eligible,Live,Sibilants.ac_iff,Tense.going_iff,agent_iff,merit_iff,and_assoc]

def claim (i : Input) : Habitual.Query :=
  let q : Habitual.Query :=
    {stem := .root "arh",present := Tense.going i.time,
     role := if agent i then .agent else .other,
     readings := if merit i then [.praise] else [],result := .give []}
  {q with result := .give (Habitual.attach q "śatṛ")}

-- connects: Panini.Certified.Relations | Panini.Certified.Habitual | praise_iff | The principal of this event and the entitlement recorded for that person jointly license direct śatṛ.
theorem praise_iff (i : Input) :
    Habitual.praise (claim i) = true ↔
      Praised i ∧ Tense.Present i.time ∧ Relations.Principal i.scene i.person := by
  rw [Habitual.exactPraise.iff_spec, ← merit_iff, ← Tense.going_iff, ← agent_iff]
  cases a : agent i <;> cases m : merit i <;>
    simp [Habitual.Praise,Habitual.Direct,Habitual.Actor,← Habitual.takes_iff,claim,
      Habitual.attach,Habitual.assemble,a,m]

def agreement (i : Input) : KrtQualifications.PresentUse :=
  {beforeStep := .lat, afterStep := .lat, pada := .parasmai, participant := i.person,
   target := .agrees i.head (if oblique i then .second else .first), act := i.act}

inductive Route where
  | special | ordinary
  deriving DecidableEq

/-- Keep the finite sign when it can stay. The sat test will have to
distinguish this live proposal from a participle. -/
def sign (i : Input) : Route → Tense.Sign
  | .special => .shatr
  | .ordinary =>
    if Participle.stay (agreement i) then .lat else Participle.satSign (agreement i)

def general (i : Input) :=
  Tense.ongoing {time := i.time,result := .give .lat} &&
  (Participle.options (agreement i)).contains (sign i .ordinary)

-- connects: Panini.Whole.Arguments | Panini.Whole.SatChoice | priority | An unexpressed matrix object forces the parasmaipada substitute. With no open role the finite sign can stay.
theorem priority (i : Input) (h : Live i) :
    general i = true ∧
    (sign i .ordinary = .shatr ↔ Oblique i) ∧
    (sign i .ordinary = .lat ↔ ¬ Oblique i) := by
  have r : Participle.Replaces (agreement i) :=
    ⟨rfl,.inl (.inr (.inr ⟨if oblique i then .second else .first,
      by simp [agreement,h.2.1]⟩))⟩
  have t : Tense.ongoing {time := i.time,result := .give .lat} = true :=
    (Tense.exactPresent.iff_spec _).mpr ⟨h.2.2.2.1,rfl⟩
  have s : Participle.Stays (agreement i) ↔ oblique i = false := by
    cases b : oblique i <;>
      simp [Participle.Stays,Participle.Forced,KrtQualifications.Pointing,agreement,b,h.2.1]
  have stay := (Participle.stay_iff (agreement i)).trans s
  have sat : Participle.satSign (agreement i) = .shatr := rfl
  cases b : oblique i <;>
    simp [general,t,sign,stay,Participle.options_iff,r,s,sat,← oblique_iff,b]

def offers (i : Input) (r : Route) :=
  eligible i && (match r with | .special => Habitual.praise (claim i) | .ordinary => general i)
    && Tense.sat (sign i r)

def Ground (i : Input) : Route → Prop
  | .special => Praised i
  | .ordinary => Oblique i

theorem offers_iff (i : Input) (r : Route) :
    offers i r = true ↔ Live i ∧ Ground i r := by
  by_cases h : Live i
  · have sh : Tense.SatLaw .shatr := .first
    have no : ¬ Tense.SatLaw .lat := by intro a; cases a
    cases r with
    | special =>
      simp [offers,eligible_iff,h,praise_iff,sign,Tense.exactSat.iff_spec,sh,
        Ground,h.2.2.2.1,h.2.2.2.2.1]
    | ordinary =>
      obtain ⟨g,a,b⟩ := priority i h
      by_cases k : Oblique i
      · simp [offers,eligible_iff,h,g,a.mpr k,Tense.exactSat.iff_spec,sh,Ground,k]
      · simp [offers,eligible_iff,h,g,b.mpr k,Tense.exactSat.iff_spec,no,Ground,k]
  · simp [offers,eligible_iff,h]

theorem selected (i : Input) (r : Route) (h : Live i ∧ Ground i r) :
    sign i r = .shatr := by
  cases r
  · rfl
  · exact (priority i h.1).2.1.mpr h.2

structure Site where
  suffix : Tense.Sign
  second : Bool
  initial : Phone
  rest : Form

def site (i : Input) (r : Route) : Site := ⟨sign i r,oblique i,i.initial,i.rest⟩

def select : Pass Input Route Site where
  accepts := Domain
  allows i r s := (Live i ∧ Ground i r) ∧ s = site i r
  run i := ([Route.special,.ordinary].filter (offers i)).map fun r => (r,site i r)
  checked := by
    intro i r s
    have m : r ∈ [Route.special,.ordinary] := by cases r <;> simp
    simp only [List.mem_map,List.mem_filter,Prod.mk.injEq,offers_iff]
    constructor
    · rintro ⟨_,⟨_,a⟩,rfl,rfl⟩
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨r,⟨m,a⟩,rfl,rfl⟩
  progress := by
    intro i
    constructor
    · rintro ⟨h,p|o⟩
      · exact ⟨.special,_,⟨h,p⟩,rfl⟩
      · exact ⟨.ordinary,_,⟨h,o⟩,rfl⟩
    · rintro ⟨r,_,⟨h,q⟩,_⟩
      cases r
      · exact ⟨h,.inl q⟩
      · exact ⟨h,.inr q⟩

/-! Only the two inflected forms of this fragment enter the contact
stage. Their IAST consists entirely of single SLP1 letters with the same
values. Read the actual final and penultimate phones, never a case flag. -/

def contact (word : String) (v : Phone) (tail : Form) : List Form :=
  let phones : Option Form :=
    (Grammar.Phonemes.readSLP? word).map (fun xs => (xs.map Grammar.Phonemes.to126).reverse)
  match phones with
  | some (Phone.p .n :: a :: before) =>
    JoinNasal.joined.outputs
      {front := before.reverse,before := a,last := .n,onset := none,vowel := v,tail := tail}
  | some (Phone.p .m :: before) =>
    if Sibilants.finalM (Sibilants.propose (lit .m) (.plain v) .anusvara) then []
    else [before.reverse ++ (Phone.p .m :: v :: tail)]
  | _ => []

def surface (second : Bool) (v : Phone) (tail : Form) : Form :=
  [.p .a,.p .r,.p .h,.p .a,.p .n] ++
    (if second then [.p .t,.p .a,.p .m] else [.p .n]) ++ v :: tail

def isolated (second : Bool) := if second then "arhantam" else "arhan"

theorem copy (v : Phone) (tail : Form) (a : Ac (.plain v)) :
    contact "arhan" v tail = [surface false v tail] := by
  let s : JoinNasal.Site :=
    {front := [.p .a,.p .r,.p .h],before := .p .a,last := .n,onset := none,
     vowel := v,tail := tail}
  change JoinNasal.joined.outputs s = _
  have f : JoinNasal.Frame s := ⟨rfl,rfl,rfl,rfl,⟨.a,rfl,by simp [Sibilants.vowels]⟩,a⟩
  have c : JoinNasal.Joint.nn ∈ JoinNasal.offer s :=
    (JoinNasal.offer_iff ..).mpr ⟨f,.inr (.inr ⟨rfl,.inl ⟨.inl rfl,rfl⟩⟩)⟩
  have k : JoinNasal.offer s = [.nn] := by
    have n : s.onset = none := rfl
    cases b : Sibilants.nasalCopy (JoinNasal.query s .nn) <;>
      simp [JoinNasal.offer,(JoinNasal.gate_iff _).mpr f,n,b] at c ⊢
  have next : Sibilants.ac (.plain (JoinNasal.stage s .nn).vowel) = true :=
    (Sibilants.ac_iff _).mpr a
  rw [JoinNasal.joined,Pass.outputs_chain]
  simp only [Pass.outputs,JoinNasal.augment,k,List.map_cons,List.map_nil,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,JoinNasal.finish,next,if_true]
  rfl

theorem retain (v : Phone) (tail : Form) (a : Ac (.plain v)) :
    contact "arhantam" v tail = [surface true v tail] := by
  have n : ¬ Sibilants.Hal (.plain v) := by
    obtain ⟨x,h,hx⟩ := a
    rintro ⟨sym,p,hy⟩
    obtain rfl := Option.some.inj (h.symm.trans p)
    have disjoint : ∀ x ∈ Sibilants.vowels, x ∉ Sibilants.soft ++ Sibilants.hard := by decide
    exact disjoint _ hx hy
  have b : Sibilants.finalM (Sibilants.propose (lit .m) (.plain v) .anusvara) ≠ true := by
    intro bad
    exact n ((Sibilants.exactFinalM.iff_spec _).mp bad).2.2.2.1
  change (if Sibilants.finalM (Sibilants.propose (lit .m) (.plain v) .anusvara)
    then [] else [surface true v tail]) = _
  rw [if_neg b]

def Ready (s : Site) := s.suffix = .shatr ∧ Ac (.plain s.initial)

def realize (s : Site) : List (String × Form) :=
  if s.suffix == .shatr && Sibilants.ac (.plain s.initial) then
    (inflect .deserve .satr (if s.second then .acc else .nom) .sg).flatMap fun w =>
      (contact w s.initial s.rest).map (w,·)
  else []

-- connects: Panini.Derivation.ParticipleChoice | Panini.Whole.JoinNasal | realized | After num and the singular strong endings, only the exposed n of the first case adds a nasal to the following pada.
theorem realized (s : Site) (h : Ready s) :
    realize s = [(isolated s.second,surface s.second s.initial s.rest)] := by
  have c := direct_cells .deserve (if s.second then .acc else .nom) .sg
  change inflect .deserve .satr _ _ = _ at c
  have k : inflect .deserve .satr (if s.second then .acc else .nom) .sg =
      [isolated s.second] := by
    rw [c]
    cases s.second <;> rfl
  simp only [realize,Bool.and_eq_true,beq_iff_eq,Sibilants.ac_iff,h.1,h.2,and_self,
    if_true,k,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  cases b : s.second
  · rw [show isolated false = "arhan" from rfl,copy _ _ h.2]
    rfl
  · rw [show isolated true = "arhantam" from rfl,retain _ _ h.2]
    rfl

def finish : Pass Site String Form where
  accepts := Ready
  allows s w z := Ready s ∧ w = isolated s.second ∧ z = surface s.second s.initial s.rest
  run := realize
  checked := by
    intro s w z
    by_cases h : Ready s
    · simp [realized s h,h]
    · have b : realize s = [] := by
        unfold Ready at h
        simp [realize,Sibilants.ac_iff,h]
      simp [b,h]
  progress := by
    intro s
    exact ⟨fun h => ⟨_,_,h,rfl,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

theorem compatible : select.Feeds finish := by
  rintro i r _ ⟨h,rfl⟩
  exact ⟨selected i r h,h.1.2.2.1⟩

def grammar := select.chain finish compatible

/-- The reference relation uses no case chooser, grant, classifier,
inflector, junction probe or candidate list. -/
def Reading (i : Input) (r : Route) (w : String) (z : Form) :=
  Live i ∧ Ground i r ∧
  ((Oblique i ∧ w = "arhantam" ∧ z = surface true i.initial i.rest) ∨
   (¬ Oblique i ∧ w = "arhan" ∧ z = surface false i.initial i.rest))

theorem path_iff (i : Input) (r : Route) (s : Site) (w : String) (z : Form) :
    ((r,s,w),z) ∈ grammar.run i ↔ s = site i r ∧ Reading i r w z := by
  rw [grammar.checked]
  change ((Live i ∧ Ground i r) ∧ s = site i r) ∧
    (Ready s ∧ w = isolated s.second ∧ z = surface s.second s.initial s.rest) ↔ _
  by_cases e : s = site i r
  · subst s
    by_cases p : Live i ∧ Ground i r
    · have a : Ready (site i r) := compatible i r _ ⟨p,rfl⟩
      simp only [p,a,true_and,Reading,p.1,p.2,← oblique_iff]
      unfold site
      cases oblique i <;> simp [isolated]
    · simp [p,Reading,← and_assoc]
  · simp [e]

-- connects: Panini.Certified.Habitual | Panini.Whole.JoinNasal | sound_complete | Commendation and matrix expression control which sat histories reach the short-vowel nasal copy or an unchanged accusative m.
theorem sound_complete (i : Input) (z : Form) :
    z ∈ grammar.outputs i ↔ ∃ r w, Reading i r w z := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨⟨r,s,w⟩,h⟩
    exact ⟨r,w,((path_iff ..).mp ((grammar.checked ..).mpr h)).2⟩
  · rintro ⟨r,w,h⟩
    exact ⟨(r,site i r,w),(grammar.checked ..).mp ((path_iff ..).mpr ⟨rfl,h⟩)⟩

theorem progress (i : Input) : grammar.run i ≠ [] ↔ Domain i :=
  (grammar.productive i).symm

theorem continues {i r s} (h : (r,s) ∈ select.run i) :
    ∃ w z, ((r,s,w),z) ∈ grammar.run i :=
  select.continues finish compatible h

/-- All scans are structural over finite supplied evidence or fixed
citations. The two acyclic passes introduce no recursive search. -/
theorem count (i : Input) :
    (grammar.outputs i).length =
      (if offers i .special then 1 else 0) + (if offers i .ordinary then 1 else 0) := by
  have one (r : Route) (h : offers i r = true) : (finish.outputs (site i r)).length = 1 := by
    have q : Ready (site i r) := compatible i r _ ⟨(offers_iff ..).mp h,rfl⟩
    simp [Pass.outputs,finish,realized _ q]
  simp only [Pass.outputs,List.length_map] at one
  rw [grammar,Pass.outputs_chain]
  cases a : offers i .special <;> cases b : offers i .ordinary <;>
    simp [Pass.outputs,select,a,b,one]

theorem bounded (i : Input) : (grammar.outputs i).length ≤ 2 := by
  rw [count]
  split <;> split <;> decide

theorem merger (i : Input) (z : Form) :
    (∃ w, Reading i .special w z ∧ Reading i .ordinary w z) ↔
    Live i ∧ Praised i ∧ Oblique i ∧ z = surface true i.initial i.rest := by
  constructor
  · rintro ⟨_,⟨l,p,_⟩,_,o,b⟩
    exact ⟨l,p,o,(b.resolve_right (fun u => u.1 o)).2.2⟩
  · rintro ⟨l,p,o,rfl⟩
    exact ⟨"arhantam",⟨l,p,.inl ⟨o,rfl,rfl⟩⟩,l,o,.inl ⟨o,rfl,rfl⟩⟩

def words (i : Input) := (grammar.outputs i).map GerundStem.write

private def here : Input :=
  {time := ⟨5,1,0,⟨2,none⟩,[]⟩,act := 10,scene := {participants := [1,2],controls := [(1,2)]},
   person := 1,head := 1,records := [(10,1,.honour)],initial := .p .i,rest := [.p .h,.p .a]}

private def punishment : Input := {here with records := [(10,1,.death)]}

theorem attested :
    words here = ["arhanniha"] ∧
    words {here with records := [(10,1,.learning)]} = ["arhanniha"] ∧
    sign punishment .ordinary = .lat ∧ words punishment = [] := by decide

theorem predictions :
    words {here with matrix := some 5} = ["arhantamiha","arhantamiha"] ∧
    words {punishment with matrix := some 5} = ["arhantamiha"] ∧
    words {here with matrix := some 5, marks := [⟨⟨5,1,.object⟩,some .ting⟩]} = ["arhanniha"] ∧
    words {here with matrix := some 5, marks := [⟨⟨5,1,.object⟩,some .sup⟩]} =
      ["arhantamiha","arhantamiha"] := by decide

theorem controls :
    words {here with records := [(11,1,.learning),(10,2,.honour),(10,1,.death)]} = [] ∧
    words {here with person := 2, head := 2, records := [(10,2,.honour)]} = [] ∧
    words {here with head := 2} = [] ∧ words {here with matrix := some 10} = [] ∧
    words {here with time := {here.time with first := ⟨2,some 1⟩}} = [] ∧
    words {here with initial := .p .k} = [] ∧ "arhaniha" ∉ words here ∧
    "arhantaṃiha" ∉ words {here with matrix := some 5} := by decide

end Panini.Whole.PraiseKrt
