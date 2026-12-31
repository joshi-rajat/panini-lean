import Panini.Certified.WordIdentity
import Panini.Whole.HonorClan
import Panini.Whole.Nominal

/-!
# One uninflected survivor for two intended individuals

Two distinct occurrences each introduce one referent. Their cases have
already been assigned. Only ordinary masculine short-a inflection in the
seven non-address cases is in scope, with no accent distinctions. Two
provenances may therefore produce the same word.

* For two common nouns, compare the independently generated prospective
  duals in their own slots (Nyāsa's first account of 1.2.64). Distinct
  meanings are allowed. Equal bhyām or os realizations do not identify
  cases. The cancellation proof below is specific to this paradigm.
* For two patronymics, take a common source and agreement of all
  non-lineage characteristics. The rank possibilities come from the
  genitive analysis and pedigree, in ordinary speech. Check the actual
  citations against them. Retain the gotra occurrence with yuvan, in
  either input order (1.2.65). Both analyses must supply the same pair
  of distinct lexical citations for these ranks. We assume the usual inflection
  of those derivatives after formation, as in gārgyau.
* In both paths the surviving occurrence supplies the stem and case for
  a fresh derivation. The count comes from the two original individuals.
  Preserve the cell, affix and surface history. No dvandva fallback,
  mixed analyses, gender contrasts, kin names, plural luk or generation
  of the two citation stems. Failure excludes only these two paths.

Kāśikā and Nyāsa on the scope of likeness, akṣa and case syncretism
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.64.htm
On Garga, the technical grades and independent differences in meaning
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.65.htm
For the roster decisions see Whole.HonorClan and 4.1.162–165
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
For the seven ordinary dual tails see
https://learnsanskrit.org/guide/nominals/a-stems/
-/

namespace Panini.Whole.PairSurvivor

open Batch.B063 (Case)
open Certified Integration

structure Line where
  source : FamilyNames.Frame
  kin : Lineage.Pedigree
  gotra : String
  yuvan : String
  /-- All further distinguishing grounds, e.g. a regional restriction. -/
  extra : Nat := 0

structure Mention where
  id : Nat
  stem : String
  /-- An individual meaning. For descent the independent shared
  derivational characteristics are supplied separately by Line.extra. -/
  sense : Nat
  cas : Case := .nom
  line : Option Line := none

structure Input where
  first : Mention
  second : Mention
  intent : Retention.Intent := .joint

def orient (x : Input) (right : Bool) : Input :=
  if right then ⟨x.second,x.first,x.intent⟩ else x

def common (x : Input) : Prop :=
  x.intent = .joint ∧ x.first.cas = x.second.cas

def grammatical (a : Mention) : Prop := ∃ b, Nominal.BaseOf a.stem b

def request (x : Input) (a : Mention) : Nominal.Request :=
  ⟨a.stem,.masc,a.cas,[x.first.id,x.second.id].length⟩

def dualTail : Case → String
  | .nom | .acc => "au"
  | .instr | .dat | .abl => "ābhyām"
  | .gen | .loc => "ayoḥ"

theorem projections (x : Input) (a : Mention) {b : String}
    (h : Nominal.BaseOf a.stem b) :
    (Nominal.grammar false).outputs (request x a) = [b ++ dualTail a.cas] := by
  have k (c : Case) (live : Bool) :
      Grammar.Paradigm.tails .masc live c .du = [dualTail c] := by
    cases c <;> cases live <;> decide
  rw [Nominal.agreement]
  change (Grammar.Paradigm.derive? a.stem .masc a.cas 2).getD [] = _
  rw [Grammar.Paradigm.count_forms ((Nominal.parse_iff ..).mpr h)]
  simp [Grammar.Paradigm.forms,k]

def member (a : Mention) (s : String) : Retention.Member :=
  ⟨a.id,a.stem,a.sense,(a.cas,.du),s⟩

def compareForms (x : Input) (s t : String) :=
  Retention.single ⟨x.intent,member x.first s,member x.second t,[],[member x.first s]⟩

theorem compare_iff (x : Input) (s t : String) :
    compareForms x s t = true ↔ common x ∧ s = t := by
  rw [compareForms,Retention.exactSurvivor.iff_spec]
  simp [Retention.survivorSpec,Retention.Retain.members,member,common,
    eq_comm (a := t) (b := s),eq_comm (a := x.second.cas) (b := x.first.cas),
    and_assoc,and_left_comm,and_comm]

def ordinary (x : Input) :=
  ((Nominal.grammar false).outputs (request x x.first)).any fun s =>
    ((Nominal.grammar false).outputs (request x x.second)).any fun t =>
      compareForms x s t

-- connects: Panini.Certified.Retention | Panini.Whole.Nominal | likeness_iff | Independent dual derivations provide both prospective forms before single retention. Cancellation in a common case recovers the lexical comparison.
theorem likeness_iff (x : Input) (a : grammatical x.first) (b : grammatical x.second) :
    ordinary x = true ↔ common x ∧ x.first.stem = x.second.stem := by
  obtain ⟨p,hp⟩ := a
  obtain ⟨q,hq⟩ := b
  rw [ordinary,projections x _ hp,projections x _ hq]
  simp only [List.any_cons,List.any_nil,Bool.or_false,compare_iff]
  apply and_congr_right
  intro h
  rw [h.2]
  constructor
  · intro e
    have k := congrArg String.data e
    simp only [String.data_append,List.append_cancel_right_eq] at k
    exact String.ext (hp.1.trans (by rw [k,hq.1]))
  · intro e
    have k := (Nominal.parse_iff ..).mpr hp
    rw [e,(Nominal.parse_iff ..).mpr hq] at k
    rw [Option.some.inj k]

/-! The roster determines which of the two citations is available.
Only the classification part of HonorClan needs to run. -/

def inquiry (l : Line) : HonorClan.Request :=
  {frame := l.source, kin := l.kin, cite := fun _ => l.gotra}

def rank (old : Bool) : FamilyNames.Grade := if old then .gotra else .young
def citation (l : Line) (old : Bool) := if old then l.gotra else l.yuvan

def readings (a : Mention) (l : Line) :=
  [false,true].filter fun old =>
    l.kin.male && FamilyNames.related l.source &&
      (HonorClan.grades (inquiry l)).contains (rank old) &&
      a.stem == citation l old

def Described (a : Mention) (l : Line) (old : Bool) :=
  l.kin.male = true ∧ FamilyNames.Descent l.source ∧
    HonorClan.Rank (inquiry l) (rank old) ∧ a.stem = citation l old

theorem readings_iff (a : Mention) (l : Line) (old : Bool) :
    old ∈ readings a l ↔ Described a l old := by
  have h : old ∈ [false,true] := by cases old <;> decide
  simp only [readings,List.mem_filter,h,true_and,Bool.and_eq_true,FamilyNames.related_iff,
    List.contains_iff,HonorClan.grade_iff,beq_iff_eq,Described,and_assoc]

def item (a : Mention) (l : Line) (old : Bool) : WordIdentity.Item :=
  {index := a.id,stem := a.stem,slot := (a.cas,.du),gender := some .masc,
   basis := l.source.stem,trace := [.sense l.extra,.lineage old]}

def propose (x : Input) (u v : Line) (p q : Bool) : WordIdentity.Joint :=
  let a := item x.first u p
  ⟨x.intent,a,item x.second v q,[],([a],.du)⟩

def sameLine (u v : Line) := u.source.stem = v.source.stem ∧ u.extra = v.extra

theorem generation_iff (x : Input) (u v : Line) (p q : Bool) :
    WordIdentity.generations (propose x u v p q) = true ↔
      common x ∧ sameLine u v ∧ p = true ∧ q = false := by
  rw [WordIdentity.exactGeneration.iff_spec]
  cases p <;> cases q <;>
    simp [WordIdentity.generationSpec,WordIdentity.Family,WordIdentity.Together,
      WordIdentity.Survives,WordIdentity.Joint.members,WordIdentity.grade,
      WordIdentity.commonMark,propose,item,common,sameLine,
      eq_comm (a := x.second.cas) (b := x.first.cas),
      eq_comm (a := v.source.stem) (b := u.source.stem),
      eq_comm (a := v.extra) (b := u.extra),and_assoc,and_left_comm,and_comm]

def patronymic (x : Input) (u v : Line) :=
  (readings x.first u).any fun p =>
    (readings x.second v).any fun q => WordIdentity.generations (propose x u v p q)

def Generations (x : Input) (u v : Line) :=
  sameLine u v ∧ Described x.first u true ∧ Described x.second v false

-- connects: Panini.Whole.HonorClan | Panini.Certified.WordIdentity | ranks_iff | Resolve the two pedigree readings and retain precisely a gotra with a yuvan when no extra distinction intervenes.
theorem ranks_iff (x : Input) (u v : Line) :
    patronymic x u v = true ↔ common x ∧ Generations x u v := by
  simp only [patronymic,List.any_eq_true,readings_iff,generation_iff,Generations]
  constructor
  · rintro ⟨_,a,_,b,c,k,rfl,rfl⟩
    exact ⟨c,k,a,b⟩
  · rintro ⟨c,k,a,b⟩
    exact ⟨true,a,false,b,c,k,rfl,rfl⟩

def condition (x : Input) : Prop :=
  match x.first.line,x.second.line with
  | none,none => x.first.stem = x.second.stem
  | some u,some v => u.gotra ≠ u.yuvan ∧ u.gotra = v.gotra ∧
      u.yuvan = v.yuvan ∧ Generations x u v
  | _,_ => False

def test (x : Input) : Bool :=
  match x.first.line,x.second.line with
  | none,none => ordinary x
  | some u,some v => u.gotra != u.yuvan && u.gotra == v.gotra &&
      u.yuvan == v.yuvan && patronymic x u v
  | _,_ => false

def Eligible (x : Input) :=
  x.first.id ≠ x.second.id ∧ grammatical x.first ∧ grammatical x.second ∧
  common x ∧ condition x

def keep (x : Input) :=
  x.first.id != x.second.id && (Retroflex.base? x.first.stem).isSome &&
    (Retroflex.base? x.second.stem).isSome && test x

theorem keep_iff (x : Input) : keep x = true ↔ Eligible x := by
  simp only [keep,Bool.and_eq_true,Option.isSome_iff_exists,bne_iff_ne,
    Nominal.parse_iff,Eligible,grammatical,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro a
  apply and_congr_right
  intro b
  cases h : x.first.line <;> cases k : x.second.line <;>
    simp [test,condition,h,k,likeness_iff x a b,ranks_iff,and_assoc,and_left_comm,and_comm]

def survivor (x : Input) (right : Bool) :=
  let y := orient x right
  request y y.first

def route (x : Input) (right : Bool) :=
  if keep (orient x right) then [(right,survivor x right)] else []

theorem route_iff (x : Input) (r d : Bool) (a : Nominal.Request) :
    (d,a) ∈ route x r ↔ Eligible (orient x r) ∧ d = r ∧ a = survivor x r := by
  unfold route
  rw [← keep_iff]
  split <;> simp_all

def pick : Pass Input Bool Nominal.Request where
  accepts x := ∃ d, Eligible (orient x d)
  allows x d r := Eligible (orient x d) ∧ r = survivor x d
  run x := route x false ++ route x true
  checked := by
    intro x d r
    cases d <;> simp [route_iff]
  progress := by
    intro x
    simp

theorem safe : pick.Feeds (Nominal.grammar false) := by
  rintro x d _ ⟨h,rfl⟩
  exact ⟨h.2.1,show 0 < 2 by decide⟩

abbrev Trace := Bool × Nominal.Request × Nominal.History
def grammar : Pass Input Trace String := pick.chain (Nominal.grammar false) safe

def Derives (x : Input) (t : Trace) (w : String) :=
  Eligible (orient x t.1) ∧ t.2.1 = survivor x t.1 ∧
    Nominal.Licenses t.2.1 t.2.2 w

-- connects: Panini.Certified.WordIdentity | Panini.Whole.Nominal | run_iff | The retained occurrence, including a noninitial senior, dictates the case, technical ending and final spelling throughout the nominal history.
theorem run_iff (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ grammar.run x ↔ Derives x t w := by
  rw [grammar.checked]
  exact and_assoc

theorem progress (x : Input) (d : Bool) :
    Eligible (orient x d) ↔ ∃ h w, ((d,survivor x d,h),w) ∈ grammar.run x := by
  constructor
  · intro a
    exact pick.continues (Nominal.grammar false) safe
      ((pick.checked x d _).mpr ⟨a,rfl⟩)
  · rintro ⟨h,w,m⟩
    exact ((run_iff x _ _).mp m).1

/-- Even when a roster admits two grades, the observed citations
prevent reversing the survivor on the very same pair of patronymics. -/
theorem senior_exclusive (x : Input) {u v : Line}
    (a : x.first.line = some u) (b : x.second.line = some v) :
    ¬ ((∃ h w, ((false,survivor x false,h),w) ∈ grammar.run x) ∧
       (∃ h w, ((true,survivor x true,h),w) ∈ grammar.run x)) := by
  rw [← progress,← progress]
  rintro ⟨f,r⟩
  have first := f.2.2.2.2
  have second := r.2.2.2.2
  simp only [condition,orient,Bool.false_eq_true,if_false,if_true,a,b] at first second
  obtain ⟨ne,_,_,_,s,_⟩ := first
  obtain ⟨_,_,_,_,_,t⟩ := second
  have hs : x.first.stem = u.gotra := s.2.2.2
  have ht : x.first.stem = u.yuvan := t.2.2.2
  exact ne (hs.symm.trans ht)

theorem surface_iff (x : Input) (d : Bool) (w : String) :
    (∃ h, ((d,survivor x d,h),w) ∈ grammar.run x) ↔
      Eligible (orient x d) ∧ ∃ b, Nominal.BaseOf (orient x d).first.stem b ∧
        w = b ++ dualTail (orient x d).first.cas := by
  simp only [run_iff,Derives,exists_and_left,true_and,← Nominal.words false]
  apply and_congr_right
  intro h
  obtain ⟨b,hb⟩ := h.2.1
  rw [survivor,projections _ _ hb,List.mem_singleton]
  simp only [← Nominal.parse_iff,(Nominal.parse_iff ..).mpr hb,Option.some.injEq]
  simp

/-- A full word still carries the technical suP cell, even for a
syncretic spelling. The affixed stem derives from the chosen occurrence. -/
theorem ending {x : Input} {t : Trace} {w : String} (h : (t,w) ∈ grammar.run x) :
    let a := (orient x t.1).first
    let aff := t.2.2.2.1
    Nominal.BaseOf a.stem aff.base ∧ aff.cas = a.cas ∧ aff.num = .du ∧
      aff.suffix = Batch.B063.sup a.cas .du ∧
      t.2.2.1.val = Certified.Feminines.index a.cas .du := by
  obtain ⟨_,e,l⟩ := (run_iff x t w).mp h
  rw [e] at l
  obtain ⟨b,n,k,g,i,a⟩ := l.1
  have du : n = .du := by
    change Nominal.Numbered 2 n at g
    cases n <;> simp [Nominal.Numbered] at g ⊢
  subst n
  dsimp only
  rw [a]
  exact ⟨k,rfl,rfl,rfl,i⟩

/-- Finite rosters, two ranks per lineage and two orientations.
Each accepted orientation has exactly one continuation because the
only doublet in the nominal pass is singular. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  let finish := fun p : Bool × Nominal.Request =>
    ((Nominal.grammar false).run p.2).map fun u => ((p.1,p.2,u.1),u.2)
  have small (d : Bool) : ((route x d).flatMap finish).length ≤ 1 := by
    unfold route
    split
    · rename_i h
      obtain ⟨b,hb⟩ := ((keep_iff _).mp h).2.1
      have eq := Nominal.multiplicity false (survivor x d) b .du hb rfl
      simp [finish,eq]
    · simp
  change (((route x false ++ route x true).flatMap finish).length ≤ 2)
  rw [List.flatMap_append,List.length_append]
  exact Nat.add_le_add (small false) (small true)

private def axle : Mention := {id := 1,stem := "akṣa",sense := 3}
private def die : Mention := {id := 2,stem := "akṣa",sense := 7}
private def homonyms : Input := ⟨axle,die,.joint⟩
private def older : Line :=
  {source := {stem := "garga"},kin := ⟨some 2,true,true,45,3,[]⟩,
   gotra := "gārgya",yuvan := "gārgyāyaṇa"}
private def younger : Line :=
  {older with kin := ⟨some 3,true,true,20,2,[⟨.forebear,true,true,45,3,true⟩]⟩}
private def son : Mention := {id := 3,stem := "gārgyāyaṇa",sense := 8,line := some younger}
private def elder : Mention := {id := 4,stem := "gārgya",sense := 9,line := some older}
private def names : Input := ⟨son,elder,.joint⟩
private def other : Line :=
  {younger with source.stem := "vatsa",gotra := "vātsya",yuvan := "vātsyāyana"}

def report (x : Input) :=
  (grammar.run x).map fun z =>
    ((orient x z.1.1).first.id,z.1.2.2.2.1.suffix,z.2)

theorem witnesses :
    report homonyms = [(1,"au","akṣau"),(2,"au","akṣau")] ∧
    report names = [(4,"au","gārgyau")] ∧
    report (orient names true) = [(4,"au","gārgyau")] ∧
    report {names with first.cas := .gen,second.cas := .gen} =
      [(4,"os","gārgyayoḥ")] := by decide +kernel

theorem syncretism :
    let n := {homonyms with first.cas := .instr,second.cas := .dat}
    (Nominal.grammar false).outputs (request n n.first) = ["akṣābhyām"] ∧
    (Nominal.grammar false).outputs (request n n.second) = ["akṣābhyām"] ∧
    report n = [] ∧
    report {n with second.cas := .instr} =
      [(1,"bhyām","akṣābhyām"),(2,"bhyām","akṣābhyām")] := by decide +kernel

theorem controls :
    report {homonyms with intent := .separate} = [] ∧
    report {homonyms with second.id := 1} = [] ∧
    report {homonyms with second.stem := "vṛkṣa"} = [] ∧
    report {names with first.line := some {younger with kin.roster := []}} = [] ∧
    report {names with first.line := some {younger with extra := 1}} = [] ∧
    report {names with first.line := some other,first.stem := "vātsyāyana"} = [] := by
  decide +kernel

theorem witness :
    Eligible (orient names true) ∧
    ∃ h, ((true,survivor names true,h),"gārgyau") ∈ grammar.run names := by
  have k : Eligible (orient names true) := (keep_iff _).mp (by decide)
  exact ⟨k,(surface_iff ..).mpr ⟨k,"gārgy",(Nominal.parse_iff ..).mp (by decide),rfl⟩⟩

end Panini.Whole.PairSurvivor
