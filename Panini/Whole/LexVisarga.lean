import Panini.Whole.Prakrtya
import Panini.Whole.KharPlace

/-!
# The gati decision controls both sides of the kṛ junction

One immediately preceding occurrence of puras, tiras or namas and an
earlier, noniterated kṛñ action of the same agent. Ordinary register,
no cvi suffix, other upapadas, independent compound analysis or competing
suffix source. As in GatiLyap the caller identifies tokens, semantic links,
actors and times. The homonym of puras, concealment for tiras and a
change of state for namas are input analyses. No gati flag, compound,
suffix choice or contact result is supplied by the caller.

Carry each admissible designation separately. In the gati branch the
compound built by GatiLyap feeds Lyap. Otherwise the same temporal
test feeds a simple gerund site. Both onsets must actually be kṛ.
At this grammatical pada edge the left s goes through ru and visarga.
The ordinary branch offers ḥ and ẖ. With gati, 8.3.40 prescribes s
for namas or puras, while 8.3.42 offers s and retained ḥ for tiras.
Stop at those local alternatives, without re-expanding retained ḥ
into other recitation variants. Follow the reading retaining gati
in 42. No extension to the rival interpretation in the discussion of
tiraskāra, to other k/kh/p/ph contexts or to other lexical exceptions.
Output is continuous unaccented IAST without word separators.

Kāśikā and Nyāsa on puras, its declined homonym and the ordinary
jihvāmūlīya option, then namas and the restriction to gati
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.73.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.40.htm

Bālamanoramā on the two independent choices behind tiraskṛtya,
tiraḥ kṛtya and tiraḥ kṛtvā, and Kāśikā on the optional s.
The chapter 1 pages use numbers one below the project's Kāśikā text.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.42.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.37.htm
-/

namespace Panini.Whole.LexVisarga
open Batch Certified

inductive Lex where
  | puras (morph : B016.Morph)
  | tiras (concealment : Bool)
  | namas (initial finalState : Bool)
  deriving DecidableEq

def Lex.body : Lex → String
  | .puras _ => "pura"
  | .tiras _ => "tira"
  | .namas _ _ => "nama"

def Lex.key (l : Lex) := l.body ++ "s"

structure Input where
  lex : Lex
  first : Nat
  head : Nat
  related : List Nat
  finite : List Nat := []
  agent : Nat
  mainAgent : Nat
  phase : Nat
  mainPhase : Nat

def word (x : Input) : Gati.Word :=
  let base : Gati.Word := {item := .lexeme x.lex.key, related := x.related}
  match x.lex with
  | .puras m => {base with morph := m}
  | .tiras b => {base with meaning := if b then .concealment else .other}
  | .namas i f => {base with initial := i, finalState := f}

def pair (x : Input) : GatiLyap.Input :=
  {word := word x, root := .doKrn, first := x.first, head := x.head,
   finite := x.finite, agent := x.agent, mainAgent := x.mainAgent,
   phase := x.phase, mainPhase := x.mainPhase}

def Domain (x : Input) :=
  x.first ≠ x.head ∧ x.first ∉ x.finite ∧ x.head ∉ x.finite ∧
  x.agent = x.mainAgent ∧ x.phase < x.mainPhase

/-- Witnessed by a full legal set of names for this occurrence. -/
def Reading (x : Input) (g : Bool) :=
  ∃ r, Gati.Legal (GatiLyap.site (pair x)) r ∧ r.verbal = g

theorem reading_iff (x : Input) (g : Bool) :
    Reading x g ↔ Gati.Eligible (GatiLyap.site (pair x)) g := by
  constructor
  · rintro ⟨r,h,rfl⟩
    exact (Gati.recovers _ _ h).1
  · intro h
    exact ⟨_,Gati.resolves _ _ h⟩

theorem ordinary (x : Input) : GatiLyap.Ordinary (pair x) := by
  have eq : GatiLyap.name (pair x) = x.lex.key := by
    cases h : x.lex <;> simp [GatiLyap.name,pair,word,h,Gati.spelling]
  rw [GatiLyap.Ordinary,eq]
  cases x.lex <;> simp only [Lex.key,Lex.body] <;> decide

def simple : NasalPositions.Compound := ⟨.none,false,"ktvā"⟩

def separate (x : Input) :=
  let p := pair x
  decide (x.first ≠ x.head ∧ x.first ∉ x.finite ∧ x.head ∉ x.finite) &&
    Gati.checked (GatiLyap.site p) x.first false &&
    Nonfinite.earlier (GatiLyap.formation p (Gati.decode (GatiLyap.site p) false))

def sites (x : Input) : Bool → List NasalPositions.Compound
  | true => GatiLyap.build.outputs (pair x)
  | false => if separate x then [simple] else []

def context (x : Input) (g : Bool) := if g then GatiLyap.endpoint (pair x) else simple

theorem sites_iff (x : Input) (g : Bool) (c : NasalPositions.Compound) :
    c ∈ sites x g ↔ Domain x ∧ Reading x g ∧ c = context x g := by
  rw [reading_iff]
  cases g
  · simp only [sites,List.mem_ite_nil_right,List.mem_singleton,separate,
      Bool.and_eq_true,decide_eq_true_eq,Gati.checked_iff,GatiLyap.earlier_iff,
      context,Bool.false_eq_true,if_false]
    simp only [GatiLyap.Earlier,pair,Domain,and_assoc,and_left_comm,and_comm]
  · simp only [sites,GatiLyap.contexts,GatiLyap.domain_iff,ordinary,true_and]
    simp only [context,if_true,GatiLyap.PairOK,GatiLyap.Earlier,pair,Domain,and_assoc]

def suffix (g : Bool) : Lyap.Suffix := if g then .lyap else .ktva
def gerund (g : Bool) := if g then "kṛtya" else "kṛtvā"

def members (x : Input) (g : Bool) :=
  (sites x g).flatMap fun c => Lyap.members ⟨c,.make,false⟩

theorem spoken (x : Input) (g : Bool) (s : Lyap.Suffix) (w : String) :
    (s,w) ∈ members x g ↔
      Domain x ∧ Reading x g ∧ s = suffix g ∧ w = gerund g := by
  simp only [members,List.mem_flatMap,sites_iff,Lyap.member_iff,
    and_assoc,exists_and_left,exists_eq_left]
  cases g <;> cases s <;>
    simp [Lyap.Member,Lyap.Permitted,Lyap.End,Lyap.boundary,Lyap.Shape,Lyap.stem,
      context,GatiLyap.endpoint,simple,suffix,gerund]

structure Junction where
  lex : Lex
  gati : Bool
  right : String
  deriving DecidableEq

def prepare (x : Input) :=
  [true,false].flatMap fun g =>
    (members x g).map fun (s,w) => (s,Junction.mk x.lex g w)

def Prepared (x : Input) (s : Lyap.Suffix) (j : Junction) :=
  Domain x ∧ Reading x j.gati ∧ s = suffix j.gati ∧
    j.lex = x.lex ∧ j.right = gerund j.gati

theorem prepared_iff (x : Input) (s : Lyap.Suffix) (j : Junction) :
    (s,j) ∈ prepare x ↔ Prepared x s j := by
  obtain ⟨l,g,w⟩ := j
  rw [prepare,List.mem_flatMap]
  constructor
  · rintro ⟨b,_,m⟩
    obtain ⟨⟨a,y⟩,h,e⟩ := List.mem_map.mp m
    cases e
    obtain ⟨d,k,p,q⟩ := (spoken ..).mp h
    exact ⟨d,k,p,rfl,q⟩
  · rintro ⟨d,k,p,rfl,q⟩
    exact ⟨g,by cases g <;> simp,List.mem_map.mpr ⟨(s,w),(spoken ..).mpr ⟨d,k,p,q⟩,rfl⟩⟩

theorem one_reading (x : Input) : ∃ g, Reading x g := by
  rcases Gati.possible (GatiLyap.site (pair x)) with p|p
  · exact ⟨false,(reading_iff ..).mpr p⟩
  · exact ⟨true,(reading_iff ..).mpr p⟩

def firstPass : Pass Input Lyap.Suffix Junction where
  accepts := Domain
  allows := Prepared
  run := prepare
  checked := prepared_iff
  progress x := by
    constructor
    · intro h
      obtain ⟨g,k⟩ := one_reading x
      exact ⟨suffix g,⟨x.lex,g,gerund g⟩,h,k,rfl,rfl,rfl⟩
    · rintro ⟨_,_,h⟩
      exact h.1

/-! Only the first two sounds of the **generated** member may instantiate
the kṛ window. No separate unverified onset is accepted. -/

def Ready (j : Junction) := j.right.toList.take 2 = ['k','ṛ']

def opens (j : Junction) :=
  let body := j.lex.body.toList
  let mid := (body,B191.Phone.ru)
  j.right.toList.take 2 == ['k','ṛ'] &&
    Pause.ruRun ⟨body,'s',true,mid⟩ &&
    Pause.visargaRun ⟨mid.1,mid.2,.across (.unvoiced .velar false),body ++ ['ḥ']⟩

theorem opens_iff (j : Junction) : opens j = true ↔ Ready j := by
  have k : Pause.Environment (.across (.unvoiced .velar false)) :=
    .inr (.inl ⟨_,rfl,.inl ⟨_,_,rfl⟩⟩)
  simp [opens,Ready,Pause.exactRu.iff_spec,Pause.exactVisarga.iff_spec,
    Pause.Ru,Pause.Visarga,k]

def kr : Khar.Window := ⟨.p .k,some (.p .«ṛ»)⟩

def request (j : Junction) (m : Khar.Mark) : Sibilants.Word :=
  {c := Khar.contact kr m, entry := j.lex.key, following := "kṛ", gati := j.gati}

def offers (j : Junction) (m : Khar.Mark) :=
  if j.gati then Sibilants.asGati (request j m) || Sibilants.across (request j m)
  else Khar.proposes kr m .breath

def Choice (l : Lex) (g : Bool) (m : Khar.Mark) : Prop :=
  if g then m = .dental ∨ (l.key = "tiras" ∧ m = .keep)
  else m = .keep ∨ m = .back

theorem offers_iff (j : Junction) (m : Khar.Mark) :
    offers j m = true ↔ Choice j.lex j.gati m := by
  have d : Sibilants.Output (Khar.contact kr m) (Sibilants.lit .s) ↔
      m = .dental := Khar.edit kr m .dental
  have p : Sibilants.AfterH (Khar.contact kr m) :=
    ⟨Khar.origin _ _,.inl (.inl rfl)⟩
  have b : Khar.proposes kr m .breath = true ↔ m = .keep ∨ m = .back := by
    rw [Khar.agreement]
    simp [Khar.Offered,Khar.Window.cls,Khar.Window.cluster,kr,Khar.group]
  cases g : j.gati
  · simp [offers,Choice,g,b]
  · simp only [offers,g,if_true,Bool.or_eq_true,Sibilants.exactGati.iff_spec,
      Sibilants.exactAcross.iff_spec,Sibilants.GatiSpec,Sibilants.AcrossSpec,
      request,p,true_and,d,Khar.keep,Choice]
    cases j.lex <;> simp [Lex.key,Lex.body]

def candidates (g : Bool) : List Khar.Mark :=
  if g then [.dental,.keep] else [.keep,.back]

def sign : Khar.Mark → Char
  | .dental => 's'
  | .keep => 'ḥ'
  | .back => 'ẖ'
  | .lip => 'ḫ'

theorem at_k (m : Khar.Mark) : Khar.realize kr.right m = sign m := by
  cases m <;> decide

def surface (l : Lex) (m : Khar.Mark) (r : String) :=
  l.body.push (sign m) ++ r

def pronounce (j : Junction) : List (Khar.Mark × String) :=
  if opens j then
    ((candidates j.gati).filter (offers j)).map fun m =>
      (m,j.lex.body.push (Khar.realize kr.right m) ++ j.right)
  else []

def Pronounced (j : Junction) (m : Khar.Mark) (w : String) :=
  Ready j ∧ Choice j.lex j.gati m ∧ w = surface j.lex m j.right

theorem pronounced_iff (j : Junction) (m : Khar.Mark) (w : String) :
    (m,w) ∈ pronounce j ↔ Pronounced j m w := by
  have c : Choice j.lex j.gati m → m ∈ candidates j.gati := by
    cases j.gati
    · simp [Choice,candidates]
    · simp only [Choice,candidates,if_true,List.mem_cons,List.not_mem_nil,or_false]
      exact fun h => h.imp_right And.right
  simp only [pronounce,List.mem_ite_nil_right,opens_iff,List.mem_map,List.mem_filter,
    offers_iff,Prod.mk.injEq,at_k,Pronounced,surface]
  constructor
  · rintro ⟨r,n,⟨_,e⟩,rfl,h⟩
    exact ⟨r,e,h.symm⟩
  · rintro ⟨r,h,rfl⟩
    exact ⟨r,m,⟨c h,h⟩,rfl,rfl⟩

def mainMark (g : Bool) : Khar.Mark := if g then .dental else .keep

theorem main_choice (l : Lex) (g : Bool) : Choice l g (mainMark g) := by
  cases g <;> simp [Choice,mainMark]

def lastPass : Pass Junction Khar.Mark String where
  accepts := Ready
  allows := Pronounced
  run := pronounce
  checked := pronounced_iff
  progress j := by
    constructor
    · intro h
      exact ⟨_,_,h,main_choice j.lex j.gati,rfl⟩
    · rintro ⟨_,_,h⟩
      exact h.1

theorem continues : firstPass.Feeds lastPass := by
  intro x s j h
  change Ready j
  rw [Ready,show j.right = gerund j.gati from h.2.2.2.2]
  cases j.gati <;> rfl

def grammar := firstPass.chain lastPass continues

/-- Independent criterion on the original action, full legal designation
and final text. In particular a single reading witnesses *both* the
contact and the gerund. -/
def Derives (x : Input) (w : String) :=
  Domain x ∧ ∃ g m, Reading x g ∧ Choice x.lex g m ∧
    w = surface x.lex m (gerund g)

-- connects: Panini.Whole.Lyap | Panini.Certified.Sibilants | exact | Realize the selected suffix and test the lexical s alternatives on its kṛ onset under the same designation.
-- connects: Panini.Whole.GatiLyap | Panini.Certified.Pause | exact | Carry each compound or separate reading through final s, tagged ru and visarga before lexical priority.
theorem exact (x : Input) (w : String) : w ∈ grammar.outputs x ↔ Derives x w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨s,j,m⟩,a,b⟩
    change Prepared x s j at a
    change Pronounced j m w at b
    obtain ⟨d,r,_,l,f⟩ := a
    obtain ⟨_,c,h⟩ := b
    rw [l] at c h
    rw [f] at h
    exact ⟨d,j.gati,m,r,c,h⟩
  · rintro ⟨d,g,m,r,c,h⟩
    let j := Junction.mk x.lex g (gerund g)
    have a : Prepared x (suffix g) j := ⟨d,r,rfl,rfl,rfl⟩
    exact ⟨(suffix g,j,m),a,continues _ _ _ a,c,h⟩

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  constructor
  · intro d
    obtain ⟨g,r⟩ := one_reading x
    exact ⟨_,(exact ..).mpr ⟨d,g,_,r,main_choice x.lex g,rfl⟩⟩
  · rintro ⟨w,h⟩
    exact ((exact x w).mp h).1

theorem distinguish (l : Lex) (m : Khar.Mark) (g h : Bool) :
    l.key ++ gerund h = surface l m (gerund g) ↔ g = h ∧ m = .dental := by
  cases l <;> cases m <;> cases g <;> cases h <;>
    simp only [Lex.key,surface,Lex.body,gerund,sign] <;> decide

/-- The visible dental distinguishes the two earlier analyses even
when both are licit for the same occurrence. -/
theorem dental_iff (x : Input) :
    x.lex.key ++ "kṛtya" ∈ grammar.outputs x ↔ Domain x ∧ Reading x true := by
  rw [exact]
  constructor
  · rintro ⟨d,g,m,r,_,h⟩
    have v := ((distinguish x.lex m g true).mp h).1
    exact ⟨d,v ▸ r⟩
  · rintro ⟨d,r⟩
    refine ⟨d,true,.dental,r,main_choice _ true,?_⟩
    cases x.lex <;> rfl

theorem no_mixed_form (x : Input) : x.lex.key ++ "kṛtvā" ∉ grammar.outputs x := by
  intro h
  obtain ⟨_,g,m,_,k,e⟩ := (exact x _).mp h
  obtain ⟨a,b⟩ := (distinguish x.lex m g false).mp e
  simp [Choice,a,b] at k

/-! At most two readings, each yielding at most one gerund, with two
candidate sounds at most. All scans are total over finite lists.
The two acyclic passes have no fuel parameter. -/

theorem member_bound (x : Input) (g : Bool) : (members x g).length ≤ 1 := by
  cases g
  · rw [members,sites]
    split <;> decide
  · rw [members,sites,Prakrtya.upstream]
    split
    · exact Nat.le_refl 1
    · decide

theorem prepared_bound (x : Input) : (prepare x).length ≤ 2 := by
  simp only [prepare,List.flatMap_cons,List.flatMap_nil,List.length_append,
    List.length_map,List.length_nil]
  have := member_bound x true
  have := member_bound x false
  omega

theorem pronounced_bound (j : Junction) : (pronounce j).length ≤ 2 := by
  rw [pronounce]
  split
  · rw [List.length_map]
    apply Nat.le_trans (List.length_filter_le _ _)
    cases j.gati <;> decide
  · decide

theorem bound (x : Input) : (grammar.outputs x).length ≤ 4 := by
  have aux (xs : List Junction) : (xs.flatMap lastPass.outputs).length ≤ xs.length * 2 := by
    induction xs with
    | nil => simp
    | cons j js ih =>
      have t : (lastPass.outputs j).length ≤ 2 := by
        simpa [Pass.outputs,lastPass] using pronounced_bound j
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  rw [grammar,Pass.outputs_chain]
  have k : (firstPass.outputs x).length ≤ 2 := by
    simpa [Pass.outputs,firstPass] using prepared_bound x
  exact Nat.le_trans (aux _) (Nat.mul_le_mul_right 2 k)

def sample (l : Lex) : Input :=
  {lex := l, first := 1, head := 3, related := [2,3,4],
   agent := 6, mainAgent := 6, phase := 4, mainPhase := 5}

theorem puras :
    grammar.outputs (sample (.puras .indeclinable)) = ["puraskṛtya"] ∧
    grammar.outputs (sample (.puras .inflected)) = ["puraḥkṛtvā","puraẖkṛtvā"] := by
  decide +kernel

theorem tiras :
    grammar.outputs (sample (.tiras true)) =
      ["tiraskṛtya","tiraḥkṛtya","tiraḥkṛtvā","tiraẖkṛtvā"] ∧
    grammar.outputs (sample (.tiras false)) = ["tiraḥkṛtvā","tiraẖkṛtvā"] := by
  decide +kernel

theorem namas :
    grammar.outputs (sample (.namas false true)) =
      ["namaskṛtya","namaḥkṛtvā","namaẖkṛtvā"] ∧
    grammar.outputs (sample (.namas true true)) = ["namaḥkṛtvā","namaẖkṛtvā"] := by
  decide +kernel

theorem controls :
    "tiraskṛtvā" ∉ grammar.outputs (sample (.tiras true)) ∧
    "puraḥkṛtya" ∉ grammar.outputs (sample (.puras .indeclinable)) ∧
    grammar.outputs {sample (.puras .indeclinable) with related := [2,4]} =
      ["puraḥkṛtvā","puraẖkṛtvā"] ∧
    grammar.outputs {sample (.tiras true) with phase := 5} = [] ∧
    grammar.outputs {sample (.tiras true) with mainAgent := 7} = [] ∧
    grammar.outputs {sample (.tiras true) with finite := [3]} = [] := by
  decide +kernel

end Panini.Whole.LexVisarga
