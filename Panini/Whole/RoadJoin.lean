import Panini.Certified.Coordination
import Panini.Certified.FirstMembers
import Panini.Certified.NominalBases
import Panini.Certified.Bases
import Panini.Certified.StemEndings
import Panini.Whole.EndingOverlap

/-!
# The two edges of a ku tatpuruṣa

2.2.18 licenses the ordered pair before any suP. The indeclinability,
semantic dependency and absence of tiṅ belong to the actual occurrences.
We consider only the ku route. A formed node exposes a lexical head to
6.3.101–108 even when 5.4.74 gives it an internal suffix. On pathin we
pass this a to 1.4.18 and the resulting bha to 6.4.144. Output strings
are SLP1 **separate members**, after this loss but before independent
coalescence, stop voicing, inflection, gender determination or accent.

The closed vocabulary below distinguishes the ordinary, non-īṣad
reading from two slight-degree examples, and a grass species from
disparagement of grass. No inference of meaning or register from spelling.
We omit the tri supplement, other vowel-initial heads, the īṣad/uṣṇa
intersection, bahuvrīhi and the rest of the pāda after 108.

Kāśikā on the particle and the examples at 101–108, including the
three Vedic path variants and obligatory kā for īṣat-puruṣa
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
Nyāsa on kāpatha cites 5.4.74 and distinguishes the two akṣa analyses.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.104.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.144.htm
-/

namespace Panini.Whole.RoadJoin

open Certified
open Coordination (Plan)
open FirstMembers

inductive Head where
  | pathin | purusa | aksa | usna | ustra | amla | trna | ratha | vada
  deriving DecidableEq, Repr

def Head.key : Head → String
  | .pathin => "pathin" | .purusa => "puruṣa" | .aksa => "akṣa"
  | .usna => "uṣṇa" | .ustra => "uṣṭra" | .amla => "amla"
  | .trna => "tṛṇa" | .ratha => "ratha" | .vada => "vada"

def Head.slp : Head → String
  | .pathin => "paTin" | .purusa => "puruza" | .aksa => "akza"
  | .usna => "uzRa" | .ustra => "uzwra" | .amla => "amla"
  | .trna => "tfRa" | .ratha => "raTa" | .vada => "vada"

def Head.sounds : Head → List Sound
  | .pathin => [.p,.a,.th,.i,.n] | .purusa => [.p,.u,.r,.u,.«ṣ»,.a]
  | .aksa => [.a,.k,.«ṣ»,.a] | .usna => [.u,.«ṣ»,.«ṇ»,.a]
  | .ustra => [.u,.«ṣ»,.«ṭ»,.r,.a] | .amla => [.a,.m,.l,.a]
  | .trna => [.t,.«ṛ»,.«ṇ»,.a] | .ratha => [.r,.a,.th,.a] | .vada => [.v,.a,.d,.a]

inductive Reading where
  | plain (head : Head)
  | slightPerson | slightSour | species
  deriving DecidableEq, Repr

def Reading.base : Reading → Head
  | .plain h => h
  | .slightPerson => .purusa
  | .slightSour => .amla
  | .species => .trna

structure Setting where
  reading : Reading
  vedic : Bool := false
  deriving DecidableEq, Repr

structure Input where
  first : Coordination.Word
  secondId : Nat
  links : List (Nat × Nat)
  finite : List Nat
  indeclinables : List Nat
  use : Setting

def particle (i : Input) : Coordination.Particle :=
  ⟨⟨⟨i.first,⟨i.secondId,i.use.reading.base.key,none⟩,i.links⟩,i.finite⟩,
    i.indeclinables,[],[],[]⟩

def plan (i : Input) : Plan := .join .tatpurusa [i.first.id,i.secondId]

def Domain (i : Input) : Prop :=
  i.first.id ≠ i.secondId ∧
  ((i.first.id,i.secondId) ∈ i.links ∨ (i.secondId,i.first.id) ∈ i.links) ∧
  i.first.id ∉ i.finite ∧ i.secondId ∉ i.finite ∧
  i.first.key = "ku" ∧ i.first.id ∈ i.indeclinables

def formPair (i : Input) : List (Plan × Setting) :=
  if Coordination.particleRun ⟨particle i,plan i⟩ then [(plan i,i.use)] else []

theorem pair_iff (i : Input) (p : Plan) (s : Setting) :
    (p,s) ∈ formPair i ↔ Domain i ∧ p = plan i ∧ s = i.use := by
  have test : Coordination.particleRun ⟨particle i,plan i⟩ = true ↔ Domain i := by
    rw [Coordination.exactParticles.iff_spec]
    simp [Coordination.particleSpec,Coordination.Compatible,Coordination.Pair.ids,
      particle,Domain,plan,and_assoc]
  by_cases h : Domain i <;> simp [formPair,test,h]

def formation : Pass Input Plan Setting where
  accepts := Domain
  allows i p s := Domain i ∧ p = plan i ∧ s = i.use
  run := formPair
  checked := pair_iff
  progress i := by simp

/-! ## The compound ending

Check the ordinary five-member class and its vetoes. For a road,
the choice agrees with the full ending pass under every ranking. -/

def source (h : Head) (v : Bool) : Samasanta.Input :=
  { f := { kind := .tat, left := "ku", right := h.slp, indeclinable := true, vedic := v } }

def takesA (h : Head) (v : Bool) :=
  Samasanta.active (source h v) .five && !Samasanta.stopped (source h v) .five

private theorem unblocked (h : Head) (v : Bool) :
    ¬ Samasanta.Blocked (source h v) := by
  simp [Samasanta.Blocked,Samasanta.PraiseBlock,Samasanta.KimBlock,
    CompoundSuffixes.NegativeTat,source]

theorem takesA_iff (h : Head) (v : Bool) : takesA h v = true ↔ h = .pathin := by
  have ok : Samasanta.stopped (source h v) .five = false :=
    Bool.eq_false_iff.mpr (mt (Samasanta.blocked ..).mp (unblocked _ _))
  rw [takesA,ok,Bool.not_false,Bool.and_true]
  let f := (source h v).f
  change CompoundSuffixes.five ⟨f,CompoundsFinal.attach f .a,.other⟩ = true ↔ _
  rw [CompoundSuffixes.exactFive.iff_spec,CompoundSuffixes.fiveSpec,
    and_iff_left ((CompoundSuffixes.extension_iff f .a _).mp rfl)]
  cases h <;> simp [f,source,Head.slp]

theorem road_ending (v : Bool) (π : Samasanta.Ranking) (r : CompoundsFinal.Result) :
    r ∈ (Samasanta.endings π).outputs (source .pathin v) ↔
      r = CompoundsFinal.attach (source .pathin v).f .a := by
  let i := source .pathin v
  have a : Samasanta.Applicable i .five :=
    (Samasanta.exists_iff ..).mp (Bool.and_eq_true_iff.mp ((takesA_iff .pathin v).mpr rfl)).1
  have unique (g : Samasanta.Ground) (e : Samasanta.Applicable i g) : g = .five :=
    (Samasanta.form i g e).1 rfl
  rw [Samasanta.observable]
  constructor
  · rintro ⟨_,g,w,b⟩
    obtain rfl := unique g w.1
    rcases b with ⟨h,_⟩|⟨_,k⟩
    · exact False.elim (h.elim (unblocked _ _) (by decide))
    · exact k
  · intro k
    refine ⟨.inl rfl,.five,⟨a,?_⟩,.inr ⟨.inl (unblocked _ _),k⟩⟩
    intro g e
    rw [unique g e]
    exact Nat.le_refl _

/-! ## Resolve first-member substitutions

The lexical entry, including the onset, precedes the separate edit of
the right member. The same head selects the suffix and the left edit.
For uṣṇa, 107 adds two readings. The kat branch still requires 101.
No spelling is enumerated twice when two prescriptions agree. -/

inductive Edit where
  | kava | long | kat | keep
  deriving DecidableEq, Repr

def Edit.key : Edit → String
  | .kava => "kava" | .long => "kā" | .kat => "kat" | .keep => "ku"

def Edit.slp : Edit → String
  | .kava => "kava" | .long => "kA" | .kat => "kat" | .keep => "ku"

def frame (s : Setting) : Frame :=
  { left := "ku", right := s.reading.base.key
    onset := s.reading.base.sounds.head?.map Batch.B126.Phone.p
    outer := if takesA s.reading.base s.vedic then "a" else ""
    slight := s.reading == .slightPerson || s.reading == .slightSour
    species := s.reading == .species, vedic := s.vedic }

def offer (s : Setting) (e : Edit) : Bool :=
  let f := frame s
  let q : Query := ⟨f,e.key⟩
  if form "ku" slight "kā" false ⟨f,"kā"⟩ then form "ku" slight "kā" false q
  else if road ⟨f,"kava"⟩ then road q
  else if form "ku" twoHeads "kā" false ⟨f,"kā"⟩ then form "ku" twoHeads "kā" false q
  else
    form "ku" ordinaryKat "kat" false q || form "ku" ride "kat" false q ||
    form "ku" grass "kat" false q || form "ku" man "kā" true q ||
    (e != .kat && NominalBases.warm
      ⟨f.site == .member .tatpurusa,f.left.toList,s.reading.base.slp.toList,e.slp.toList⟩) ||
    (f.right == "tṛṇa" && !f.species && e == .keep)

/-- Independent inventory by interpretation, without firing order. -/
def Admits (s : Setting) (e : Edit) : Prop :=
  match s.reading with
  | .plain .pathin => e = .long ∨ (s.vedic = true ∧ (e = .kava ∨ e = .keep))
  | .plain .purusa => e = .long ∨ e = .keep
  | .plain .usna => e = .kava ∨ e = .long ∨ e = .kat
  | .plain .aksa | .slightPerson | .slightSour => e = .long
  | .plain .trna => e = .keep
  | .plain .amla | .plain .ustra | .plain .ratha | .plain .vada | .species => e = .kat

private theorem vowel_test (h : Head) :
    (∃ v, h.sounds.head?.map Batch.B126.Phone.p = some v ∧ Vowel v) ↔
      h = .aksa ∨ h = .usna ∨ h = .ustra ∨ h = .amla := by
  cases h <;> simp [Head.sounds,Vowel,Batch.B126.Phone.radical]

private theorem branch (c : Prop) [Decidable c] (a b : Bool) :
    (if c then a else b) = true ↔ (c ∧ a = true) ∨ (¬ c ∧ b = true) := by
  by_cases k : c <;> simp [k]

-- connects: Panini.Certified.FirstMembers | Panini.Certified.NominalBases | offer_iff | Resolve vowel-initial kat against the specialized heads and meanings while retaining it as the third uṣṇa reading.
theorem offer_iff (s : Setting) (e : Edit) : offer s e = true ↔ Admits s e := by
  have ins : Inside (.member .tatpurusa) := ⟨_,rfl⟩
  simp only [offer,branch,exactSlight.iff_spec,exactRoad.iff_spec,exactTwoHeads.iff_spec,
    Bool.or_eq_true,Bool.and_eq_true,exactOrdinaryKat.iff_spec,exactRide.iff_spec,
    exactGrass.iff_spec,exactMan.iff_spec,NominalBases.exactWarm.iff_spec,
    Slight,Road,TwoHeads,OrdinaryKat,Ride,Grass,Man,Takes,Allows,frame,ins,vowel_test,
    and_true,true_and,beq_iff_eq,bne_iff_ne]
  rcases s with ⟨r,v⟩
  cases r with
  | plain h => cases h <;> cases v <;> cases e <;> simp only [Admits] <;> decide
  | _ => cases v <;> cases e <;> simp only [Admits] <;> decide

/-! ## The actual a junction -/

def edge (h : Head) (a : Bool) : Bases.Edge :=
  ⟨[.k,.u] ++ h.sounds,
    if a then some { family := .afterSupThroughKap "a", onset := .a } else none, .bha⟩

def cut (h : Head) (a : Bool) (out : List Char) : StemEndings.Junction :=
  let xs := h.slp.toList
  ⟨Bases.classify Bases.bha (edge h a),xs.dropLast,xs.getLast?.getD ' ',
    {taddhita := a,exposed := if a then ['a'] else []},out⟩

def realize (h : Head) (a : Bool) : String :=
  let x := cut h a h.slp.toList.dropLast.dropLast
  let live := if StemEndings.nasalCut x then x.out else h.slp.toList
  String.mk (live ++ x.following.exposed)

def Tail (h : Head) (r : String) :=
  (h = .pathin ∧ ∃ p, StemEndings.RemovedTi h.slp.toList p ∧ r = String.mk (p ++ ['a'])) ∨
  (h ≠ .pathin ∧ r = h.slp)

theorem bha_iff (h : Head) (a : Bool) :
    Bases.classify Bases.bha (edge h a) = true ↔ a = true := by
  rw [Bases.exactBha.iff_spec]
  have vowel : Sound.a ∉ decode .h 14 := by decide
  cases a <;> simp [Bases.bhaSpec,Bases.normal,edge,vowel]

-- connects: Panini.Certified.Bases | Panini.Certified.StemEndings | path_cut | Only the selected vowel-initial compound ending feeds bha and licenses loss of the final in of pathin.
theorem path_cut (a : Bool) (p : List Char) :
    StemEndings.nasalCut (cut .pathin a p) = true ↔
      a = true ∧ StemEndings.RemovedTi "paTin".toList p := by
  rw [StemEndings.exactNasalCut.iff_spec]
  simp only [cut,bha_iff]
  change (a = true ∧ a = true ∧ ('n' : Char) = 'n' ∧
    StemEndings.RemovedTi "paTin".toList p) ↔ _
  simp

private theorem unique_cut (p : List Char) :
    StemEndings.RemovedTi "paTin".toList p ↔ p = "paT".toList := by
  have h := path_cut true p
  rw [and_iff_right (show true = true from rfl)] at h
  rw [← h]
  change (some "paT".toList.reverse == some p.reverse) = true ↔ _
  rw [beq_iff_eq,Option.some.injEq,List.reverse_inj,eq_comm]

theorem realize_iff (h : Head) (v : Bool) (r : String) :
    r = realize h (takesA h v) ↔ Tail h r := by
  by_cases k : h = .pathin
  · subst h
    have e := (takesA_iff .pathin v).mpr rfl
    have n := (path_cut true "paT".toList).mpr ⟨rfl,(unique_cut _).mpr rfl⟩
    rw [e]
    change (r = String.mk ((if StemEndings.nasalCut (cut .pathin true "paT".toList)
      then "paT".toList else "paTin".toList) ++ ['a'])) ↔ _
    rw [if_pos n]
    simp only [Tail,Head.slp,unique_cut]
    simp
  · have e : takesA h v = false := Bool.eq_false_iff.mpr (mt (takesA_iff h v).mp k)
    have no (p : List Char) : ¬ StemEndings.nasalCut (cut h false p) = true := by
      rw [StemEndings.exactNasalCut.iff_spec]
      simp [cut]
    simp only [e,realize,if_neg (no _)]
    simp [Tail,k,cut]

/-! ## All branches of the composed pass -/

abbrev Form := String × String
abbrev Trace := Edit × Bool

def edits : List Edit := [.kava,.long,.kat,.keep]

def spell (s : Setting) : List (Trace × Form) :=
  let a := takesA s.reading.base s.vedic
  (edits.filter (offer s)).map fun e => ((e,a),e.slp,realize s.reading.base a)

def Analysis (s : Setting) (t : Trace) (z : Form) :=
  Admits s t.1 ∧ (t.2 = true ↔ s.reading.base = .pathin) ∧
    z.1 = t.1.slp ∧ Tail s.reading.base z.2

theorem spell_iff (s : Setting) (t : Trace) (z : Form) :
    (t,z) ∈ spell s ↔ Analysis s t z := by
  obtain ⟨e,a⟩ := t
  obtain ⟨l,r⟩ := z
  have all (d : Edit) : d ∈ edits := by cases d <;> decide
  have eq : (a = true ↔ s.reading.base = .pathin) ↔ a = takesA s.reading.base s.vedic := by
    rw [← takesA_iff _ s.vedic]
    exact Bool.eq_iff_iff.symm
  simp only [spell,List.mem_map,List.mem_filter,all,true_and,offer_iff,Prod.mk.injEq,
    Analysis,eq,← realize_iff _ s.vedic]
  constructor
  · rintro ⟨_,h,⟨rfl,rfl⟩,rfl,rfl⟩
    exact ⟨h,rfl,rfl,rfl⟩
  · rintro ⟨h,rfl,rfl,rfl⟩
    exact ⟨e,h,⟨rfl,rfl⟩,rfl,rfl⟩

def witness (s : Setting) : Edit :=
  match s.reading with
  | .plain .trna => .keep
  | .plain .ustra | .plain .amla | .plain .ratha | .plain .vada | .species => .kat
  | _ => .long

theorem works (s : Setting) : Admits s (witness s) := by
  rcases s with ⟨r,v⟩
  cases r with
  | plain h => cases h <;> simp [Admits,witness]
  | _ => simp [Admits,witness]

def spelling : Pass Setting Trace Form where
  accepts _ := True
  allows := Analysis
  run := spell
  checked := spell_iff
  progress s :=
    iff_of_true trivial ⟨(witness s,takesA s.reading.base s.vedic),
      ((witness s).slp,realize s.reading.base (takesA s.reading.base s.vedic)),
      works s,takesA_iff ..,rfl,(realize_iff ..).mp rfl⟩

def grammar := formation.chain spelling (by intro _ _ _ _; exact True.intro)

-- connects: Panini.Certified.Coordination | Panini.Certified.FirstMembers | derivation_iff | The same linked nonfinite ku pair determines membership, the interpretation, and the effective first member at the joined site.
-- connects: Panini.Certified.CompoundSuffixes | Panini.Certified.StemEndings | derivation_iff | The internal a granted to pathin survives the vetoes and determines the edited right edge on every retained left branch.
theorem derivation_iff (i : Input) (p : Plan) (s : Setting) (t : Trace) (z : Form) :
    ((p,s,t),z) ∈ grammar.run i ↔
      Domain i ∧ p = plan i ∧ s = i.use ∧ Analysis s t z := by
  rw [grammar.checked]
  change ((Domain i ∧ p = plan i ∧ s = i.use) ∧ Analysis s t z) ↔ _
  simp [and_assoc]

theorem progress (i : Input) : Domain i ↔ grammar.run i ≠ [] := grammar.productive i

/-- One check of the pair, four first-member trials and at most one
suffix edit per surviving trial. All evidence scans recurse on lists. -/
theorem bounded (i : Input) : (grammar.run i).length ≤ 4 := by
  have limit (s : Setting) : (spell s).length ≤ 4 := by
    simp only [spell,List.length_map]
    exact List.length_filter_le ..
  change ((formPair i).flatMap fun x => (spell x.2).map
    fun y => ((x.1,x.2,y.1),y.2)).length ≤ 4
  unfold formPair
  split <;> simp [limit]

private def sample (r : Reading) (vedic := false) : Input :=
  ⟨⟨5,"ku",none⟩,8,[(8,5)],[],[5],⟨r,vedic⟩⟩

example : grammar.outputs (sample (.plain .pathin)) = [("kA","paTa")] := by decide
example : grammar.outputs (sample (.plain .pathin) true) =
    [("kava","paTa"),("kA","paTa"),("ku","paTa")] := by decide
example : grammar.outputs (sample (.plain .purusa)) =
    [("kA","puruza"),("ku","puruza")] := by decide
example : grammar.outputs (sample .slightPerson) = [("kA","puruza")] := by decide
example : grammar.outputs (sample (.plain .usna)) =
    [("kava","uzRa"),("kA","uzRa"),("kat","uzRa")] := by decide
example : grammar.outputs (sample (.plain .aksa)) = [("kA","akza")] := by decide
example : grammar.outputs (sample (.plain .ustra)) = [("kat","uzwra")] := by decide
example : grammar.outputs (sample (.plain .amla)) = [("kat","amla")] := by decide
example : grammar.outputs (sample .slightSour) = [("kA","amla")] := by decide
example : grammar.outputs (sample (.plain .trna)) = [("ku","tfRa")] := by decide
example : grammar.outputs (sample .species) = [("kat","tfRa")] := by decide
example : grammar.outputs {sample (.plain .pathin) true with indeclinables := [8]} = [] := by decide
example : grammar.outputs {sample (.plain .purusa) with links := [(5,7)]} = [] := by decide
example : grammar.outputs {sample (.plain .ratha) with finite := [8]} = [] := by decide
example : grammar.outputs {sample (.plain .vada) with first := ⟨5,"su",none⟩} = [] := by decide

end Panini.Whole.RoadJoin
