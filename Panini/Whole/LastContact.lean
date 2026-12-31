import Panini.Whole.Pass
import Panini.Whole.Visibility
import Panini.Certified.FinalAlternations
import Panini.Certified.Consonants
import Panini.Certified.ConsonantChoice

/-!
# The two dental clusters after ud

Kāśikā on 8.4.61 supplies the lexical restriction. The Bālamanoramā
there discusses ud + sthānam and ud + stambhanam, including the reading
on which the first th is invisible to khari ca. We isolate that reading
in the numbered order. The prefix d faces s at 55, and the loss site
sees the substituted th at 65. The first th can disappear even before
unaspirated t, since the Kāśikā on 65 requires savarṇa and not identity.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.61.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.65.htm

Input is an analysis in contact on the branch with no earlier doubling.
The lexical preverb key survives changes to its last segment. A root key
must agree with the audible sthā- or stambh- skeleton. Sound projects
long ā to a. Material after the skeleton is unrestricted and conserved.
Only the prefix junction is realized. We do not infer lexical identity,
validate suffixes, include the supplementary skand cases, or settle the
different ordering also discussed in the Bālamanoramā. In particular,
the retained readings below are specific to this visibility convention.
-/

namespace Panini.Whole.LastContact

open Certified
open FinalAlternations (Root)

structure Request where
  before : Option String
  joined : Bool
  root : Root
  initial : Sound
  second : Sound
  rest : List Sound

def input (q : Request) := q.initial :: q.second :: q.rest

def Stem (q : Request) :=
  (q.root = .stand ∧ q.second = .th ∧ [Sound.a] <+: q.rest) ∨
  (q.root = .support ∧ q.second = .t ∧ [Sound.a,.m,.bh] <+: q.rest)

def Domain (q : Request) :=
  q.joined = true ∧ q.before = some "ud" ∧ q.initial = .s ∧ Stem q

def stemOK (q : Request) :=
  (q.root == .stand && q.second == .th && [Sound.a].isPrefixOf q.rest) ||
  (q.root == .support && q.second == .t && [Sound.a,.m,.bh].isPrefixOf q.rest)

theorem stem_iff (q : Request) : stemOK q = true ↔ Stem q := by
  simp [stemOK,Stem,List.isPrefixOf_iff_prefix,and_assoc]

def substitute (q : Request) :=
  if q.joined && stemOK q then
    FinalAlternations.afterUd ⟨q.before,q.root,input q,[]⟩
  else none

theorem substitute_iff (q : Request) (ys : List Sound) :
    substitute q = some ys ↔ Domain q ∧ ys = .th :: q.second :: q.rest := by
  unfold substitute
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    obtain ⟨j,s⟩ := h
    have hs := (stem_iff q).mp s
    have r : q.root = .stand ∨ q.root = .support :=
      hs.elim (fun a => .inl a.1) (fun a => .inr a.1)
    rw [← beq_iff_eq]
    change FinalAlternations.udRun ⟨q.before,q.root,input q,ys⟩ = true ↔ _
    rw [FinalAlternations.exactAfterUd.iff_spec]
    simp [FinalAlternations.UdSpec,input,Domain,j,hs,r,and_assoc]
  · rename_i h
    rw [Bool.and_eq_true] at h
    have bad : ¬Domain q := fun d => h ⟨d.1,(stem_iff q).mpr d.2.2.2⟩
    simp [bad]

/-- The three effective addresses use the project's pinned numbering. -/
def producer : ConsonantChoice.PlaceInText := ⟨3975,by decide⟩
def hardener : Visibility.Client := {observer := ⟨3969,by decide⟩}
def reducer : Visibility.Client := {observer := ⟨3979,by decide⟩}

theorem addresses :
    Catalog.atOrdinal producer.val = ⟨8,4,61⟩ ∧
    Catalog.atOrdinal hardener.observer.val = ⟨8,4,55⟩ ∧
    Catalog.atOrdinal reducer.observer.val = ⟨8,4,65⟩ := by decide +kernel

def edit (q : Request) (ys : List Sound) : Visibility.Edit :=
  ⟨producer,input q,ys,[]⟩

-- connects: Panini.Certified.FinalAlternations | Panini.Whole.Visibility | two_views | The actual ud substitution changes the onset for jhar loss but remains hidden from the earlier car operation.
theorem two_views (q : Request) (ys : List Sound) (h : substitute q = some ys) :
    Visibility.read (edit q ys) hardener = (.old,.s :: q.second :: q.rest) ∧
    Visibility.read (edit q ys) reducer = (.new,.th :: q.second :: q.rest) := by
  obtain ⟨d,e⟩ := (substitute_iff q ys).mp h
  have old : Visibility.Hidden (edit q ys) hardener := by
    simp [Visibility.Hidden,edit,producer,hardener,ConsonantChoice.nLopa,
      ConsonantChoice.mu,ConsonantChoice.tripadi]
  have fresh : ¬ Visibility.Hidden (edit q ys) reducer := by
    simp [Visibility.Hidden,edit,producer,reducer,ConsonantChoice.nLopa,
      ConsonantChoice.mu,ConsonantChoice.tripadi]
  rw [Visibility.before _ _ old,Visibility.after _ _ fresh]
  simp [edit,input,d.2.2.1,e]

def prefixEnd (right : List Sound) : Option Sound :=
  (ConsonantChoice.car .d).filter fun z =>
    ConsonantChoice.hardContact {x := .d,right,out := z}

theorem prefix_s (xs : List Sound) : prefixEnd (.s :: xs) = some .t := by
  have c : ConsonantChoice.car .d = some .t :=
    (ConsonantChoice.car_iff ..).mpr (by simp [ConsonantChoice.Car])
  have h : ConsonantChoice.hardContact {x := .d,right := .s :: xs,out := .t} = true := by
    rw [ConsonantChoice.exactHard.iff_spec]
    exact ⟨⟨.s,xs,rfl,by decide⟩,(ConsonantChoice.car_iff ..).mp c⟩
  simp [prefixEnd,c,Option.filter,h]

/-- At the fixed u- junction the first position is the prefix edge.
The next two are read from the changed word, including its actual tail. -/
structure Joint where
  edge : Sound
  center : Sound
  right : Sound
  tail : List Sound
  deriving DecidableEq

def prepare (q : Request) : List (Visibility.Result × Joint) :=
  match substitute q with
  | none => []
  | some ys =>
    let early := Visibility.read (edit q ys) hardener
    let late := Visibility.read (edit q ys) reducer
    match prefixEnd early.2, late.2 with
    | some edge, x :: z :: xs => [(early,⟨edge,x,z,xs⟩)]
    | _, _ => []

def original (q : Request) : Visibility.Result := (.old,.s :: q.second :: q.rest)
def cluster (q : Request) : Joint := ⟨.t,.th,q.second,q.rest⟩

def Formed (q : Request) (v : Visibility.Result) (j : Joint) :=
  Domain q ∧ v = original q ∧ j = cluster q

-- connects: Panini.Certified.ConsonantChoice | Panini.Certified.FinalAlternations | prepared | Devoicing of the preverb and the root's initial substitution contribute different segments to the same three-position window.
theorem prepared (q : Request) (h : Domain q) :
    prepare q = [(original q,cluster q)] := by
  have s := (substitute_iff q _).mpr ⟨h,rfl⟩
  obtain ⟨a,b⟩ := two_views q _ s
  simp only [prepare,s,a,b,prefix_s,original,cluster]

theorem blocked (q : Request) (h : ¬Domain q) : prepare q = [] := by
  have e : substitute q = none := by
    cases s : substitute q with
    | none => rfl
    | some ys => exact (h ((substitute_iff q ys).mp s).1).elim
  simp [prepare,e]

def first : Pass Request Visibility.Result Joint where
  accepts := Domain
  allows := Formed
  run := prepare
  checked q v j := by
    by_cases h : Domain q
    · simp [prepared q h,Formed,h]
    · simp [blocked q h,Formed,h]
  progress q := ⟨fun d => ⟨_,_,d,rfl,rfl⟩,fun ⟨_,_,h⟩ => h.1⟩

inductive Action where
  | keep | lose
  deriving DecidableEq

def window (j : Joint) : Action → List Sound
  | .keep => [j.edge,j.center,j.right]
  | .lose => [j.edge,j.right]

def test (j : Joint) (a : Action) :=
  Consonants.loss Consonants.jharPair ⟨j.edge,j.center,j.right,true,window j a⟩

def Reach (j : Joint) :=
  Consonants.Consonant (some j.edge) ∧ Consonants.JharPair j.center j.right

theorem test_iff (j : Joint) (a : Action) : test j a = true ↔ Reach j := by
  rw [test,Consonants.exactJhar.iff_spec]
  cases a <;> simp [Consonants.LossSpec,Reach,window]

def finish (j : Joint) :=
  ([Action.keep,.lose].filter (test j)).map fun a =>
    (a, Sound.u :: (window j a ++ j.tail))

def Spoken (j : Joint) (a : Action) (w : List Sound) :=
  Reach j ∧ ((a = .keep ∧ w = .u :: j.edge :: j.center :: j.right :: j.tail) ∨
    (a = .lose ∧ w = .u :: j.edge :: j.right :: j.tail))

theorem finish_iff (j : Joint) (a : Action) (w : List Sound) :
    (a,w) ∈ finish j ↔ Spoken j a w := by
  rw [finish,List.mem_map]
  constructor
  · rintro ⟨b,h,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have t := (test_iff ..).mp (List.mem_filter.mp h).2
    cases b
    · exact ⟨t,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨t,.inr ⟨rfl,rfl⟩⟩
  · rintro ⟨h,k⟩
    refine ⟨a,List.mem_filter.mpr ⟨by cases a <;> decide,(test_iff ..).mpr h⟩,?_⟩
    rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

def last : Pass Joint Action (List Sound) where
  accepts := Reach
  allows := Spoken
  run := finish
  checked := finish_iff
  progress _ := ⟨fun d => ⟨.keep,_,d,.inl ⟨rfl,rfl⟩⟩,fun ⟨_,_,h⟩ => h.1⟩

theorem reaches (q : Request) (d : Domain q) : Reach (cluster q) := by
  have dental (x : Sound) (h : x = .th ∨ x = .t) : Consonants.Jhar x .dh := by
    rcases h with rfl | rfl <;> exact .inr (.inr (.inr (.inr (.inl ⟨by decide,rfl⟩))))
  have h : q.second = .th ∨ q.second = .t :=
    d.2.2.2.elim (fun a => .inl a.2.1) (fun a => .inr a.2.1)
  exact ⟨by change Consonants.Consonant (some .t); decide,.dh,dental _ (.inl rfl),dental _ h⟩

theorem feeds : first.Feeds last := by
  intro q v j h
  change Formed q v j at h
  rw [h.2.2]
  exact reaches q h.1

def grammar := first.chain last feeds

abbrev Path := Visibility.Result × Joint × Action

def retained (q : Request) := Sound.u :: .t :: .th :: q.second :: q.rest
def reduced (q : Request) := Sound.u :: .t :: q.second :: q.rest

/-- Independent evidence gives both the precise readback and the
phonological alternatives, without consulting any executable tests. -/
def Licenses (q : Request) (p : Path) (w : List Sound) :=
  Domain q ∧ p.1 = original q ∧ p.2.1 = cluster q ∧
    ((p.2.2 = .keep ∧ w = retained q) ∨ (p.2.2 = .lose ∧ w = reduced q))

-- connects: Panini.Certified.FinalAlternations | Panini.Certified.Consonants | sound_complete | Optional loss applies to the new th in both licensed roots, and the next dental survives with its original aspiration.
theorem sound_complete (q : Request) (p : Path) (w : List Sound) :
    (p,w) ∈ grammar.run q ↔ Licenses q p w := by
  rw [grammar.checked]
  change Formed q p.1 p.2.1 ∧ Spoken p.2.1 p.2.2 w ↔ _
  constructor
  · rintro ⟨⟨d,v,j⟩,s⟩
    rw [j] at s
    exact ⟨d,v,j,s.2⟩
  · rintro ⟨d,v,j,a⟩
    refine ⟨⟨d,v,j⟩,?_⟩
    rw [j]
    exact ⟨reaches q d,a⟩

theorem progress (q : Request) (d : Domain q) :
    ((original q,cluster q,.keep),retained q) ∈ grammar.run q ∧
    ((original q,cluster q,.lose),reduced q) ∈ grammar.run q :=
  ⟨(sound_complete ..).mpr ⟨d,rfl,rfl,.inl ⟨rfl,rfl⟩⟩,
   (sound_complete ..).mpr ⟨d,rfl,rfl,.inr ⟨rfl,rfl⟩⟩⟩

theorem outputs (q : Request) (h : Domain q) :
    grammar.outputs q = [retained q,reduced q] := by
  rw [grammar,Pass.outputs_chain]
  change ((prepare q).map Prod.snd).flatMap last.outputs = _
  have k := (test_iff (cluster q) .keep).mpr (reaches q h)
  have l := (test_iff (cluster q) .lose).mpr (reaches q h)
  simp only [prepared q h,List.map_cons,List.map_nil,List.flatMap_singleton]
  change (finish (cluster q)).map Prod.snd = _
  simp only [finish,List.filter_cons,k,l,if_true]
  rfl

theorem rejected (q : Request) (h : ¬Domain q) : grammar.outputs q = [] := by
  rw [grammar,Pass.outputs_chain]
  change ((prepare q).map Prod.snd).flatMap last.outputs = _
  rw [blocked q h]
  rfl

theorem language (q : Request) (w : List Sound) :
    w ∈ grammar.outputs q ↔ Domain q ∧ (w = retained q ∨ w = reduced q) := by
  by_cases h : Domain q
  · simp [outputs q h,h]
  · simp [rejected q h,h]

/-- The composition is acyclic, with at most one intermediate and a
two-element filter. The only traversals use structural list functions.
No choice re-enters the reduction site. -/
theorem bound (q : Request) :
    (grammar.run q).length ≤ 2 ∧ (grammar.outputs q).Nodup := by
  rw [← List.length_map (f := Prod.snd)]
  change (grammar.outputs q).length ≤ 2 ∧ _
  by_cases h : Domain q
  · rw [outputs q h]
    have ne : retained q ≠ reduced q := by
      intro e
      have hm := congrArg List.length e
      simp [retained,reduced] at hm
    simp [ne]
  · simp [rejected q h]

/-- A position-independent examination from the right recovers the
second root consonant and the entire remaining material in every path. -/
theorem survivor {q : Request} {w : List Sound} (h : w ∈ grammar.outputs q) :
    w.drop (w.length - (q.rest.length + 1)) = q.second :: q.rest := by
  rcases ((language q w).mp h).2 with rfl | rfl
  · have n : (retained q).length - (q.rest.length + 1) = 3 := by
      simp only [retained,List.length_cons]
      omega
    rw [n]
    rfl
  · have n : (reduced q).length - (q.rest.length + 1) = 2 := by
      simp only [reduced,List.length_cons]
      omega
    rw [n]
    rfl

/-- The same loss test on the earlier side cannot delete the s.
The changed side really enables the short branch. -/
theorem contrast (q : Request) (h : Domain q) :
    test ⟨.t,q.initial,q.second,q.rest⟩ .lose = false ∧
    test (cluster q) .lose = true := by
  refine ⟨?_,(test_iff ..).mpr (reaches q h)⟩
  rw [h.2.2.1]
  rcases h.2.2.2 with a | a <;> rw [a.2.1] <;> rfl

private def stand : Request := ⟨some "ud",true,.stand,.s,.th,[.a,.n,.a,.m]⟩
private def support : Request := ⟨some "ud",true,.support,.s,.t,[.a,.m,.bh,.a,.n,.a,.m]⟩

theorem examples :
    grammar.outputs stand =
      [[.u,.t,.th,.th,.a,.n,.a,.m],[.u,.t,.th,.a,.n,.a,.m]] ∧
    grammar.outputs support =
      [[.u,.t,.th,.t,.a,.m,.bh,.a,.n,.a,.m],[.u,.t,.t,.a,.m,.bh,.a,.n,.a,.m]] := by
  decide +kernel

theorem controls :
    grammar.outputs {stand with joined := false} = [] ∧
    grammar.outputs {stand with before := some "ni"} = [] ∧
    grammar.outputs {support with root := .stand} = [] ∧
    grammar.outputs {support with rest := [.a,.m,.b,.a,.n,.a,.m]} = [] ∧
    grammar.outputs {stand with root := .other,second := .n} = [] ∧
    [Sound.u,.t,.t,.a,.n,.a,.m] ∉ grammar.outputs stand ∧
    [Sound.u,.t,.th,.a,.m,.bh,.a,.n,.a,.m] ∉ grammar.outputs support := by
  decide +kernel

end Panini.Whole.LastContact
