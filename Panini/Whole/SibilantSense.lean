import Panini.Whole.MarkKrt
import Panini.Whole.Retention
import Panini.Whole.Nominal
import Panini.Grammar.Phonemes
import Panini.Grammar.Visarga
import Panini.Certified.Retroflexion
import Panini.Certified.Consonants

/-!
# From characteristic fear to the cluster of bhīruṣṭhānam

Kāśikā 3.2.174 gives bhīruḥ and bhīlukaḥ. Take the two ordinary
suffixes of MarkKrt, excluding supplementary krukan. Under 8.3.81 the
Kāśikā gives bhīruṣṭhānam and contrasts bhīroḥ sthānaṃ paśya. The
compound with bhīluka and both duals below are predictions. The second
consonant changes separately, as in the tavarga examples under 8.4.41.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.174.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.41.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.24.htm

Earlier Satva takes a bare first member and MarkKrt stops at the
accented stem. Here the same fear reading supplies both possible
dependents. Their actual spelling, the surviving genitive and the
head after inflection matter at the next two sites. WordRetro has
a different aluk option for the sister of a parent.

Assume a singular genitive dependent, neutral association, ordinary
sthāna 'place', one or two places, nominative or accusative at pause.
Occurrence links and referents are supplied. Coreference is a structural
control for the genitive route. No claim that every input is felicitous.
Exclude abuse, other compound analyses, accent after primary formation,
optional recitation and external sandhi. The output gives the inflected
head or compound. A free dependent is recorded as stem and technical suP,
without genitive realization or the subsequent paśya boundary.
-/

namespace Panini.Whole.SibilantSense

open Batch Certified Integration
open Grammar.Visarga (iast)

structure Input where
  scene : MarkKrt.Frame
  owner : Nat
  place : Nat
  links : List (Nat × Nat)
  ownerRef : Nat
  placeRef : Nat
  slot : B160.Direct
  count : Nat

def Linked (x : Input) :=
  x.owner ≠ x.place ∧
    ((x.owner,x.place) ∈ x.links ∨ (x.place,x.owner) ∈ x.links)

def Small (n : Nat) := n = 1 ∨ n = 2

def Domain (x : Input) :=
  x.scene.root = .fear ∧ MarkKrt.Qualified x.scene ∧ Small x.count ∧ Linked x

def query (x : Input) (l : String) : CompoundLimits.Gen :=
  {pair := ⟨⟨x.owner,l,some .gen⟩,
            ⟨x.place,"sthāna",some (if x.slot = .nom then .nom else .acc)⟩,x.links⟩
   dependentRef := x.ownerRef
   headRef := x.placeRef}

theorem free_iff (x : Input) (l : String) :
    GenitiveJoin.phrase (query x l) ∈ GenitiveJoin.plans (query x l) ↔ Linked x := by
  simp [GenitiveJoin.free_iff,GenitiveJoin.Forced,CompoundLimits.Source,
    Coordination.Supported,query,Linked]

theorem joined_iff (x : Input) (l : String) :
    GenitiveJoin.joined (query x l) ∈ GenitiveJoin.plans (query x l) ↔
      Linked x ∧ x.placeRef ≠ x.ownerRef := by
  simp [GenitiveJoin.join_iff,GenitiveJoin.Barred,GenitiveJoin.Withheld,
    GenitiveJoin.Present,GenitiveJoin.Place,CompoundLimits.Restricted,
    CompoundLimits.Source,Coordination.Supported,query,Linked]

def internal (l : String) : Retention.Site :=
  {left := l,right := "sthāna",n := .sg}

def endings (x : Input) (l : String) : List (Option String) :=
  let g := query x l
  let ps := GenitiveJoin.plans g
  (if ps.contains (GenitiveJoin.phrase g) then [some (B063.sup .gen .sg)] else []) ++
  (if ps.contains (GenitiveJoin.joined g) then Retention.choices (internal l) else [])

def Kind (x : Input) (e : Option String) :=
  e = some "ṅas" ∨ x.placeRef ≠ x.ownerRef ∧ e = none

-- connects: Panini.Whole.GenitiveJoin | Panini.Whole.Retention | endings_iff | The coreference bar on the joined proposal prevents the internal deletion while the free genitive survives.
theorem endings_iff (x : Input) (l : String) (e : Option String) :
    e ∈ endings x l ↔ Linked x ∧ Kind x e := by
  have k := Retention.only_luk (internal l) rfl
    (by simp [Retention.Related,internal,WordJoins.Relation])
  simp only [endings,List.contains_iff_mem,free_iff,joined_iff,k]
  by_cases a : Linked x <;> by_cases b : x.placeRef = x.ownerRef <;>
    simp [free_iff,joined_iff,a,b,Kind,B063.sup]

/-- In this neutral two-member construction an ending survives precisely
in the separate plan. The phonological stage gets no rule index. -/
structure Site where
  left : String
  gen : Option String
  slot : B160.Direct
  count : Nat
  deriving DecidableEq

def key (w : MarkKrt.Word) := (Grammar.Phonemes.slpToIAST? w.1).getD ""
def cell (x : Input) (l : String) (e : Option String) : Site := ⟨l,e,x.slot,x.count⟩

def drafts (x : Input) : List (MarkKrt.Word × Site) :=
  if x.scene.root == .fear && (x.count == 1 || x.count == 2) then
    (MarkKrt.grammar.outputs x.scene).flatMap fun w =>
      (endings x (key w)).map fun e => (w,cell x (key w) e)
  else []

def First (w : MarkKrt.Word) := w = MarkKrt.bhiru ∨ w = MarkKrt.bhiluka

def Issued (x : Input) (w : MarkKrt.Word) (m : Site) :=
  Domain x ∧ First w ∧ Kind x m.gen ∧ m = cell x (key w) m.gen

-- connects: Panini.Whole.MarkKrt | Panini.Whole.GenitiveJoin | drafts_iff | Every characteristic formation reaches exactly the genitive plans available to these two nominal occurrences.
theorem drafts_iff (x : Input) (w : MarkKrt.Word) (m : Site) :
    (w,m) ∈ drafts x ↔ Issued x w m := by
  simp only [drafts,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  split
  · next h =>
    simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq,MarkKrt.outputs_iff,
      MarkKrt.Realizes,h.1,true_and,reduceCtorEq,false_and,or_false,endings_iff]
    constructor
    · rintro ⟨z,⟨q,f⟩,e,⟨a,b⟩,rfl,rfl⟩
      exact ⟨⟨h.1,q,h.2,a⟩,f,b,rfl⟩
    · rintro ⟨⟨_,q,_,a⟩,f,b,c⟩
      exact ⟨w,⟨q,f⟩,m.gen,⟨a,b⟩,rfl,c.symm⟩
  · next h =>
    exact iff_of_false List.not_mem_nil (fun a => h ⟨a.1.1,a.1.2.2.1⟩)

def formation : Pass Input MarkKrt.Word Site where
  accepts := Domain
  allows := Issued
  run := drafts
  checked := drafts_iff
  progress x :=
    ⟨fun h => ⟨MarkKrt.bhiru,cell x (key MarkKrt.bhiru) (some "ṅas"),
       h,.inl rfl,.inl rfl,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

def Name (l : String) := l = "bhīru" ∨ l = "bhīluka"

theorem name_iff (l : String) : (∃ w, First w ∧ key w = l) ↔ Name l := by
  constructor
  · rintro ⟨w,(rfl|rfl),rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl|rfl)
    · exact ⟨MarkKrt.bhiru,.inl rfl,rfl⟩
    · exact ⟨MarkKrt.bhiluka,.inr rfl,rfl⟩

def Ready (m : Site) :=
  Name m.left ∧ (m.gen = some "ṅas" ∨ m.gen = none) ∧ Small m.count

instance readyDecidable (m : Site) : Decidable (Ready m) := by
  unfold Ready Name Small
  infer_instance

def front (m : Site) := if m.gen.isNone then m.left else ""
def base (m : Site) := front m ++ "sthān"
def request (m : Site) : Nominal.Request :=
  ⟨base m ++ "a",.neuter,NumberCase.directCase m.slot,m.count⟩

def tail (n : Nat) := if n = 1 then "am" else "e"
def before (m : Site) := base m ++ tail m.count

/-- The raw word is declined before either late change. Neither
of these number cells introduces a nasal for the nominal scan. -/
theorem declined (m : Site) (h : Ready m) :
    (Nominal.grammar false).outputs (request m) = [before m] := by
  have parse : Retroflex.base? (base m ++ "a") = some (base m) := by
    rcases m with ⟨l,e,d,n⟩
    rcases h with ⟨rfl|rfl,rfl|rfl,_⟩ <;> rfl
  rw [Nominal.agreement]
  simp only [request,Grammar.Paradigm.count_forms parse,before,tail]
  rcases h.2.2 with s|s
  · rw [s]
    change Grammar.Paradigm.forms _ .neuter _ (NumberCase.toCount .singular) = [_ ++ "am"]
    rw [(Grammar.Paradigm.neuter_direct (base m) m.slot .singular).2,
      (Retroflex.unchanged _).1,(Fruit.endings _).1]
  · rw [s]
    change Grammar.Paradigm.forms _ .neuter _ (NumberCase.toCount .dual) = [_ ++ "e"]
    rw [(Grammar.Paradigm.neuter_direct (base m) m.slot .dual).2,
      (Retroflex.unchanged _).2,(Fruit.endings _).2.1]

def joint (m : Site) : Retroflexion.Pair :=
  {first := m.left,second := "sthāna",compound := m.gen.isNone,
   site := {after := [Retroflexion.lit .th],
            out := [Retroflexion.lit .«ṣ»,Retroflexion.lit .th]}}

def Trigger (m : Site) := m.gen = none ∧ m.left = "bhīru"

instance triggerDecidable (m : Site) : Decidable (Trigger m) := by
  unfold Trigger
  infer_instance

theorem sharp_iff (m : Site) : Retroflexion.fear (joint m) = true ↔ Trigger m := by
  simp [Retroflexion.exactFear.iff_spec,Retroflexion.FearSpec,Retroflexion.Input,
    Retroflexion.Joined,Retroflexion.Adjacent,Retroflexion.Result,joint,Trigger]

def contact (onset : Sound) : Consonants.Contact :=
  ⟨.th,onset,true,.internal,false,.«ṭh»⟩

theorem contact_iff (onset : Sound) (h : onset = .s ∨ onset = .«ṣ») :
    Consonants.runRetro (contact onset) = true ↔ onset = .«ṣ» := by
  rw [Consonants.exactRetroflex.iff_spec]
  rcases h with rfl|rfl <;>
    simp [contact,Consonants.retroSpec,Consonants.veto42,Consonants.veto43,
      Consonants.matchesRow,List.zip]

def cluster (m : Site) : Sound × Sound :=
  let onset := if Retroflexion.fear (joint m) then Sound.«ṣ» else .s
  (onset,if Consonants.runRetro (contact onset) then .«ṭh» else .th)

-- connects: Panini.Certified.Retroflexion | Panini.Certified.Consonants | cluster_eq | Only the changed s licenses a rank-preserving change on the following aspirate inside the head.
theorem cluster_eq (m : Site) :
    cluster m = if Trigger m then (.«ṣ»,.«ṭh») else (.s,.th) := by
  by_cases h : Trigger m <;>
    simp [cluster,sharp_iff,h,contact_iff .s (.inl rfl),contact_iff .«ṣ» (.inr rfl)]

/-- A free dependent remains segmented. The entire following word is
printed in either case, with the inflected tail retained verbatim. -/
structure Reading where
  dependent : Option (String × String)
  word : String
  deriving DecidableEq

def spell (m : Site) (z : String) : Reading :=
  let c := cluster m
  let start := front m
  let rest := z.data.drop start.data.length
  let word := match rest with
    | 's' :: 't' :: 'h' :: xs => start ++ iast c.1 ++ iast c.2 ++ String.mk xs
    | _ => z
  ⟨m.gen.map (m.left,·),word⟩

/-- Independent output criterion on stems, constituents and count. -/
def reading (m : Site) : Reading :=
  match m.gen with
  | some e => ⟨some (m.left,e),"sthān" ++ tail m.count⟩
  | none => ⟨none,m.left ++ (if m.left = "bhīru" then "ṣṭhān" else "sthān") ++ tail m.count⟩

theorem pronounced (m : Site) (h : Ready m) : spell m (before m) = reading m := by
  unfold spell
  rw [cluster_eq]
  rcases m with ⟨l,e,d,n⟩
  rcases h with ⟨rfl|rfl,rfl|rfl,rfl|rfl⟩ <;> rfl

def finish (m : Site) : List (String × Reading) :=
  if Ready m then
    (Nominal.grammar false).outputs (request m) |>.map fun z => (z,spell m z)
  else []

-- connects: Panini.Whole.Nominal | Panini.Certified.Retroflexion | finish_eq | The actual neuter singular or dual word carries its own tail through the compound-sensitive s change.
theorem finish_eq (m : Site) :
    finish m = if Ready m then [(before m,reading m)] else [] := by
  by_cases h : Ready m
  · simp [finish,h,declined m h,pronounced m h]
  · simp [finish,h]

def pronunciation : Pass Site String Reading where
  accepts := Ready
  allows m z o := Ready m ∧ z = before m ∧ o = reading m
  run := finish
  checked := by
    intro m z o
    rw [finish_eq]
    split <;> simp_all
  progress m := ⟨fun h => ⟨_,_,h,rfl,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

theorem feeds : formation.Feeds pronunciation := by
  intro x w m h
  change Issued x w m at h
  change Ready m
  obtain ⟨a,b,c,d⟩ := h
  rw [d]
  exact ⟨(name_iff _).mp ⟨w,b,rfl⟩,c.imp_right And.right,a.2.2.1⟩

def grammar := formation.chain pronunciation feeds

theorem history (x : Input) (w : MarkKrt.Word) (m : Site) (z : String) (o : Reading) :
    ((w,m,z),o) ∈ grammar.run x ↔
      Issued x w m ∧ Ready m ∧ z = before m ∧ o = reading m :=
  grammar.checked x (w,m,z) o

theorem continues {x : Input} {w : MarkKrt.Word} {m : Site} (h : (w,m) ∈ drafts x) :
    ∃ z o, ((w,m,z),o) ∈ grammar.run x :=
  formation.continues pronunciation feeds h

def Licensed (x : Input) (o : Reading) :=
  Domain x ∧ ∃ l e, Name l ∧ Kind x e ∧ o = reading (cell x l e)

-- connects: Panini.Whole.MarkKrt | Panini.Certified.Consonants | sound_complete | The fear reading, sense of the two occurrences and count determine both the inflected word and any remaining free genitive.
theorem sound_complete (x : Input) (o : Reading) :
    o ∈ grammar.outputs x ↔ Licensed x o := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨w,m,z⟩,⟨d,f,k,e⟩,_,_,rfl⟩
    exact ⟨d,key w,m.gen,(name_iff _).mp ⟨w,f,rfl⟩,k,congrArg reading e⟩
  · rintro ⟨d,l,e,n,k,rfl⟩
    obtain ⟨w,f,rfl⟩ := (name_iff l).mpr n
    have a : Issued x w (cell x (key w) e) := ⟨d,f,k,rfl⟩
    exact ⟨(w,_,before (cell x (key w) e)),a,feeds _ _ _ a,rfl,rfl⟩

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] :=
  grammar.productive x

/-- Acyclic. Each of at most two stems receives at most two plans.
Each is inflected once, followed by one s test and one stop test. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 4 := by
  by_cases h : Domain x
  · have words := MarkKrt.forms x.scene h.2.1
    rw [h.1] at words
    have small : x.count = 1 ∨ x.count = 2 := h.2.2.1
    have de (l : String) : endings x l =
        [some "ṅas"] ++ (if x.placeRef ≠ x.ownerRef then [none] else []) := by
      have k := Retention.only_luk (internal l) rfl
        (by simp [Retention.Related,internal,WordJoins.Relation])
      simp [endings,List.contains_iff_mem,free_iff,joined_iff,h.2.2.2,k,B063.sup]
    have len : (drafts x).length ≤ 4 := by
      by_cases e : x.placeRef = x.ownerRef <;>
        simp [drafts,words,MarkKrt.paradigm,h.1,small,de,e]
    have unit (m : Site) : (finish m).length ≤ 1 := by
      rw [finish_eq]
      split <;> simp
    suffices allLengths : ∀ ys : List (MarkKrt.Word × Site),
        (ys.flatMap fun p => (finish p.2).map fun q => ((p.1,p.2,q.1),q.2)).length ≤ ys.length from
      Nat.le_trans (allLengths (drafts x)) len
    intro ys
    induction ys with
    | nil => simp
    | cons p ys ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
      have := unit p.2
      omega
  · have e := Classical.byContradiction (fun ne => h ((progress x).mpr ne))
    rw [e]
    decide

def sample : Input := ⟨MarkKrt.sample .fear,3,7,[(7,3)],10,12,.acc,1⟩

theorem witnesses :
    ⟨none,"bhīruṣṭhānam"⟩ ∈ grammar.outputs sample ∧
    ⟨some ("bhīru","ṅas"),"sthānam"⟩ ∈ grammar.outputs sample ∧
    ⟨none,"bhīlukasthāne"⟩ ∈ grammar.outputs {sample with count := 2,slot := .nom} := by
  decide

theorem controls :
    ⟨none,"bhīrusthānam"⟩ ∉ grammar.outputs sample ∧
    ⟨none,"bhīruṣthānam"⟩ ∉ grammar.outputs sample ∧
    ⟨none,"bhīlukaṣṭhānam"⟩ ∉ grammar.outputs sample ∧
    ⟨some ("bhīru","ṅas"),"ṣṭhānam"⟩ ∉ grammar.outputs sample ∧
    ⟨none,"bhīruṣṭhānam"⟩ ∉ grammar.outputs {sample with placeRef := 10} ∧
    grammar.outputs {sample with links := [(3,6)]} = [] ∧
    grammar.outputs {sample with scene := {sample.scene with readings := [.ability]}} = [] := by
  decide

end Panini.Whole.SibilantSense
