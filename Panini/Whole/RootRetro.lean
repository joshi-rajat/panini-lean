import Panini.Whole.PrefixStack
import Panini.Whole.LostNasal
import Panini.Whole.CapacityTumun
import Panini.Certified.Tense
import Panini.Certified.FinalConsonants
import Panini.Certified.Sibilants
import Panini.Certified.Retroflexion

/-!
# √skand with vi or pari through the initial s decision

One contiguous preverb, ordinary saṃhitā, anidit skand and direct contact
(no iṭ). The input gives prefix dependencies, a past-time request for the
two prospective niṣṭhā stems (before assigning individual semantic roles),
a capacity construction, or the independently supplied lexical ac analysis
of pari + skand. This last entry is confined to pari. Usage classifications
are sets of occurrence IDs and must agree on *this* occurrence.

The Kāśikā treats 8.3.74 as a fresh grant, even for niṣṭhā. The lexical
exception 8.3.75 takes priority over it for eastern Bharata use. We take
the first, ac analysis, leaving the alternative derivation with t loss
aside. Elsewhere we retain 74's options. Results are internal SLP1 after
these 8.3 steps. M is anusvāra, z is ṣ. In particular skaMdtum awaits
devoicing and homorganic substitution, and parizkanna awaits ṇatva.
No finished inflection, 8.4 changes, independent iṭ analysis, sandhi with
another word, accent, expanded preverb sequences or other roots.

Kāśikāvṛtti (Puṣpā), in particular the contrasts in 8.3.73–75
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/ (42)
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/ (24, 31)
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/ (102)
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/ (65–66)
-/

namespace Panini.Whole.RootRetro
open Batch Certified Derivation
open B008 (Phone oral)

inductive Pre where | vi | pari
  deriving DecidableEq

def Pre.key : Pre → String
  | .vi => "vi" | .pari => "pari"

def Pre.preverb : Pre → Retroflexion.Preverb
  | .vi => .vi | .pari => .pari

inductive Purpose where
  | past (time : Tense.Calendar)
  | capacity (links : List CapacityTumun.Link)
  | lexical

structure Request where
  pre : Pre
  purpose : Purpose
  event : Nat
  related : List Nat
  reference : Particles.Reference := .nonSubstantial
  gap : List Retroflexion.Gap := []
  eastern : List Nat := []
  bharata : List Nat := []

def attached (i : Request) :=
  Stack.marked ⟨i.event,.other "skand",true⟩
    {word := i.pre.key,reference := i.reference,related := i.related} && i.gap.isEmpty

def Attached (i : Request) :=
  i.reference = .nonSubstantial ∧ i.event ∈ i.related ∧ i.gap = []

theorem attached_iff (i : Request) : attached i = true ↔ Attached i := by
  have pradi : i.pre.key ∈ B015.pradi := by cases i.pre <;> decide
  simp [attached,Stack.marked_iff,Stack.Member,pradi,Attached,and_assoc]

inductive Kind where | kta | ktavatu | tumun | ac
  deriving DecidableEq

def scene (i : Request) (ls : List CapacityTumun.Link) : CapacityTumun.Frame :=
  ⟨i.event,{key := .skand, pre := [i.pre.key]},ls,.action⟩

def candidates : Purpose → List Kind
  | .past _ => [.kta,.ktavatu]
  | .capacity _ => [.tumun]
  | .lexical => [.ac]

def license (i : Request) (k : Kind) :=
  match i.purpose with
  | .past t =>
    Tense.nistha {time := t,result := .give (if k = Kind.kta then .kta else .ktavatu)}
  | .capacity ls => !(CapacityTumun.support (scene i ls)).isEmpty
  | .lexical => i.pre == Pre.pari

def choices (i : Request) :=
  (candidates i.purpose).filter fun k => attached i && license i k

def Fits (i : Request) (k : Kind) : Prop :=
  match i.purpose with
  | .past t => Tense.Past t ∧ (k = .kta ∨ k = .ktavatu)
  | .capacity ls => (∃ r, CapacityTumun.Ground (scene i ls) r) ∧ k = .tumun
  | .lexical => i.pre = .pari ∧ k = .ac

def Domain (i : Request) : Prop :=
  Attached i ∧ match i.purpose with
    | .past t => Tense.Past t
    | .capacity ls => ∃ r, CapacityTumun.Ground (scene i ls) r
    | .lexical => i.pre = .pari

theorem support_iff (f : CapacityTumun.Frame) :
    CapacityTumun.support f ≠ [] ↔ ∃ r, CapacityTumun.Ground f r := by
  simp only [← CapacityTumun.support_iff]
  cases CapacityTumun.support f <;> simp

-- connects: Panini.Certified.Tense | Panini.Whole.CapacityTumun | choices_iff | Select both past suffixes or a supported infinitive at the same prefixed event, with a separate lexical ac branch.
theorem choices_iff (i : Request) (k : Kind) :
    k ∈ choices i ↔ Attached i ∧ Fits i k := by
  cases e : i.purpose <;> cases k <;>
    simp [choices,candidates,license,Fits,e,attached_iff,Tense.exactNistha.iff_spec,
      Tense.NisthaLaw,support_iff]

theorem viable (i : Request) : Domain i ↔ ∃ k, Attached i ∧ Fits i k := by
  cases e : i.purpose <;> simp [Domain,Fits,e,exists_and_left]

/-! Preserve the marker history when the spelling is shortened. -/

def citation : Kind → List Phone
  | .kta => [Bhuj.ka,Eti.t,oral .a]
  | .ktavatu => [Bhuj.ka,Eti.t,oral .a,.c .v,oral .a,Eti.t,Bhuj.nasalU]
  | .tumun => CapacityTumun.citation
  | .ac => [oral .a,.c (.stop .palatal .voiceless)]

def log (k : Kind) := Markers.parse (.affix false false) (citation k)
def signs (k : Kind) := (log k).filterMap fun e => match e with
  | .finalIt (.stop .palatal .voiceless) => some 'c'
  | .finalIt (.stop .dental .nasal) => some 'n'
  | _ => Bhuj.key e
def body (k : Kind) := (Markers.spell (Markers.audible (log k))).toList

def Reading (k : Kind) :=
  Markers.source (log k) = citation k ∧
  match k with
  | .kta => signs k = ['k'] ∧ body k = "ta".toList
  | .ktavatu => signs k = ['k','u'] ∧ body k = "tavat".toList
  | .tumun => CapacityTumun.MarkedSuffix ∧ signs k = ['u','n'] ∧ body k = "tum".toList
  | .ac => signs k = ['c'] ∧ body k = ['a']

theorem reading (k : Kind) : Reading k := by
  cases k
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩
  · exact ⟨rfl,CapacityTumun.suffix_read,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl⟩

abbrev Text := List Char

def nasal (k : Kind) : LostNasal.Frame :=
  ⟨"skand".toList,"skand".toList,body k,signs k,false,false⟩

def reduced (k : Kind) :=
  let f := nasal k
  if LostNasal.loss f then LostNasal.thin f else f.current

def Reduced (k : Kind) (r : Text) :=
  StemChanges.RegularN (LostNasal.focus (nasal k) r) ∨
  ((¬ ∃ v, StemChanges.RegularN (LostNasal.focus (nasal k) v)) ∧ r = "skand".toList)

theorem reduced_iff (k : Kind) (r : Text) : Reduced k r ↔ r = reduced k := by
  cases e : LostNasal.loss (nasal k) <;>
    simp [Reduced,LostNasal.loss_iff,reduced,e] <;> rfl

def joint (k : Kind) (r : Text) : FinalConsonants.Frame :=
  {key := "skand",lead := r.dropLast,last := r.getLast?.getD '?',
   ending := match k with
     | .kta => .kta
     | .ktavatu => .ktavatu
     | _ => .other}

def contacts (k : Kind) (r : Text) :=
  FinalConsonants.operations .contact (joint k r)

def fused (k : Kind) (r : Text) :=
  (contacts k r).head?.getD (r ++ body k)

def Fused (k : Kind) (r w : Text) :=
  FinalConsonants.prescription .contact ⟨joint k r,w⟩ ∨
  ((¬ ∃ v, FinalConsonants.prescription .contact ⟨joint k r,v⟩) ∧ w = r ++ body k)

theorem contact_iff (k : Kind) (r w : Text) :
    FinalConsonants.prescription .contact ⟨joint k r,w⟩ ↔ w ∈ contacts k r := by
  rw [← FinalConsonants.exactContact.iff_spec,FinalConsonants.test_iff]
  rfl

theorem fused_iff (k : Kind) (w : Text) :
    Fused k (reduced k) w ↔ w = fused k (reduced k) := by
  have size : (contacts k (reduced k)).length ≤ 1 := by cases k <;> decide
  simp only [Fused,contact_iff,fused]
  generalize contacts k (reduced k) = xs at *
  rcases xs with _ | ⟨x,_ | ⟨y,z⟩⟩ <;> simp_all

/-- The same two positions hold nn after the contact rule and nd
when the original nasal survived. Both are internal. -/
def point (c : Option Char) : Sibilants.Letter :=
  ((c.bind Grammar.Phonemes.readSound?).map Sibilants.lit).getD .other

def pair (w : Text) : Sibilants.Contact :=
  {Sibilants.propose (point w[3]?) (point w[4]?) .anusvara with
    endPada := false,startPada := false}

def replaceN (w : Text) := w.take 3 ++ 'M' :: w.drop 4
def adjust (w : Text) := if Sibilants.internal (pair w) then replaceN w else w

def Adjusted (w u : Text) :=
  (Sibilants.InternalSpec (pair w) ∧ u = replaceN w) ∨
  (¬Sibilants.InternalSpec (pair w) ∧ u = w)

theorem adjusted_iff (w u : Text) : Adjusted w u ↔ u = adjust w := by
  by_cases a : Sibilants.InternalSpec (pair w) <;>
    simp [adjust,Adjusted,Sibilants.exactInternal.iff_spec,a]

def build (k : Kind) := adjust (fused k (reduced k))

def Built (k : Kind) (u : Text) :=
  Reading k ∧ ∃ r w, Reduced k r ∧ Fused k r w ∧ Adjusted w u

-- connects: Panini.Whole.LostNasal | Panini.Certified.FinalConsonants | built_iff | The surviving root is split at its new last letter for d plus niṣṭhā t, then the resulting nasal contact is inspected.
theorem built_iff (k : Kind) (u : Text) : Built k u ↔ u = build k := by
  simp only [Built,reading,true_and,reduced_iff,adjusted_iff]
  constructor
  · rintro ⟨_,w,rfl,h,rfl⟩
    rw [(fused_iff k w).mp h]
    rfl
  · rintro rfl
    exact ⟨_,_,rfl,(fused_iff k _).mpr rfl,rfl⟩

def rest : Kind → Text
  | .kta => "kanna".toList
  | .ktavatu => "kannavat".toList
  | .tumun => "kaMdtum".toList
  | .ac => "kaMda".toList

theorem shape (k : Kind) : build k = 's' :: rest k := by cases k <;> rfl

structure Stem where
  pre : Pre
  kind : Kind
  east : Bool
  bharata : Bool
  text : Text
  deriving DecidableEq

def carry (i : Request) (k : Kind) (u : Text) : Stem :=
  ⟨i.pre,k,i.eastern.contains i.event,i.bharata.contains i.event,u⟩

def Issued (i : Request) (k : Kind) (h : Stem) :=
  Attached i ∧ Fits i k ∧ ∃ u, Built k u ∧ h = carry i k u

def issue : Pass Request Kind Stem where
  accepts := Domain
  allows := Issued
  run i := (choices i).map fun k => (k,carry i k (build k))
  checked i k h := by
    simp only [List.mem_map,Prod.mk.injEq,choices_iff,Issued,built_iff]
    constructor
    · rintro ⟨_,⟨a,f⟩,rfl,rfl⟩
      exact ⟨a,f,_,rfl,rfl⟩
    · rintro ⟨a,f,_,rfl,rfl⟩
      exact ⟨_,⟨a,f⟩,rfl,rfl⟩
  progress i := by
    rw [viable]
    constructor
    · rintro ⟨k,a,f⟩
      exact ⟨k,_,a,f,_,(built_iff k _).mpr rfl,rfl⟩
    · rintro ⟨k,_,a,f,_⟩
      exact ⟨k,a,f⟩

/-! Check the exception on the dental proposal. Testing the exception
on ṣ instead would always fail, even in the fixed lexical use. -/

def suffix : Kind → Retroflexion.Suffix
  | .kta => .kta | .ktavatu => .ktavatu | .tumun => .other | .ac => .ac

def query (h : Stem) (z : Bool) : Retroflexion.Prefixed :=
  {prep := h.pre.preverb,root := .skand,suffix := suffix h.kind,
   eastern := h.east,bharata := h.bharata,
   site := {focus := if h.text.head? = some 's' then Retroflexion.lit .s else .other,
            out := [Retroflexion.lit (if z then .«ṣ» else .s)]}}

def licensed (h : Stem) :=
  Retroflexion.leapVi (query h true) || Retroflexion.leapPari (query h true)

def fixed (h : Stem) := Retroflexion.easternUsage (query h false)

def mayChange (h : Stem) := licensed h && !fixed h

def Available (h : Stem) :=
  (h.pre = .vi ∧ h.kind ≠ .kta ∧ h.kind ≠ .ktavatu) ∨ h.pre = .pari

def Override (h : Stem) :=
  h.pre = .pari ∧ h.kind = .ac ∧ h.east = true ∧ h.bharata = true

theorem licensed_iff (h : Stem) (e : h.text.head? = some 's') :
    licensed h = true ↔ Available h := by
  rw [licensed,Bool.or_eq_true,Retroflexion.exactLeapVi.iff_spec,
    Retroflexion.exactLeapPari.iff_spec]
  cases p : h.pre <;> cases k : h.kind <;>
    simp [Available,p,k,Retroflexion.LeapViSpec,Retroflexion.LeapPariSpec,
      query,e,Retroflexion.Linked,Retroflexion.Input,Retroflexion.Both,
      Retroflexion.Result,Pre.preverb,suffix]

theorem fixed_iff (h : Stem) (e : h.text.head? = some 's') :
    fixed h = true ↔ Override h := by
  rw [fixed,Retroflexion.exactEasternUsage.iff_spec]
  cases p : h.pre <;> cases k : h.kind <;>
    simp [Override,p,k,Retroflexion.EasternUsageSpec,query,e,Retroflexion.Linked,
      Retroflexion.Input,Retroflexion.Result,Pre.preverb,suffix]

theorem change_iff (h : Stem) (e : h.text.head? = some 's') :
    mayChange h = true ↔ Available h ∧ ¬Override h := by
  simp only [mayChange,Bool.and_eq_true,licensed_iff h e,← fixed_iff h e]
  cases fixed h <;> simp

def spell (h : Stem) (z : Bool) :=
  let root := if z then 'z' :: h.text.drop 1 else h.text
  h.pre.key ++ String.mk root

def Realized (h : Stem) (z : Bool) (w : String) :=
  Built h.kind h.text ∧ (z = false ∨ (Available h ∧ ¬Override h)) ∧ w = spell h z

def endings (h : Stem) :=
  (false,spell h false) :: if mayChange h then [(true,spell h true)] else []

def finish : Pass Stem Bool String where
  accepts h := Built h.kind h.text
  allows := Realized
  run h := if h.text = build h.kind then endings h else []
  checked h z w := by
    by_cases b : h.text = build h.kind
    · have e : h.text.head? = some 's' := by rw [b,shape]; rfl
      simp only [if_pos b,Realized,built_iff,b,true_and,← change_iff h e]
      cases z <;> cases m : mayChange h <;> simp [endings,m]
    · simp [b,Realized,built_iff]
  progress h := by
    exact ⟨fun b => ⟨false,_,b,.inl rfl,rfl⟩,fun ⟨_,_,b,_⟩ => b⟩

theorem feeds : issue.Feeds finish := by
  rintro i k _ ⟨_,_,u,b,rfl⟩
  exact b

def derive := issue.chain finish feeds
def words (i : Request) := derive.outputs i

-- connects: Panini.Certified.FinalConsonants | Panini.Certified.Retroflexion | history | Keep the original suffix identity across the d and t edits and prioritize the lexical veto on the actual prefixed stem.
theorem history (i : Request) (k : Kind) (h : Stem) (z : Bool) (w : String) :
    ((k,h,z),w) ∈ derive.run i ↔ Issued i k h ∧ Realized h z w :=
  derive.checked i (k,h,z) w

/-- Independent statement in terms of the event and its membership in
the two usage classes. The infinitive is the only non-niṣṭhā request
admitted after vi. -/
def Sharp (i : Request) (k : Kind) :=
  (i.pre = .pari ∨ k = .tumun) ∧
    ¬(k = .ac ∧ i.event ∈ i.eastern ∧ i.event ∈ i.bharata)

def Pattern (i : Request) (k : Kind) (w : String) :=
  w = i.pre.key ++ String.mk ('s' :: rest k) ∨
    (Sharp i k ∧ w = i.pre.key ++ String.mk ('z' :: rest k))

theorem sharp_iff (i : Request) (k : Kind) (u : Text) (f : Fits i k) :
    Available (carry i k u) ∧ ¬Override (carry i k u) ↔ Sharp i k := by
  have h : k = .ac → i.pre = .pari := by
    intro j
    cases e : i.purpose <;> simp [Fits,e,j] at f
    exact f
  cases p : i.pre <;> cases j : k <;>
    simp [Available,carry,Override,Sharp,p,j] at h ⊢

-- connects: Panini.Whole.PrefixStack | Panini.Certified.Retroflexion | output_iff | Classify all returned 8.3 strings by dependency, construction, preverb and same-occurrence dialect restriction.
theorem output_iff (i : Request) (w : String) :
    w ∈ words i ↔ Attached i ∧ ∃ k, Fits i k ∧ Pattern i k w := by
  rw [words,Pass.realizes]
  constructor
  · rintro ⟨⟨k,h,z⟩,t⟩
    change Issued i k h ∧ Realized h z w at t
    obtain ⟨⟨a,f,u,b,rfl⟩,_,d,e⟩ := t
    have t := (built_iff k u).mp b
    rw [shape] at t
    subst u
    refine ⟨a,k,f,?_⟩
    cases z
    · exact .inl e
    · exact .inr ⟨(sharp_iff i k _ f).mp (d.resolve_left (by decide)),e⟩
  · rintro ⟨a,k,f,p⟩
    have b := (built_iff k _).mpr (shape k).symm
    let h := carry i k ('s' :: rest k)
    have j : Issued i k h := ⟨a,f,_,b,rfl⟩
    rcases p with e | ⟨q,e⟩
    · exact ⟨(k,h,false),j,b,.inl rfl,e⟩
    · exact ⟨(k,h,true),j,b,.inr ((sharp_iff i k _ f).mpr q),e⟩

theorem progress (i : Request) : words i ≠ [] ↔ Domain i := by
  simpa [words,Pass.outputs] using (derive.productive i).symm

/-- Every admitted suffix actually yields its dental witness. -/
theorem dental (i : Request) (k : Kind) (a : Attached i) (f : Fits i k) :
    i.pre.key ++ String.mk ('s' :: rest k) ∈ words i :=
  (output_iff i _).mpr ⟨a,k,f,.inl rfl⟩

/-- Two passes, each with at most two branches. The attachment, time,
capacity and usage tests only traverse the finite input lists. -/
theorem bounded (i : Request) : (words i).length ≤ 4 := by
  have flat (hs : List Stem) : (hs.flatMap finish.outputs).length ≤ 2 * hs.length := by
    induction hs with
    | nil => simp
    | cons h hs ih =>
      have one : (finish.outputs h).length ≤ 2 := by
        by_cases b : h.text = build h.kind <;> cases m : mayChange h <;>
          simp [Pass.outputs,finish,b,endings,m]
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  unfold words derive
  rw [Pass.outputs_chain]
  apply Nat.le_trans (flat _)
  have h : (choices i).length ≤ 2 :=
    Nat.le_trans (List.length_filter_le _ (candidates i.purpose)) (by cases i.purpose <;> simp [candidates])
  simp only [Pass.outputs,issue,List.length_map]
  omega

private def prior : Tense.Calendar := ⟨10,5,1,⟨2,some 4⟩,[]⟩

private def sample : Request :=
  {pre := .pari,purpose := .past prior,event := 3,related := [1,3],
   eastern := [3,6],bharata := [3,8]}

private def nameUse : Request := {sample with purpose := .lexical}

private def able : CapacityTumun.Link :=
  {target := 3,head := .verb {key := .shak}}

private def effort : Request := {sample with pre := .vi,purpose := .capacity [able]}

theorem past_pair :
    words sample = ["pariskanna","parizkanna","pariskannavat","parizkannavat"] ∧
    words {sample with pre := .vi} = ["viskanna","viskannavat"] := by decide

theorem regional_pair :
    words nameUse = ["pariskaMda"] ∧
    words {nameUse with bharata := [8]} = ["pariskaMda","parizkaMda"] ∧
    words {nameUse with eastern := [6]} = ["pariskaMda","parizkaMda"] := by decide

theorem infinitive_pair :
    words effort = ["viskaMdtum","vizkaMdtum"] ∧
    words {effort with purpose := .capacity [{able with target := 1}]} = [] := by decide

theorem controls :
    words {sample with related := [1]} = [] ∧
    words {sample with gap := [.copy]} = [] ∧
    words {sample with purpose := .past {prior with more := [⟨9,none⟩]}} = [] ∧
    words {nameUse with pre := .vi} = [] := by decide

end Panini.Whole.RootRetro
