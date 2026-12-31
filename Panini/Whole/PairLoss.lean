import Panini.Certified.StemOptions
import Panini.Certified.Coordination
import Panini.Whole.Descendant
import Panini.Whole.PlaceNames
import Panini.Whole.Nominal
import Panini.Batch.B070

/-!
# Two plural lineages, their phak slots and the first vowel of the result

Only the primary masculine gotra readings of Upaka and Lamaka are in
scope. We take the derivative branch, and either an individual lineage or
the joined branch of their ordered itaretara dvandva. Each member has its
own descent analysis. Its head ID identifies both the occurrence and the
group denoted by its new suffix. The cardinalities concern disjoint groups
when the heads differ. We require the two *individual* plural analyses of
the Kāśikā paraphrase. A large total alone does not license this route.

The scope starts before the choice of phak. There is no prospective
taddhita, feminine, change of order or optional internal aluk. The joint
reading starts with the two nominative paraphrase slots. As in the
commentary, assume their ordinary internal suP loss and the transparent
a+l contact. The supplied outer case ranges over all seven non-address
cases. We test only the first-vowel ground for vṛddha, excluding further
name conventions. A failure excludes just this route.

AffixDisappearances already illustrates nominative plurals. Here the
question is which derivations from independent genitive and bearer
analyses reach a given designation, external case history and word.
The two choices in the compound are tested separately. Neither is
copied from the other. The free forms and the pair use the same probe.

Kāśikā on the primary phak grant and the two members of naḍādi
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.99.htm
On the two readings of ca that admit a compound and their distinction
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.29.htm
On both affixes in the ordered pair and the two free alternatives
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.68.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.69.htm
On the designation by the first vowel of the whole
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.73.htm
-/

namespace Panini.Whole.PairLoss

open Batch Certified
open B063 (Case)
open B023 (Ca)
open FamilyNames (Frame Descent Layer)
open StemOptions (Coord)

inductive Founder where
  | upaka | lamaka
  deriving DecidableEq, Repr

def key : Founder → String
  | .upaka => "upaka"
  | .lamaka => "lamaka"

def devanagari : Founder → String
  | .upaka => "उपक"
  | .lamaka => "लमक"

structure Group where
  frame : Frame
  prior : List Layer := []
  counted : Nat
  size : Nat

def ancestry (g : Group) : Descendant.Request :=
  {family := {toFrame := g.frame, grade := .gotra, history := g.prior}}

def grant (r : Founder) (g : Group) :=
  g.frame.stem == key r && (Descendant.select (ancestry g)).contains (key r, .phak)

def Primary (r : Founder) (g : Group) :=
  g.frame.stem = key r ∧ Descent g.frame ∧ g.prior = []

/-- The specialist wins even though both citations end in short a. -/
theorem phak_iff (r : Founder) (g : Group) : grant r g = true ↔ Primary r g := by
  have e : FamilyNames.Eligible (ancestry g).family ↔ Descent g.frame ∧ g.prior = [] := by
    simp [FamilyNames.Eligible, ancestry]
  rw [grant, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, Descendant.selected, e]
  refine ⟨fun ⟨h,d,_⟩ => ⟨h,d⟩, fun ⟨h,d⟩ => ⟨h,d,.inl (.inr (.inl ?_))⟩⟩
  have listed : (ancestry g).family.stem ∈ FeminineDerivations.Descent.nadaPlain := by
    change g.frame.stem ∈ _
    rw [h]
    cases r <;> decide
  exact ⟨e.mpr d,.inl rfl,.inl ⟨.inl listed,.inr (by
    simp [Descendant.ask, FeminineDerivations.Descent.atBase, FamilyNames.attach, ancestry, h])⟩⟩

inductive Position where
  | free (name : Founder)
  | first | last

def Position.root : Position → Founder
  | .free r => r
  | .first => .upaka
  | .last => .lamaka

def Position.context : Position → Coord
  | .free _ => .alone
  | .first => .leftOf (devanagari .lamaka)
  | .last => .rightOf (devanagari .upaka)

def joint : Position → Bool
  | .free _ => false
  | _ => true

def site (p : Position) (g : Group) (keep : Bool) : StemOptions.Family :=
  let stem := g.frame.stem
  {left := [stem], token := "phak", key := devanagari p.root, coord := p.context
   number := g.size, counted := g.counted, suffixReferent := g.frame.head
   gender := .masc, meaning := .gotra
   result := if keep then (.retain,[stem,"phak"]) else (.luk,[stem])}

def Own (g : Group) := 3 ≤ g.size ∧ g.frame.head = g.counted

def Supported (r : Founder) (g : Group) := Primary r g ∧ Own g

private theorem own_iff (p : Position) (g : Group) (k : Bool) :
    StemOptions.Gotra (site p g k) ↔ Own g := by
  simp [StemOptions.Gotra, StemOptions.Several, StemOptions.Veto, site, Own]

private theorem pair_iff (p : Position) (g : Group) (k : Bool) :
    StemOptions.Paired (site p g k) ↔ joint p = true := by
  cases p with
  | free r => simp [StemOptions.Paired, site, Position.context, joint]
  | first => exact iff_of_true ⟨"उपक","लमक",by decide,.inl ⟨rfl,rfl⟩⟩ rfl
  | last => exact iff_of_true ⟨"उपक","लमक",by decide,.inr ⟨rfl,rfl⟩⟩ rfl

private theorem deleted (p : Position) (g : Group) (k : Bool) :
    StemOptions.Removed (site p g k).toSite ↔ k = false := by
  cases k <;> simp [StemOptions.Removed, site]

private theorem retained (p : Position) (g : Group) (k : Bool) :
    StemOptions.Retained (site p g k).toSite ↔ k = true := by
  cases k <;> simp [StemOptions.Retained, site]

def possible (p : Position) (g : Group) (k : Bool) :=
  let q := site p g k
  grant p.root g && (StemOptions.pairRun q || StemOptions.upakaRun q)

-- connects: Panini.Whole.Descendant | Panini.Certified.StemOptions | possible_iff | Check the phak grant on the source and distinguish the obligatory and optional actions on that occurrence.
theorem possible_iff (p : Position) (g : Group) (k : Bool) :
    possible p g k = true ↔ Supported p.root g ∧ (joint p = false ∨ k = false) := by
  have listed : (site p g k).key ∈ StemOptions.upakadi := by
    change devanagari p.root ∈ _
    cases p.root <;> decide
  simp only [possible, Bool.and_eq_true, Bool.or_eq_true, phak_iff,
    StemOptions.exactPairs.iff_spec, StemOptions.exactUpaka.iff_spec,
    StemOptions.PairLoss, StemOptions.OptionalLoss, own_iff, pair_iff, listed,
    deleted, retained, Supported]
  cases joint p <;> cases k <;> simp [and_assoc]

def choices (p : Position) (g : Group) := [false,true].filter (possible p g)

theorem choices_iff (p : Position) (g : Group) (k : Bool) :
    k ∈ choices p g ↔ Supported p.root g ∧ (joint p = false ∨ k = false) := by
  rw [choices,List.mem_filter,possible_iff]
  have h : k ∈ [false,true] := by cases k <;> decide
  exact and_iff_right h

theorem viable (p : Position) (g : Group) (h : Supported p.root g) :
    choices p g = if joint p then [false] else [false,true] := by
  have f := (possible_iff p g false).mpr ⟨h,.inr rfl⟩
  cases hj : joint p with
  | false =>
    have t := (possible_iff p g true).mpr ⟨h,.inl hj⟩
    simp [choices,f,t]
  | true =>
    have t : possible p g true ≠ true := by simp [possible_iff,hj]
    simp [choices,f,Bool.eq_false_iff.mpr t]

theorem blocked (p : Position) (g : Group) (h : ¬ Supported p.root g) :
    choices p g = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro k
  simp [choices_iff,h]

/-! The joint analysis uses the two distinct head occurrences. -/

def joinable (a b : Group) (ca : Option Ca) :=
  a.frame.head != b.frame.head &&
    Coordination.coordinate
      ⟨⟨[⟨a.frame.head,a.frame.stem,some .nom⟩,⟨b.frame.head,b.frame.stem,some .nom⟩],ca⟩,
        .join .dvandva [a.frame.head,b.frame.head]⟩ && ca != some .samahara

def Mutual (a b : Group) (ca : Option Ca) :=
  a.frame.head ≠ b.frame.head ∧ ca = some .itaretara

theorem joinable_iff (a b : Group) (ca : Option Ca) :
    joinable a b ca = true ↔ Mutual a b ca := by
  simp only [joinable,Bool.and_eq_true,bne_iff_ne,Coordination.exactCoordination.iff_spec,
    Coordination.coordinateSpec,Coordination.Many,Coordination.Choice,Mutual]
  cases ca with
  | none => simp
  | some c => cases c <;> simp

/-! Use a single phonemic representation for inflection and designation.
The spellings below are proved against the shared phak renderer. -/

open B163 (Stem)
local instance : Coe Sound B163.Phone := ⟨B163.Phone.listed⟩

def phones (r : Founder) (keep : Bool) : Stem :=
  let pre : Stem := match r, keep with
    | .upaka, false => [Sound.u,Sound.p]
    | .upaka, true => [Sound.au,Sound.p]
    | .lamaka, false => [Sound.l,Sound.a,Sound.m]
    | .lamaka, true => [Sound.l,.aa,Sound.m]
  let ending : Stem := if keep then [.aa,Sound.y,Sound.a,Sound.n,Sound.a] else [Sound.a]
  pre ++ ([Sound.a,Sound.k] : Stem) ++ ending

def shape (r : Founder) (k : Bool) :=
  if k then B070.render (key r) .phak else key r

theorem spell_phones (r : Founder) (k : Bool) :
    Integration.Nasal.spell (phones r k) = shape r k := by
  cases r <;> cases k <;> rfl

def mark (s : Stem) := Technical.gradeRun (s.map PlaceNames.timed)

-- connects: Panini.Whole.PlaceNames | Panini.Certified.Technical | designation | Only a surviving phak yields the vṛddha first vowel in these two names.
theorem designation (r : Founder) (k : Bool) :
    Technical.gradeSpec ((phones r k).map PlaceNames.timed) ↔ k = true := by
  rw [← Technical.exactVrddha.iff_spec]
  cases r <;> cases k <;> decide

theorem mark_eq (r : Founder) (k : Bool) : mark (phones r k) = k := by
  have h : mark (phones r k) = true ↔ k = true :=
    (Technical.exactVrddha.iff_spec _).trans (designation r k)
  exact Bool.eq_iff_iff.mpr h

inductive Target where
  | single (r : Founder) (g : Group)
  | pair (a b : Group) (ca : Option Ca)

structure Input where
  target : Target
  cas : Case

def Domain (x : Input) := match x.target with
  | .single r g => Supported r g
  | .pair a b ca => Mutual a b ca ∧ Supported .upaka a ∧ Supported .lamaka b

structure Trace where
  firstKept : Bool
  secondKept : Option Bool
  vrddha : Bool
  deriving DecidableEq, Repr

def prepare (s : Stem) (k : Bool) (j : Option Bool) (c : Case) (n : Nat) :
    Trace × Nominal.Request :=
  (⟨k,j,mark s⟩,⟨Integration.Nasal.spell s,.masc,c,n⟩)

def produce (x : Input) : List (Trace × Nominal.Request) :=
  match x.target with
  | .single r g =>
    (choices (.free r) g).map fun k => prepare (phones r k) k none x.cas g.size
  | .pair a b ca =>
    if joinable a b ca then
      (choices .first a).flatMap fun k =>
        (choices .last b).map fun j =>
          prepare (phones .upaka k ++ phones .lamaka j) k (some j) x.cas (a.size + b.size)
    else []

/-- Independent evidence on the surviving stem, number, and designation. -/
def Formed (x : Input) (t : Trace) (m : Nominal.Request) :=
  Domain x ∧ match x.target with
  | .single r g =>
    (t = ⟨false,none,false⟩ ∧ m = ⟨key r,.masc,x.cas,g.size⟩) ∨
    (t = ⟨true,none,true⟩ ∧ m = ⟨B070.render (key r) .phak,.masc,x.cas,g.size⟩)
  | .pair a b _ =>
    t = ⟨false,some false,false⟩ ∧ m = ⟨"upakalamaka",.masc,x.cas,a.size + b.size⟩

theorem single_forms (r : Founder) (g : Group) (c : Case) (h : Supported r g) :
    produce ⟨.single r g,c⟩ =
      [(⟨false,none,false⟩,⟨key r,.masc,c,g.size⟩),
       (⟨true,none,true⟩,⟨B070.render (key r) .phak,.masc,c,g.size⟩)] := by
  simp [produce,viable (.free r) g h,joint,prepare,mark_eq,spell_phones,shape]

-- connects: Panini.Certified.Coordination | Panini.Certified.StemOptions | pair_form | The mutual reading forces two independent suffix losses before a single external inflection.
theorem pair_form (a b : Group) (ca : Option Ca) (c : Case)
    (h : Domain ⟨.pair a b ca,c⟩) :
    produce ⟨.pair a b ca,c⟩ =
      [(⟨false,some false,false⟩,⟨"upakalamaka",.masc,c,a.size + b.size⟩)] := by
  change Mutual a b ca ∧ Supported .upaka a ∧ Supported .lamaka b at h
  simp only [produce,(joinable_iff a b ca).mpr h.1, if_true, viable .first a h.2.1,
    viable .last b h.2.2,joint]
  rfl

theorem reject (x : Input) (h : ¬ Domain x) : produce x = [] := by
  rcases x with ⟨(_|⟨a,b,ca⟩),c⟩
  · rename_i r g
    simp [produce,blocked (.free r) g h]
  · change ¬ (Mutual a b ca ∧ Supported .upaka a ∧ Supported .lamaka b) at h
    by_cases j : Mutual a b ca
    · by_cases f : Supported .upaka a
      · have l : ¬ Supported .lamaka b := fun u => h ⟨j,f,u⟩
        simp [produce,blocked .last b l]
      · simp [produce,blocked .first a f]
    · simp [produce,joinable_iff,j]

theorem formed_iff (x : Input) (t : Trace) (m : Nominal.Request) :
    (t,m) ∈ produce x ↔ Formed x t m := by
  by_cases h : Domain x
  · rcases x with ⟨(⟨r,g⟩|⟨a,b,ca⟩),c⟩
    · rw [single_forms r g c h]
      simp [Formed,h]
    · rw [pair_form a b ca c h]
      simp [Formed,h]
  · simp [reject x h,Formed,h]

def formation : Pass Input Trace Nominal.Request where
  accepts := Domain
  allows := Formed
  run := produce
  checked := formed_iff
  progress x := by
    constructor
    · intro h
      rcases x with ⟨(⟨r,g⟩|⟨a,b,ca⟩),c⟩
      · exact ⟨_,_,h,.inl ⟨rfl,rfl⟩⟩
      · exact ⟨_,_,h,rfl,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

/-- In particular the effective stem is always admissible, including
the branches in which the phak segment has disappeared. -/
theorem nominal_site (x : Input) (t : Trace) (m : Nominal.Request) (h : Formed x t m) :
    (∃ b, Nominal.BaseOf m.stem b) ∧ 3 ≤ m.count := by
  rcases x with ⟨(⟨r,g⟩|⟨a,b,ca⟩),c⟩
  · rcases h with ⟨h,⟨_,rfl⟩|⟨_,rfl⟩⟩
    · refine ⟨?_,(show Supported r g from h).2.1⟩
      cases r
      · exact ⟨"upak",(Nominal.parse_iff ..).mp rfl⟩
      · exact ⟨"lamak",(Nominal.parse_iff ..).mp rfl⟩
    · refine ⟨?_,(show Supported r g from h).2.1⟩
      cases r
      · exact ⟨"aupakāyan",(Nominal.parse_iff ..).mp rfl⟩
      · exact ⟨"lāmakāyan",(Nominal.parse_iff ..).mp rfl⟩
  · rcases h with ⟨h,_,rfl⟩
    change Mutual a b ca ∧ Supported .upaka a ∧ Supported .lamaka b at h
    exact ⟨⟨"upakalamak",(Nominal.parse_iff ..).mp rfl⟩,
      Nat.le_trans h.2.1.2.1 (Nat.le_add_right _ _)⟩

theorem feeds : formation.Feeds (Nominal.grammar false) := by
  intro x t m h
  obtain ⟨hb,hc⟩ := nominal_site x t m h
  exact ⟨hb,show 0 < m.count by omega⟩

abbrev History := Trace × Nominal.Request × Nominal.History
def grammar : Pass Input History String := formation.chain (Nominal.grammar false) feeds

def Evidence (x : Input) (h : History) (w : String) :=
  Formed x h.1 h.2.1 ∧ Nominal.Licenses h.2.1 h.2.2 w

-- connects: Panini.Certified.StemOptions | Panini.Whole.Nominal | sound_complete | Each surviving stem and the count of its own referents feed the entire external case derivation.
theorem sound_complete (x : Input) (h : History) (w : String) :
    (h,w) ∈ grammar.run x ↔ Evidence x h w := grammar.checked x h w

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem continues {x : Input} {t : Trace} {m : Nominal.Request} (h : Formed x t m) :
    ∃ u w, ((t,m,u),w) ∈ grammar.run x :=
  formation.continues _ feeds ((formed_iff x t m).mpr h)

/-- Every admitted stem contributes exactly one history in a plural cell.
The grant and the two two-way probes are finite. There is one acyclic
chain into Nominal, with no restart after a loss. -/
theorem size_eq (x : Input) : (grammar.run x).length = (produce x).length := by
  let step := fun (tm : Trace × Nominal.Request) =>
    ((Nominal.grammar false).run tm.2).map fun uw => ((tm.1,tm.2,uw.1),uw.2)
  change ((produce x).flatMap step).length = _
  have each : ∀ tm ∈ produce x, (step tm).length = 1 := by
    rintro ⟨t,m⟩ hm
    obtain ⟨⟨b,hb⟩,hc⟩ := nominal_site x t m ((formed_iff x t m).mp hm)
    simp only [step,List.length_map,Nominal.multiplicity false m b .pl hb hc]
    simp
  generalize produce x = xs at each ⊢
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,each a (by simp),ih (by
      intro v hv
      exact each v (List.mem_cons_of_mem _ hv))]
    simp [Nat.add_comm]

theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  rw [size_eq]
  by_cases h : Domain x
  · rcases x with ⟨(⟨r,g⟩|⟨a,b,ca⟩),c⟩
    · rw [single_forms r g c h]
      simp
    · rw [pair_form a b ca c h]
      simp
  · simp [reject x h]

/-- Visible designation and spelling are recovered together. -/
def readings (x : Input) :=
  (grammar.run x).map fun hw => (hw.1.1.vrddha,hw.2)

theorem readings_eq (x : Input) :
    readings x = (produce x).flatMap fun tm =>
      (((Grammar.Paradigm.derive? tm.2.stem tm.2.gender tm.2.cas tm.2.count).getD []).map
        fun w => (tm.1.vrddha,w)) := by
  simp only [readings,grammar,Pass.chain,List.map_flatMap]
  apply congrArg (fun f : Trace × Nominal.Request → List (Bool × String) => (produce x).flatMap f)
  funext ⟨t,m⟩
  rw [← Nominal.agreement false m]
  simp [Pass.outputs,Function.comp_def]

private def up : Group := {frame := {stem := "upaka"},counted := 2,size := 4}
private def la : Group :=
  {frame := {stem := "lamaka",source := 3,head := 4,analysis := [3,4],governor := 4}
   counted := 4,size := 3}

private theorem up_ok : Supported .upaka up :=
  ⟨⟨rfl,⟨⟨[2],rfl,by decide⟩,by decide,rfl,rfl,rfl⟩,rfl⟩,by decide,rfl⟩

private theorem la_ok : Supported .lamaka la :=
  ⟨⟨rfl,⟨⟨[4],rfl,by decide⟩,by decide,rfl,rfl,rfl⟩,rfl⟩,by decide,rfl⟩

theorem genitives :
    readings ⟨.single .upaka up,.gen⟩ = [(false,"upakānām"),(true,"aupakāyanānām")] ∧
    readings ⟨.single .lamaka la,.gen⟩ = [(false,"lamakānām"),(true,"lāmakāyanānām")] ∧
    readings ⟨.pair up la (some .itaretara),.gen⟩ = [(false,"upakalamakānām")] := by
  have p : Domain ⟨.pair up la (some .itaretara),.gen⟩ :=
    ⟨⟨by decide,rfl⟩,up_ok,la_ok⟩
  simp only [readings_eq,single_forms _ _ _ up_ok,single_forms _ _ _ la_ok,
    pair_form _ _ _ _ p]
  decide

theorem controls :
    choices .first up = [false] ∧ choices .last la = [false] ∧
    grammar.run ⟨.pair up {la with size := 2} (some .itaretara),.gen⟩ = [] ∧
    grammar.run ⟨.pair up {la with counted := 2} (some .itaretara),.gen⟩ = [] ∧
    grammar.run ⟨.pair up la (some .samahara),.gen⟩ = [] ∧
    grammar.run ⟨.pair la up (some .itaretara),.gen⟩ = [] := by
  have no (x : Input) (h : ¬ Domain x) : grammar.run x = [] :=
    Classical.byContradiction fun hn => h ((progress _).mp hn)
  refine ⟨viable .first up up_ok,viable .last la la_ok,no _ ?_,no _ ?_,no _ ?_,no _ ?_⟩
  all_goals simp [Domain,Supported,Primary,Own,Mutual,up,la,key]

end Panini.Whole.PairLoss
