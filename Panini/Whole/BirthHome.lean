import Panini.Whole.Residence
import Panini.Whole.BirthPlace
import Panini.Certified.RegionalNames

/-!
# One place, one person, several possible affiliations

A locative can express presence (4.3.53). A nominative with a genitive
can express the person's present dwelling (89), ancestral home (90)
or object of service (95). We recover the readings separately from the
case, dependency and biography. Multiple readings can be true. They
never veto one another. Affix priority is internal to a single reading.

Kāśikā, Puṣpā on 4.3.89–95, including the reason for re-prescribing
aṇ in 93 on the overlap with Kacchādi, and the lists of 92–94.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
Nyāsa on 92 describes the mountain interpretation and the displacement
of 91 by 92. On 93 compare the earlier human vuñ in the overlap.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.92.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.93.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/

Scope is the derivation branch on normalized geographic lexemes and an
ordinary human referent, excluding the Sālva infantry distinction.
All readings cover Srughna, Mathurā, the two sample mountains and the
seven shared Kacchādi names. Ancestry additionally covers the complete
RegionalSense lists in 92–94. Only the two mountains and Śaṇḍikādi
admit a mountain analysis here. The spelling pairs below identify a
single lexeme across two alphabets. The input supplies the lexical and
dependency analysis, profile, location fact and independent relation
indices for checking prior uses. No general inference from spelling.

The locative takes its actual earlier proposals from Residence. We
specialize those proposals to the human place domain missing there.
A nominative starts with the 4.1.83 baseline. The comparison includes
4.2.134 and 4.3.91–94. Other geographic priors which would themselves
lose to 92–94 are omitted from the history. Assume no outside winner.
Devotion here is to a place, outside TransferName's material and
personal exceptions. No birth (4.3.25), actual student or royal transfer,
paraphrase, subsequent marker loss, phonology, accent or inflection.
-/

namespace Panini.Whole.BirthHome

open Panini.Certified
open RegionalSense
open RegionalDerivation (Entry Fresh prior fresh_iff)
open FeminineDerivations.Domain (Formation basic exactDefault)
open BirthPlace (prefer Wins prefer_iff productive_prefer)

inductive Reading where
  | there | dwelling | roots | service
  deriving DecidableEq

structure Input where
  stem : String
  kind : Entity := .otherPlace
  source : Nat := 1
  head : Nat := 2
  order : List Nat := [1,2]
  links : List (Nat × Nat) := [(1,2)]
  nominal : Bool := true
  role : OriginSense.Vibhakti := .nom
  owner : OriginSense.Vibhakti := .gen
  present : Bool := false
  person : Batch.B084.Profile := {}
  index : Reading → Nat := fun _ => 0
  entries : List Entry := []

def meaning : Reading → Meaning
  | .there => .presence
  | .dwelling => .residence
  | .roots => .ancestry
  | .service => .devotion

def site (x : Input) (r : Reading) : Site :=
  {stem := x.stem, kind := x.kind, source := x.source, head := x.head,
   order := x.order, links := x.links, nominal := x.nominal, role := x.role,
   owner := x.owner, sense := meaning r, target := .person, person := x.person}

def earlier (x : Input) : Residence.Input :=
  {site := site x .there, intended := x.index .there, entries := x.entries}

def shared : List (String × String) :=
  [("sindhu","sinDu"),("varṇu","varRu"),("gandhāra","ganDAra"),
   ("madhumat","maDumat"),("kamboja","kamboja"),("kaśmīra","kaSmIra"),
   ("sālva","sAlva")]

def mountains := ["hṛdgola","ṛkṣoda"]
def ordinary := ["srughna","mathurā"] ++ shared.map Prod.fst
def ancestral := shandika ++ sindhu ++ taxila ++ ["tūdī","śalātura","varmatī","kūcavāra"]

def Scope (x : Input) (r : Reading) :=
  (x.kind = .otherPlace ∧ (x.stem ∈ ordinary ∨ r = .roots ∧ x.stem ∈ ancestral)) ∨
  (x.kind = .mountain ∧ (x.stem ∈ mountains ∨ r = .roots ∧ x.stem ∈ shandika))

def scopedPlace (x : Input) (r : Reading) :=
  (x.kind == .otherPlace && (ordinary.contains x.stem || r == .roots && ancestral.contains x.stem)) ||
  (x.kind == .mountain && (mountains.contains x.stem || r == .roots && shandika.contains x.stem))

theorem scope_iff (x : Input) (r : Reading) : scopedPlace x r ↔ Scope x r := by
  simp only [scopedPlace, Scope, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem]

def meaningNumber : Reading → Nat
  | .there => 43053
  | .dwelling => 43089
  | .roots => 43090
  | .service => 43095

/-- Baseline before the actual exceptions at the same slot are compared. -/
def first (x : Input) (r : Reading) : Formation :=
  ⟨⟨meaningNumber r, ⟨x.source,x.stem,.stem,x.index r⟩,
     [⟨x.head,"jana",.stem,x.index r⟩]⟩,[],x.source,x.stem,"aṇ"⟩

theorem first_iff (x : Input) (r : Reading) : basic (first x r) ↔ x.head ≠ x.source := by
  have bounds : 41083 < meaningNumber r ∧ meaningNumber r < 44002 := by
    cases r <;> decide
  simp [exactDefault.iff_spec, first, FeminineDerivations.Domain.basicSpec, bounds.1,
    bounds.2, FeminineDerivations.Domain.Related, Feminines.Nominal]

def Evidence (x : Input) : Reading → Prop
  | .there => x.present = true ∧ Residence.Admitted (earlier x)
  | .dwelling => RegionalSense.Residence (site x .dwelling)
  | .roots => Origin (site x .roots)
  | .service => Devotion (site x .service)

def Admits (x : Input) (r : Reading) :=
  Scope x r ∧ Fresh (x.index r) x.entries ∧ Evidence x r

def witnessed (x : Input) : Reading → Bool
  | .there => x.present
  | .dwelling => residence (site x .dwelling)
  | .roots => origin (site x .roots)
  | .service => devotion (site x .service)

private theorem distinct (x : Input) (r : Reading) (ev : Evidence x r) :
    x.head ≠ x.source := by
  cases r with
  | there => exact Ne.symm (Residence.carries _ ev.2.1).2.2.1
  | dwelling => exact Ne.symm ev.1.1.1.2.1
  | roots => exact Ne.symm ev.1.1.1.2.1
  | service => exact Ne.symm ev.1.1.2.1

def eligible (x : Input) (r : Reading) :=
  scopedPlace x r && !prior (x.index r) x.entries && witnessed x r

def seeds (x : Input) (r : Reading) : List Mark :=
  if eligible x r then
    if r == .there then (Residence.resolve (earlier x)).map fun p => p.2.2
    else if basic (first x r) then [.«aṇ»] else []
  else []

def Seed (x : Input) (r : Reading) (m : Mark) :=
  Admits x r ∧
    if r = .there then ∃ rule, Residence.Unbeaten (earlier x) (rule,m)
    else m = .«aṇ»

private theorem fresh (i : Nat) (es : List Entry) : prior i es = false ↔ Fresh i es := by
  simpa only [Bool.not_eq_true'] using fresh_iff i es

private theorem earlier_iff (x : Input) (m : Mark) :
    m ∈ (Residence.resolve (earlier x)).map (fun p => p.2.2) ↔
      Residence.Admitted (earlier x) ∧ ∃ rule, Residence.Unbeaten (earlier x) (rule,m) := by
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨r,s,a⟩,h,rfl⟩
    obtain ⟨ad,_,grant⟩ := (Residence.resolve_iff _ _ _).mp h
    exact ⟨ad,r,grant⟩
  · rintro ⟨ad,r,grant⟩
    exact ⟨(r,(earlier x).site,m),(Residence.resolve_iff _ _ _).mpr ⟨ad,rfl,grant⟩,rfl⟩

theorem seeds_iff (x : Input) (r : Reading) (m : Mark) :
    m ∈ seeds x r ↔ Seed x r m := by
  by_cases hr : r = .there
  · subst r
    simp [seeds, eligible, scope_iff, fresh, witnessed, earlier_iff, Seed,
      Admits, Evidence, and_assoc]
  · have test : eligible x r = true ↔ Admits x r := by
      cases r <;> simp [eligible, scope_iff, fresh, witnessed, Admits, Evidence,
        exactResidence.iff_spec, exactHomeland.iff_spec, exactDevotion.iff_spec, and_assoc] at hr ⊢
    by_cases h : Admits x r
    · simp [seeds, test, h, hr, first_iff, distinct x r h.2.2, Seed]
    · simp [seeds, test, h, hr, Seed]

theorem seeded (x : Input) (r : Reading) : Admits x r ↔ ∃ m, Seed x r m := by
  constructor
  · intro h
    by_cases hr : r = .there
    · subst r
      obtain ⟨⟨rule,m⟩,hp⟩ := Residence.survives (earlier x) h.2.2.2.1
      exact ⟨m,h,if_pos rfl ▸ ⟨rule,hp⟩⟩
    · exact ⟨.«aṇ»,h,by simp [hr]⟩
  · rintro ⟨m,h⟩
    exact h.1

structure Draft where
  reading : Reading
  support : Site
  old : Mark

def readings : List Reading := [.there,.dwelling,.roots,.service]

theorem listed (r : Reading) : r ∈ readings := by cases r <;> decide

def prepare : Pass Input Reading Draft where
  accepts x := ∃ r, Admits x r
  allows x r d := ∃ m, Seed x r m ∧ d = ⟨r,site x r,m⟩
  run x := readings.flatMap fun r =>
    (seeds x r).map fun m => (r,⟨r,site x r,m⟩)
  checked := by
    intro x r d
    simp only [List.mem_flatMap, listed, true_and, List.mem_map, Prod.mk.injEq, seeds_iff]
    constructor
    · rintro ⟨t,m,h,rfl,rfl⟩
      exact ⟨m,h,rfl⟩
    · rintro ⟨m,h,rfl⟩
      exact ⟨r,m,h,rfl,rfl⟩
  progress := by
    intro x
    constructor
    · rintro ⟨r,h⟩
      obtain ⟨m,p⟩ := (seeded _ _).mp h
      exact ⟨r,_,m,p,rfl⟩
    · rintro ⟨r,_,m,h,_⟩
      exact ⟨r,h.1⟩

/-! RegionalNames works in SLP1. The edge, grammatical roles and order
are copied unchanged. The lexical correspondence grants no affix itself. -/

def humanPlace : RegionalNames.Facts := {locality := .other, target := .person}

def regional (s : Site) (key : String) : RegionalNames.Query :=
  ⟨{frame s s.role with stem := key},humanPlace,s.source,key,.grant "vuñ"⟩

def personalGrant (s : Site) :=
  shared.any fun p => s.stem == p.1 &&
    RegionalNames.choose RegionalNames.people (regional s p.2)

def Personal (s : Site) :=
  OriginSense.Supported (frame s s.role) ∧ s.stem ∈ shared.map Prod.fst

private theorem in_group (p : String × String) (h : p ∈ shared) :
    RegionalNames.Regional p.2 humanPlace := by
  simp [shared] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [RegionalNames.Regional, RegionalNames.Place, humanPlace]

private theorem regional_iff (s : Site) (key : String) :
    RegionalNames.choose RegionalNames.people (regional s key) ↔
      OriginSense.Supported (frame s s.role) ∧ RegionalNames.Regional key humanPlace := by
  rw [RegionalNames.exactPeople.iff_spec]
  have ok : OriginSense.Residual (regional s key).frame ↔
      OriginSense.Supported (frame s s.role) :=
    ⟨fun h => h.1, fun h => ⟨h,.further s.role,rfl,by simp [regional,frame,OriginSense.environment]⟩⟩
  simp only [RegionalNames.Accepts, RegionalNames.Law, ok]
  simp [regional, frame, RegionalNames.Personal, RegionalNames.Human, humanPlace]

theorem personal_iff (s : Site) : personalGrant s ↔ Personal s := by
  simp only [personalGrant, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    regional_iff, Personal, List.mem_map]
  constructor
  · rintro ⟨p,hp,e,h,_⟩
    exact ⟨h,p,hp,e.symm⟩
  · rintro ⟨h,p,hp,e⟩
    exact ⟨p,hp,e.symm,h,in_group p hp⟩

def Arms (s : Site) := Origin s ∧ s.kind = .mountain ∧ s.person.livesByArms = true

theorem arms_iff (s : Site) : warriors (attempt s .cha) ↔ Arms s := by
  simp [exactWarriors.iff_spec, Warriors, Offer, attempt, attach, Arms]

def specialMarks : List Mark := [.«ñya»,.«aṇ»,.«añ»,.«ḍhak»,.«chaṇ»,.«ḍhañ»,.yak]

def names (s : Site) := specialMarks.filter fun m =>
  let q := attempt s m
  shandikaMark q || twoCountries q || four q

/-- Independent spelling, geography and affiliation conditions. Quantifying
over all marks allows inversion even for marks outside the search menu. -/
def Pairing (k : String) (m : Mark) :=
  (k ∈ shandika ∧ m = .«ñya») ∨
  (k ∈ sindhu ∧ m = .«aṇ») ∨
  (k ∈ taxila ∧ m = .«añ») ∨
  (k = "tūdī" ∧ m = .«ḍhak») ∨
  (k = "śalātura" ∧ m = .«chaṇ») ∨
  (k = "varmatī" ∧ m = .«ḍhañ») ∨
  (k = "kūcavāra" ∧ m = .yak)

def Named (s : Site) (m : Mark) := Origin s ∧ Pairing s.stem m

theorem names_iff (s : Site) (m : Mark) : m ∈ names s ↔ Named s m := by
  have cover (h : Pairing s.stem m) : m ∈ specialMarks := by
    rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  simp only [names,List.mem_filter,Bool.or_eq_true,exactShandika.iff_spec,
    exactCountries.iff_spec,exactFour.iff_spec]
  simp only [Shandika, TwoCountries, Four, Offer, Retain, attempt, attach,
    Action.attach.injEq, reduceCtorEq, false_or, true_and, ← and_or_left, or_assoc]
  exact ⟨fun h => h.2,fun h => ⟨cover h.2,h⟩⟩

/-- Every lexical exception is compared against the whole set of earlier
offers. One positive named grant suffices to remove a lower proposal. -/
def Effective (s : Site) (p : Mark) :=
  Wins (Named s) (Wins (fun m => Arms s ∧ m = .cha)
    (Wins (fun m => Personal s ∧ m = .«vuñ») (fun m => m = p)))

def choices (s : Site) (p : Mark) :=
  prefer (names s)
    (prefer (RegionalDerivation.branch (warriors (attempt s .cha)) .cha)
      (prefer (RegionalDerivation.branch (personalGrant s) .«vuñ») [p]))

theorem choices_iff (s : Site) (p m : Mark) : m ∈ choices s p ↔ Effective s p m := by
  apply prefer_iff (names_iff s)
  apply prefer_iff
  · intro a
    rw [RegionalDerivation.branch_iff, arms_iff]
  · apply prefer_iff
    · intro a
      rw [RegionalDerivation.branch_iff, personal_iff]
    · simp

theorem inhabited (s : Site) (p : Mark) : ∃ m, Effective s p m := by
  have nonempty : choices s p ≠ [] :=
    productive_prefer _ _ (productive_prefer _ _ (productive_prefer _ _ (by simp)))
  obtain ⟨m,h⟩ := List.exists_mem_of_ne_nil _ nonempty
  exact ⟨m,(choices_iff _ _ _).mp h⟩

abbrev Answer := Reading × Action

def finish : Pass Draft Mark Answer where
  accepts d := Residence.Ready d.support
  allows d m a := Residence.Ready d.support ∧ Effective d.support d.old m ∧
    a = (d.reading,attach d.support m)
  run d := if Residence.ready d.support then
    (choices d.support d.old).map fun m => (m,(d.reading,attach d.support m))
    else []
  checked := by
    intro d m a
    by_cases h : Residence.Ready d.support <;>
      simp [choices_iff,Residence.ready_iff,h,eq_comm (a := a)]
    constructor
    · rintro ⟨_,g,rfl,e⟩
      exact ⟨g,e⟩
    · rintro ⟨g,e⟩
      exact ⟨m,g,rfl,e⟩
  progress := by
    intro d
    obtain ⟨m,h⟩ := inhabited d.support d.old
    exact ⟨fun ok => ⟨m,_,ok,h,rfl⟩, fun ⟨_,_,ok,_⟩ => ok⟩

theorem supported (x : Input) (r : Reading) (h : Admits x r) : Residence.Ready (site x r) := by
  have ev := h.2.2
  have sound : ∀ {s : Site} {c m}, InSense c m s → Residence.Ready s :=
    fun ⟨h₀,h₁,_⟩ => ⟨h₁,h₀⟩
  cases r with
  | there => exact Residence.carries _ ev.2.1
  | dwelling => exact sound ev.1.1
  | roots => exact sound ev.1.1
  | service => exact sound ev.1

theorem feeds : prepare.Feeds finish := by
  rintro x r d ⟨p,h,rfl⟩
  exact supported x r h.1

def pipeline := prepare.chain finish feeds
def derive (x : Input) := pipeline.outputs x

theorem trace_iff (x : Input) (r : Reading) (p m : Mark) (a : Answer) :
    ((r,⟨r,site x r,p⟩,m),a) ∈ pipeline.run x ↔
      Seed x r p ∧ Effective (site x r) p m ∧ a = (r,attach (site x r) m) := by
  rw [pipeline.checked]
  change (∃ n, Seed x r n ∧ Draft.mk r (site x r) p = ⟨r,site x r,n⟩) ∧ _ ↔ _
  constructor
  · rintro ⟨⟨n,h,e⟩,_,g,v⟩
    cases e
    exact ⟨h,g,v⟩
  · rintro ⟨h,g,v⟩
    exact ⟨⟨p,h,rfl⟩,supported x r h.1,g,v⟩

def Licensed (x : Input) (a : Answer) :=
  ∃ p m, Seed x a.1 p ∧ Effective (site x a.1) p m ∧ a.2 = attach (site x a.1) m

-- connects: Panini.Whole.Residence | Panini.Certified.RegionalSense | complete | Recover each case-compatible reading, carry the inherited proposal and apply only that reading's overrides.
theorem complete (x : Input) (a : Answer) : a ∈ derive x ↔ Licensed x a := by
  rw [derive,Pass.realizes]
  change (∃ t : Reading × Draft × Mark,
    prepare.allows x t.1 t.2.1 ∧ finish.allows t.2.1 t.2.2 a) ↔ _
  constructor
  · rintro ⟨⟨r,d,m⟩,⟨p,h,e⟩,_,g,ha⟩
    change d = ⟨r,site x r,p⟩ at e
    subst d
    subst a
    exact ⟨p,m,h,g,rfl⟩
  · rintro ⟨p,m,h,g,e⟩
    exact ⟨(a.1,⟨a.1,site x a.1,p⟩,m),⟨p,h,rfl⟩,supported x a.1 h.1,g,Prod.ext rfl e⟩

theorem progress (x : Input) : derive x ≠ [] ↔ ∃ r, Admits x r := by
  simpa [derive,Pass.outputs] using (pipeline.productive x).symm

/-- Stronger than global progress. In an ambiguous nominative each
independently supported reading survives with its own attachment. -/
theorem reading_iff (x : Input) (r : Reading) :
    (∃ a, (r,a) ∈ derive x) ↔ Admits x r := by
  simp only [complete, Licensed]
  constructor
  · rintro ⟨a,p,m,h,_⟩
    exact h.1
  · intro h
    obtain ⟨p,hp⟩ := (seeded _ _).mp h
    obtain ⟨m,hm⟩ := inhabited (site x r) p
    exact ⟨_,p,m,hp,hm,rfl⟩

/-- Ancestral Sindhu and its six shared companions displace exactly
the personal vuñ that dwelling and service still inherit. -/
theorem shared_person (s : Site) (word : s.stem ∈ shared.map Prod.fst)
    (ok : OriginSense.Supported (frame s s.role)) (p m : Mark)
    (outside : ¬ Origin s) : Effective s p m ↔ m = .«vuñ» := by
  have granted : Personal s := ⟨ok,word⟩
  simp [Effective, Wins, Arms, Named, outside, granted]

private theorem pairing_sindhu (k : String) (h : k ∈ shared.map Prod.fst) (m : Mark) :
    Pairing k m ↔ m = .«aṇ» := by
  simp [shared] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Pairing, sindhu, taxila, shandika]

-- connects: Panini.Certified.RegionalNames | Panini.Certified.RegionalSense | ancestral_override | The actual 4.2.134 human vuñ trial succeeds but 4.3.93 forces aṇ for each shared ancestral place.
theorem ancestral_override (s : Site) (h : Origin s) (word : s.stem ∈ shared.map Prod.fst)
    (p m : Mark) : personalGrant s ∧ (m ∈ choices s p ↔ m = .«aṇ») := by
  refine ⟨(personal_iff s).mpr ⟨h.1.1.1,word⟩,?_⟩
  simp [choices_iff, Effective, Wins, Named, h, pairing_sindhu s.stem word]

def sharedMark : Reading → Mark
  | .roots => .«aṇ»
  | _ => .«vuñ»

theorem shared_effect (x : Input) (r : Reading) (w : x.stem ∈ shared.map Prod.fst)
    (h : Admits x r) (p m : Mark) :
    Effective (site x r) p m ↔ m = sharedMark r := by
  by_cases root : r = .roots
  · subst r
    rw [← choices_iff]
    exact (ancestral_override _ h.2.2 w p m).2
  have no : ¬ Origin (site x r) := by
    intro ancestry
    have bad : meaning r = .ancestry := ancestry.1.1.2.2.2
    cases r <;> simp [meaning] at root bad
  have same : sharedMark r = .«vuñ» := by cases r <;> first | rfl | contradiction
  rw [same]
  exact shared_person _ w (supported x r h).2 p m no

-- connects: Panini.Whole.Residence | Panini.Certified.RegionalNames | shared_exact | On the seven shared places, earlier locative presence and present dwelling or service yield vuñ, ancestral affiliation alone yields aṇ.
theorem shared_exact (x : Input) (r : Reading) (w : x.stem ∈ shared.map Prod.fst)
    (a : Action) : (r,a) ∈ derive x ↔
    Admits x r ∧ a = attach (site x r) (sharedMark r) := by
  rw [complete]
  change (∃ p m, Seed x r p ∧ Effective (site x r) p m ∧ a = attach (site x r) m) ↔ _
  constructor
  · rintro ⟨p,m,h,g,e⟩
    rw [(shared_effect x r w h.1 p m).mp g] at e
    exact ⟨h.1,e⟩
  · rintro ⟨h,e⟩
    obtain ⟨p,hp⟩ := (seeded x r).mp h
    exact ⟨p,sharedMark r,hp,(shared_effect x r w h p _).mpr rfl,e⟩

/-! The lexical classes are disjoint in this recension. Thus there is
at most one continuation per inherited history. -/

private theorem unique_pair (k : String) (a b : Mark) (ha : Pairing k a) (hb : Pairing k b) :
    a = b := by
  by_cases fourKeys : k ∈ ["tūdī","śalātura","varmatī","kūcavāra"]
  · simp at fourKeys
    rcases fourKeys with rfl | rfl | rfl | rfl <;>
      simp [Pairing,shandika,sindhu,taxila] at ha hb <;> exact ha.trans hb.symm
  have st : ∀ s ∈ shandika, s ∉ sindhu ∧ s ∉ taxila := by decide
  have dt : ∀ s ∈ sindhu, s ∉ taxila := by decide
  simp at fourKeys
  obtain ⟨u,v,w,y⟩ := fourKeys
  simp only [Pairing,u,v,w,y,false_and,or_false] at ha hb
  rcases ha with ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩
  · simp [h,(st k h).1,(st k h).2] at hb
    exact hb.symm
  · have out : k ∉ shandika := fun t => (st k t).1 h
    simp [out,h,dt k h] at hb
    exact hb.symm
  · have out : k ∉ shandika := fun t => (st k t).2 h
    have out' : k ∉ sindhu := fun t => dt k t h
    simp [out,out',h] at hb
    exact hb.symm

theorem named_bound (s : Site) : (names s).length ≤ 1 := by
  have nd : (names s).Nodup :=
    List.Nodup.sublist List.filter_sublist (show specialMarks.Nodup by decide)
  cases e : names s with
  | nil => simp
  | cons a xs =>
    cases xs with
    | nil => simp
    | cons b ys =>
      have h := (names_iff s a).mp (by simp [e])
      have j := (names_iff s b).mp (by simp [e])
      have eq := unique_pair _ _ _ h.2 j.2
      rw [e] at nd
      exact ((List.nodup_cons.mp nd).1 (by simp [eq])).elim

private theorem prefer_bound {xs ys : List Mark}
    (hx : xs.length ≤ 1) (hy : ys.length ≤ 1) : (prefer xs ys).length ≤ 1 := by
  unfold prefer
  split <;> assumption

theorem one_per_history (s : Site) (p : Mark) : (choices s p).length = 1 := by
  have one (b : Bool) (m : Mark) : (RegionalDerivation.branch b m).length ≤ 1 := by
    cases b <;> simp [RegionalDerivation.branch]
  have hi : (choices s p).length ≤ 1 :=
    prefer_bound (named_bound s) (prefer_bound (one _ _) (prefer_bound (one _ _) (by simp)))
  have lo : 0 < (choices s p).length :=
    List.length_pos_iff.mpr (productive_prefer _ _ (productive_prefer _ _
      (productive_prefer _ _ (by simp))))
  omega

theorem seed_bound (x : Input) : (prepare.outputs x).length ≤ 38 := by
  have earlierBound : (seeds x .there).length ≤ 35 := by
    by_cases h : eligible x .there
    · simpa [seeds,h] using Residence.first_bound (earlier x)
    · simp [seeds,h]
  have rest (r : Reading) (hr : r ≠ .there) : (seeds x r).length ≤ 1 := by
    by_cases e : eligible x r <;> by_cases h : basic (first x r) <;> simp [seeds,hr,e,h]
  have h₁ := rest .dwelling (by decide)
  have h₂ := rest .roots (by decide)
  have h₃ := rest .service (by decide)
  simp only [Pass.outputs, prepare, readings, List.length_map, List.flatMap_cons, List.flatMap_nil,
    List.length_append, List.length_nil]
  omega

/-- Four fixed trials, one bounded Residence search, and at most three
nominative seeds. All data scans traverse finite lists. No recursion
on derived forms. This bound counts histories even if actions coincide. -/
theorem bound (x : Input) : (derive x).length ≤ 38 := by
  have step (d : Draft) : (finish.outputs d).length ≤ 1 := by
    cases h : Residence.ready d.support <;> simp [finish, Pass.outputs,h,one_per_history]
  have each (ds : List Draft) : (ds.flatMap finish.outputs).length ≤ ds.length := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have := step d
      omega
  rw [derive, pipeline, Pass.outputs_chain]
  exact Nat.le_trans (each _) (seed_bound x)

/-! All comparisons below start with a single place and one linked
person. The same evidence is retained when only the case changes. -/

private def combined : Input :=
  {stem := "sindhu", present := true,
   person := {current := ["sindhu"], ancestral := ["sindhu"], devotion := ["sindhu"]}}

theorem all_three : derive combined =
    [(.dwelling,.attach 1 "sindhu" .«vuñ»),(.roots,.attach 1 "sindhu" .«aṇ»),
     (.service,.attach 1 "sindhu" .«vuñ»)] := by rfl

theorem case_switch : derive {combined with role := .loc} =
    [(.there,.attach 1 "sindhu" .«vuñ»)] := by rfl

example : derive {combined with owner := .dat} = [] := by rfl
example : derive {combined with links := [(2,1)]} = [] := by rfl
example : derive {combined with role := .loc, present := false} = [] := by rfl
example : derive {combined with person := {current := ["mathurā"]}} = [] := by rfl

example : derive {combined with
    index := fun r => if r == .roots then 1 else 2,
    entries := [(1,⟨2,35⟩)]} =
    [(.dwelling,.attach 1 "sindhu" .«vuñ»),(.service,.attach 1 "sindhu" .«vuñ»)] := by rfl

private def homelandOf (w : String) (k : Entity := .otherPlace) (arms : Bool := false) : Input :=
  {stem := w, kind := k, person := {ancestral := [w], livesByArms := arms}}

theorem mountain_cases :
    derive (homelandOf "hṛdgola" .mountain true) = [(.roots,.attach 1 "hṛdgola" .cha)] ∧
    derive (homelandOf "hṛdgola" .mountain false) = [(.roots,.attach 1 "hṛdgola" .«aṇ»)] ∧
    derive (homelandOf "śaṇḍika" .mountain true) = [(.roots,.attach 1 "śaṇḍika" .«ñya»)] := by
  exact ⟨rfl,rfl,rfl⟩

example : derive (homelandOf "takṣaśilā") = [(.roots,.attach 1 "takṣaśilā" .«añ»)] := by rfl
example : derive (homelandOf "tūdī") = [(.roots,.attach 1 "tūdī" .«ḍhak»)] := by rfl
example : derive (homelandOf "śalātura") = [(.roots,.attach 1 "śalātura" .«chaṇ»)] := by rfl
example : derive (homelandOf "varmatī") = [(.roots,.attach 1 "varmatī" .«ḍhañ»)] := by rfl
example : derive (homelandOf "kūcavāra") = [(.roots,.attach 1 "kūcavāra" .yak)] := by rfl
example : derive (homelandOf "tūdī" .person) = [] := by rfl
example : derive {combined with stem := "srughna",person := {devotion := ["srughna"]}} =
    [(.service,.attach 1 "srughna" .«aṇ»)] := by rfl

end Panini.Whole.BirthHome
