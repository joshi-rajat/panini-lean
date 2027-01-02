import Panini.Certified.FinalAccent
import Panini.Certified.Consonants

/-!
# Which compound accent proposals can be heard in a connected vowel window?

This is a projection of the proposals in 6.2.110, 117–120, 122,
128–131, 134–138, 146 and 148–152. As in Certified.FinalAccent,
the two analyzed members, including their vowel slots, are given.
We follow the Kāśikā readings there. In particular the independent
prior treatment when one declines 110 is part of the input. The
two-way restriction of 148 filters the name prescription of 146
alone. It cannot withdraw an independent ground such as 149.
The other proposals are compared before general arbitration. An empty
answer means no proposal in this fragment. No default accent, kap,
ku priority or resolution against 6.2.48 is inferred here.

Each surviving candidate is projected through the *whole* window
of 8.4.66–67, using original neighbors even across the inner boundary.
The outer neighbors are the closest primary pitches in the same
saṃhitā domain, absent at a break. This projection assumes stable
vowel slots and no intervening change of primary pitch. It predicts
the tone at each nucleus before further recitation adjustments.
It does not derive the segments or resolve which candidate wins
outside this fragment. As in Certified.Consonants, a dummy short a
represents the segment and quantity irrelevant to those two rules.

Local readings and contrasts are from the corresponding entries of
Certified.FinalAccent and Certified.Consonants, following Puṣpā.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
-/

namespace Panini.Whole.FinalToneChoice

open Certified
open FinalAccent
open Batch.B200 (School Nucleus Accent)

abbrev Track := List Pitch

/-! ## Grounds sharing a contour -/

def suInitial (q : Query) :=
  run .rightFirst manAs q ||
  run .rightFirst (after "su" ["kratu","dṛśīka","pratīka","pratūrti","havya","bhaga"]) q ||
  run .rightFirst two q ||
  run .rightFirst strength q

def Su (b : Frame) :=
  b.kind = .bahuvrihi ∧ b.left.key = "su" ∧
    ((((∃ x, b.right.key.toList = x ++ ['m','a','n']) ∨
       (∃ x, b.right.key.toList = x ++ ['a','s'])) ∧
       b.right.key ≠ "loman" ∧ b.right.key ≠ "uṣas") ∨
     (b.right.key = "kratu" ∨ b.right.key = "dṛśīka" ∨ b.right.key = "pratīka" ∨
      b.right.key = "pratūrti" ∨ b.right.key = "havya" ∨ b.right.key = "bhaga") ∨
     (b.vedic = true ∧ ((b.right.first.lexical = .high ∧ b.right.all.length = 2) ∨
                        b.right.key = "vīra" ∨ b.right.key = "vīrya")))

theorem su_iff (q : Query) : suInitial q = true ↔ Assign .rightFirst Su q := by
  simp only [suInitial,Bool.or_eq_true,exactManAs.iff_spec,exactKratu.iff_spec,
    exactTwo.iff_spec,exactStrength.iff_spec,Assign,Su,← or_and_right]
  constructor
  · rintro ⟨(((⟨k,l,h⟩|⟨k,l,h⟩)|⟨v,k,l,h⟩)|⟨v,k,l,h⟩),p⟩
    · exact ⟨⟨k,l,.inl h⟩,p⟩
    · exact ⟨⟨k,l,.inr (.inl h)⟩,p⟩
    · exact ⟨⟨k,l,.inr (.inr ⟨v,.inl h⟩)⟩,p⟩
    · exact ⟨⟨k,l,.inr (.inr ⟨v,.inr h⟩)⟩,p⟩
  · rintro ⟨⟨k,l,h|h|⟨v,h|h⟩⟩,p⟩
    · exact ⟨.inl (.inl (.inl ⟨k,l,h⟩)),p⟩
    · exact ⟨.inl (.inl (.inr ⟨k,l,h⟩)),p⟩
    · exact ⟨.inl (.inr ⟨v,k,l,h⟩),p⟩
    · exact ⟨.inr ⟨v,k,l,h⟩,p⟩

def nominalInitial (q : Query) :=
  run .rightFirst measured q ||
  run .rightFirst blend q ||
  run .rightFirst places q ||
  run .rightFirst kingdom q ||
  run .rightFirst classDerived q ||
  run .rightFirst (genitive ["cūrṇa","karipa","kariva","śākina","śākaṭa","drākṣā",
    "tūsta","kundama","dalapa","camasī","cakkana","caula"]) q ||
  run .rightFirst six q ||
  run .rightFirst stand q

def Nominal (b : Frame) :=
  (b.kind = .tatpurusa ∧
    (b.right.key = "kaṃsa" ∨ b.right.key = "mantha" ∨ b.right.key = "śūrpa" ∨
     b.right.key = "pāyya" ∨ b.right.key = "kāṇḍa") ∧ b.dvigu = true) ∨
  (b.kind = .tatpurusa ∧
    (b.right.key = "palala" ∨ b.right.key = "sūpa" ∨ b.right.key = "śāka") ∧
    b.mixture = true) ∨
  (b.kind = .tatpurusa ∧
    (b.right.key = "kūla" ∨ b.right.key = "sūda" ∨ b.right.key = "sthala" ∨
     b.right.key = "sthalī" ∨ b.right.key = "karṣa") ∧ b.named = true) ∨
  (b.kind = .tatpurusa ∧ b.karmadharaya = false ∧ b.right.key = "rājya") ∨
  Vargya b ∨
  (InanimateGenitive b ∧
    (b.right.key = "cūrṇa" ∨ b.right.key = "karipa" ∨ b.right.key = "kariva" ∨
     b.right.key = "śākina" ∨ b.right.key = "śākaṭa" ∨ b.right.key = "drākṣā" ∨
     b.right.key = "tūsta" ∨ b.right.key = "kundama" ∨ b.right.key = "dalapa" ∨
     b.right.key = "camasī" ∨ b.right.key = "cakkana" ∨ b.right.key = "caula" ∨
     b.right.key = "kāṇḍa" ∨ b.right.key = "cīra" ∨ b.right.key = "palala" ∨
     b.right.key = "sūpa" ∨ b.right.key = "śāka" ∨ b.right.key = "kūla")) ∨
  (b.kind = .tatpurusa ∧ b.right.key = "kuṇḍa" ∧ b.rightSense = .grove)

theorem nominal_iff (q : Query) : nominalInitial q = true ↔ Assign .rightFirst Nominal q := by
  simp only [nominalInitial,Bool.or_eq_true,exactDvigu.iff_spec,exactBlend.iff_spec,
    exactPlaces.iff_spec,exactKingdom.iff_spec,exactVargya.iff_spec,
    exactPowder.iff_spec,exactSix.iff_spec,exactGrove.iff_spec,Assign,Nominal,
    ← or_and_right,← or_assoc]
  rw [or_assoc (c := InanimateGenitive _ ∧ _),← and_or_left (a := InanimateGenitive q.b)]
  simp only [or_assoc]

def retained (q : Query) :=
  run .natural synonym q || run .natural white q

def Retain (b : Frame) :=
  (b.kind = .tatpurusa ∧ b.rightSense = .bhagala) ∨
  (b.kind = .bahuvrihi ∧ b.left.key = "śiti" ∧ b.right.key ≠ "bhasad" ∧
    b.right.all.length ≤ 2 ∧ ∀ w ∈ b.otherStems, w.all.length ≤ 2)

theorem retained_iff (q : Query) : retained q = true ↔ Assign .natural Retain q := by
  simp only [retained,Bool.or_eq_true,exactBhagala.iff_spec,exactWhite.iff_spec,
    Assign,Retain,or_and_right]

/-- The additional screen is needed only in a kāraka reading. -/
def byName (q : Query) :=
  if q.b.karaka.isSome then run .rightLast restrictedName q
  else run .rightLast namedKta q

theorem name_iff (q : Query) : byName q = true ↔ Assign .rightLast NameReading q := by
  cases h : q.b.karaka <;>
    simp [byName,h,exactNames.iff_spec,exactBlessing.iff_spec,Assign,NameReading]

def atEnd (q : Query) :=
  byName q || run .rightLast acting q || run .rightLast actionOrObject q ||
    run .rightLast otherParticipants q || run .rightLast merit q

def Last (b : Frame) :=
  NameReading b ∨
  (b.kind = .tatpurusa ∧ b.sourceCase = .instrumental ∧ b.karaka = some .agent ∧
    b.agentState = true ∧ b.rightAffix = some .kta) ∨
  (Participant b ∧ b.rightAffix = some .ana ∧
    (b.rightFunction = .action ∨ b.rightFunction = .object)) ∨
  NamedOrAffixed b ∨
  (b.kind = .tatpurusa ∧ b.sourceCase = .locative ∧ b.right.key = "puṇya")

theorem end_iff (q : Query) : atEnd q = true ↔ Assign .rightLast Last q := by
  simp only [atEnd,Bool.or_eq_true,name_iff,exactActor.iff_spec,exactAna.iff_spec,
    exactYajaka.iff_spec,exactMerit.iff_spec,Assign,Last,← or_and_right,or_assoc]

/-! ## Primary candidates -/

def accepts (q : Query) :=
  eitherEnd q || suInitial q || nominalInitial q || retained q || atEnd q

def Primary (b : Frame) (p : Track) :=
  PrefixedChoice ⟨b,p⟩ ∨
  ((Su b ∨ Nominal b) ∧ Pattern .rightFirst b p) ∨
  (Retain b ∧ Pattern .natural b p) ∨
  (Last b ∧ Pattern .rightLast b p)

theorem accepts_iff (b : Frame) (p : Track) :
    accepts ⟨b,p⟩ = true ↔ Primary b p := by
  simp only [accepts,Bool.or_eq_true,exactPrefixed.iff_spec,su_iff,nominal_iff,
    retained_iff,end_iff,Assign,Primary,or_and_right,or_assoc]

def pool (b : Frame) :=
  [score b .leftLast,score b .prior,score b .rightFirst,score b .natural,score b .rightLast]

def candidates (b : Frame) := (pool b).filter fun p => accepts ⟨b,p⟩

theorem candidates_iff (b : Frame) (p : Track) :
    p ∈ candidates b ↔ Primary b p := by
  rw [candidates,List.mem_filter,accepts_iff]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  simp only [Primary,PrefixedChoice,pattern_iff] at h
  rcases h with ⟨_,_,_,rfl|rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [pool]

/-! ## A dependent svarita or a shield at each eligible low -/

def bearing : Pitch → Nucleus
  | .high => ⟨.a,.short,.udatta,false⟩
  | .low => ⟨.a,.short,.anudatta,false⟩
  | .svarita => ⟨.a,.short,.svarita,false⟩

def site (s : School) (l r : Option Pitch) (t u : Pitch) : Consonants.Pitch :=
  ⟨l.toList.map bearing,bearing t,r.toList.map bearing,s,bearing u⟩

def pronounce (s : School) (l r : Option Pitch) (t : Pitch) :=
  if Consonants.shieldRun (site s l r t t) then Pitch.low
  else if Consonants.pitchRun (site s l r t .svarita) then Pitch.svarita
  else t

def Block (s : School) (r : Option Pitch) :=
  s = .common ∧ (r = some .high ∨ r = some .svarita)

def Heard (s : School) (l r : Option Pitch) (t u : Pitch) :=
  ((l ≠ some .high ∨ t ≠ .low) ∧ u = t) ∨
  (l = some .high ∧ t = .low ∧
    ((Block s r ∧ u = .low) ∨ (¬ Block s r ∧ u = .svarita)))

private theorem eligible (s : School) (l r : Option Pitch) (t u : Pitch) :
    Consonants.Eligible (site s l r t u) ↔ l = some .high ∧ t = .low := by
  cases l with
  | none => simp [Consonants.Eligible,Consonants.NextIs,site]
  | some p => cases p <;> cases t <;>
      simp [Consonants.Eligible,Consonants.NextIs,site,bearing]

private theorem shield (s : School) (l r : Option Pitch) (t u : Pitch) :
    Consonants.Shield (site s l r t u) ↔ Block s r := by
  cases r with
  | none => simp [Consonants.Shield,Consonants.NextIs,site,Block]
  | some p => cases p <;> simp [Consonants.Shield,Consonants.NextIs,site,bearing,Block]

private theorem veto (s : School) (l r : Option Pitch) (t : Pitch) :
    Consonants.shieldRun (site s l r t t) = true ↔
    (l = some .high ∧ t = .low) ∧ Block s r := by
  rw [Consonants.exactPitchVeto.iff_spec,Consonants.ShieldSpec,eligible,shield]
  exact and_congr_right fun _ => ⟨And.left,fun h => ⟨h,rfl⟩⟩

private theorem fall (s : School) (l r : Option Pitch) (t : Pitch) :
    Consonants.pitchRun (site s l r t .svarita) = true ↔
    (l = some .high ∧ t = .low) ∧ ¬ Block s r := by
  rw [Consonants.exactPitch.iff_spec,Consonants.PitchSpec,eligible,shield]
  refine and_congr_right fun h => ⟨And.left,fun a => ⟨a,?_⟩⟩
  rw [h.2]
  rfl

theorem pronounce_iff (s : School) (l r : Option Pitch) (t u : Pitch) :
    pronounce s l r t = u ↔ Heard s l r t u := by
  by_cases a : l = some .high
  · by_cases b : t = .low
    · by_cases c : Block s r <;> simp [pronounce,veto,fall,Heard,a,b,c] <;> exact eq_comm
    · simp [pronounce,veto,fall,Heard,a,b] <;> exact eq_comm
  · simp [pronounce,veto,fall,Heard,a] <;> exact eq_comm

/-- Read through the edge of the compound only at the terminal slot. -/
def following (r : Option Pitch) : Track → Option Pitch
  | [] => r
  | t :: _ => some t

def scan (s : School) (r : Option Pitch) : Option Pitch → Track → Track
  | _, [] => []
  | l, t :: ts =>
    pronounce s l (following r ts) t :: scan s r (some t) ts

/-- Pointwise correspondence, with the previous primary tone (even
if that tone was changed on output). Different lengths cannot match. -/
def Reading (s : School) (l r : Option Pitch) : Track → Track → Prop
  | [], [] => True
  | t :: ts, u :: us =>
    Heard s l (following r ts) t u ∧ Reading s (some t) r ts us
  | _, _ => False

theorem scan_iff (s : School) (l r : Option Pitch) (ts us : Track) :
    scan s r l ts = us ↔ Reading s l r ts us := by
  induction ts generalizing l us with
  | nil => cases us <;> simp [scan,Reading]
  | cons t ts ih => cases us <;> simp [scan,Reading,pronounce_iff,ih]

/-- Collapse only *audibly* equal readings. This also handles an
independent and a dependent svarita sounding alike. -/
def collect (s : School) (l r : Option Pitch) : List Track → List Track
  | [] => []
  | p :: ps => (collect s l r ps).insert (scan s r l p)

def outputs (b : Frame) (s : School) (l r : Option Pitch) :=
  collect s l r (candidates b)

theorem distinct (b : Frame) (s : School) (l r : Option Pitch) :
    (outputs b s l r).Nodup := by
  unfold outputs
  generalize candidates b = ps
  induction ps with
  | nil => simp [collect]
  | cons p ps ih =>
    rw [collect]
    by_cases h : scan s r l p ∈ collect s l r ps
    · rwa [List.insert_of_mem h]
    · exact List.insert_of_not_mem h ▸ List.nodup_cons.mpr ⟨h,ih⟩

private theorem collect_iff (s : School) (l r : Option Pitch) (ps : List Track) (u : Track) :
    u ∈ collect s l r ps ↔ ∃ p ∈ ps, Reading s l r p u := by
  induction ps with
  | nil => simp [collect]
  | cons p ps ih =>
    rw [collect,List.mem_insert_iff,eq_comm,scan_iff,ih]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left]

-- connects: Panini.Certified.FinalAccent | Panini.Certified.Consonants | complete | The surviving compound proposals produce exactly the connected contours with a school-dependent decision at every low after a high.
theorem complete (b : Frame) (s : School) (l r : Option Pitch) (u : Track) :
    u ∈ outputs b s l r ↔ ∃ p, Primary b p ∧ Reading s l r p u := by
  simp only [outputs,collect_iff,candidates_iff]

/-! ## Recovering the primary contour

A fall need not have been independent. A high, however, is always
primary. Replacing every fall by low gives a complete inverse if no
applicable source of independent svarita supplies one.
-/

def plain : Pitch → Pitch
  | .high => .high
  | _ => .low

theorem peaks {s : School} {l r : Option Pitch} {p u : Track}
    (h : Reading s l r p u) : u.map plain = p.map plain := by
  induction p generalizing l u with
  | nil => cases u <;> simp_all [Reading]
  | cons t p ih =>
    cases u with
    | nil => contradiction
    | cons a u =>
      obtain ⟨e,g⟩ := h
      rw [List.map_cons,List.map_cons,ih g]
      rcases e with ⟨_,rfl⟩ | ⟨_,rfl,⟨_,rfl⟩|⟨_,rfl⟩⟩ <;> rfl

def Simple (b : Frame) :=
  (Retain b → ∀ t ∈ b.right.all, t.lexical ≠ .svarita) ∧
  (b.kind = .bahuvrihi → b.leftPreverbs ≠ [] →
    (b.leftAffix = some .kta ∨ b.leftAffix = some .ktavatu) →
    ∀ t ∈ b.left.all ++ b.right.all, t.prior ≠ .svarita)

private theorem unmarked (xs : List Slot) : (mute xs).map plain = mute xs := by
  induction xs <;> simp_all [mute,plain]

private theorem plainCopy (f : Slot → Pitch) (xs : List Slot)
    (h : ∀ x ∈ xs, f x ≠ .svarita) :
    (xs.map f).map plain = xs.map f := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x m
  have v := h x m
  simp only [Function.comp_apply]
  cases e : f x <;> simp_all [plain]

theorem primary_plain {b : Frame} {p : Track} (d : Simple b) (h : Primary b p) :
    p.map plain = p := by
  simp only [Primary,PrefixedChoice,pattern_iff] at h
  rcases h with ⟨k,l,a,rfl|rfl⟩ | ⟨_,rfl⟩ | ⟨v,rfl⟩ | ⟨_,rfl⟩
  · simp [score,unmarked,plain]
  · exact plainCopy _ _ (d.2 k l a)
  · simp [score,unmarked,plain]
  · rw [score,List.map_append,unmarked,plainCopy _ _ (d.1 v)]
  · simp [score,unmarked,plain]

/-- No existential search over proposals remains in this inverse.
The second conjunct still checks the locations of the falls, including
the last vowel's possible protection from the next word. -/
theorem recover (b : Frame) (d : Simple b) (s : School) (l r : Option Pitch) (u : Track) :
    u ∈ outputs b s l r ↔ Primary b (u.map plain) ∧ Reading s l r (u.map plain) u := by
  rw [complete]
  constructor
  · rintro ⟨p,h,e⟩
    rw [peaks e,primary_plain d h]
    exact ⟨h,e⟩
  · exact fun h => ⟨_,h⟩

/-! ## Is declining 110 audible?

For a prefixed niṣṭhā outside the two other first keys in this fragment,
the answer depends only on the supplied prior, provided that prior has
no independent svarita. Neither the school nor either neighbor can erase
a difference in primary high positions.
-/

structure OptionalFirst (b : Frame) : Prop where
  possessive : b.kind = .bahuvrihi
  preverb : b.leftPreverbs ≠ []
  ending : b.leftAffix = some .kta ∨ b.leftAffix = some .ktavatu
  otherSu : b.left.key ≠ "su"
  otherWhite : b.left.key ≠ "śiti"
  prior : ∀ t ∈ b.left.all ++ b.right.all, t.prior ≠ .svarita

private theorem only_first {b : Frame} (d : OptionalFirst b) (p : Track) :
    Primary b p ↔ p = score b .leftLast ∨ p = score b .prior := by
  simp [Primary,PrefixedChoice,d.possessive,d.preverb,d.ending,d.otherSu,d.otherWhite,
    Su,Nominal,InanimateGenitive,Vargya,Retain,Last,NameReading,FinalAccent.Name,Connected,
    NamedOrAffixed,Participant,pattern_iff]

-- connects: Panini.Certified.FinalAccent | Panini.Certified.Consonants | optional_contrast | With no independent prior svarita the two treatments of the prefixed first member remain distinct exactly when the prior did not already accent its last vowel alone.
theorem optional_contrast (b : Frame) (d : OptionalFirst b) (s : School) (l r : Option Pitch) :
    (∃ u ∈ outputs b s l r, ∃ v ∈ outputs b s l r, u ≠ v) ↔
      ¬ Pattern .leftLast b (score b .prior) := by
  have simple : Simple b := by
    refine ⟨?_,fun _ _ _ => d.prior⟩
    simp [Retain,d.possessive,d.otherWhite]
  have read (u : Track) : u ∈ outputs b s l r ↔
      scan s r l (score b .leftLast) = u ∨ scan s r l (score b .prior) = u := by
    simp only [complete,only_first d,← scan_iff,or_and_right,exists_or,exists_eq_left]
  rw [pattern_iff]
  constructor
  · rintro ⟨u,hu,v,hv,ne⟩ e
    rw [read,e,or_self] at hu hv
    exact ne (hu.symm.trans hv)
  · intro h
    refine ⟨_,(read _).mpr (.inr rfl),_,(read _).mpr (.inl rfl),?_⟩
    intro same
    have e := peaks ((scan_iff s l r (score b .leftLast) _).mp same.symm)
    have f := peaks ((scan_iff s l r (score b .prior) _).mp rfl)
    rw [primary_plain simple ((only_first d _).mpr (.inl rfl))] at e
    rw [primary_plain simple ((only_first d _).mpr (.inr rfl))] at f
    exact h (f.symm.trans e)

/-! ## Checks

The lexical and grammatical contrasts follow the local witnesses in
Certified.FinalAccent. Unused lexical positions have schematic pitch.
The joined neighbor and the explicit prior in the first example
are additional supplied analyses.
-/

private def word (key : String) (extra : Nat) : Member :=
  ⟨key,{lexical := .high},List.replicate extra {lexical := .low}⟩

/-- Three positions pra-dhau-ta and two in mukha. On the anatomical
reading take the compound-final prior mentioned under 110 (cf. 167).
Taking the option gives a dependent fall across the inner boundary. -/
private def washed : Frame :=
  {kind := .bahuvrihi, left := word "pradhauta" 2, leftPreverbs := ["pra"],
   leftAffix := some .kta,
   right := ⟨"mukha",{lexical := .high},[{lexical := .low,prior := .high}]⟩}

example : outputs washed .common none none =
    [[.low,.low,.high,.svarita,.low],[.low,.low,.low,.low,.high]] ∧
    outputs {washed with leftPreverbs := []} .common none none = [] := by decide

/-- The disyllabic initial-high test fails on this lexical reading.
The separate Vedic ground still supplies the peak. A high in the next
word shields the last vowel in the common reading only. -/
private def heroic : Frame :=
  {kind := .bahuvrihi, left := word "su" 0, vedic := true,
   right := ⟨"vīrya",{lexical := .low},[{lexical := .high}]⟩}

example : two heroic = false ∧
    outputs heroic .common none none = [[.low,.high,.svarita]] ∧
    outputs heroic .common none (some .high) = [[.low,.high,.low]] ∧
    outputs heroic .gargya none (some .high) = [[.low,.high,.svarita]] ∧
    outputs {heroic with vedic := false} .common none none = [] := by decide

/-- The lexical and the Vedic disyllabic conditions can both hold.
Removing the register still leaves the former. -/
private def work : Frame :=
  {kind := .bahuvrihi, left := word "su" 0, right := word "karman" 1, vedic := true}

example : manAs work = true ∧ two work = true ∧
    outputs work .common none none = [[.low,.high,.svarita]] ∧
    outputs {work with vedic := false} .common none none = [[.low,.high,.svarita]] ∧
    outputs {work with vedic := false,right := word "loman" 1} .common none none = [] := by
  decide

private def bank : Frame :=
  {kind := .tatpurusa, left := word "nadī" 1, right := word "kūla" 1,
   sourceCase := .genitive}

/-- A test of overlapping analyses on one frame. Losing the
inanimate-genitive route affects only one ground for the named reading. -/
example : outputs bank .common none none = [[.low,.low,.high,.svarita]] ∧
    outputs {bank with living := true} .common none none = [] ∧
    outputs {bank with named := true} .common none none = [[.low,.low,.high,.svarita]] ∧
    outputs {bank with named := true,living := true} .common none none =
      [[.low,.low,.high,.svarita]] := by decide

private def fragment : Frame :=
  {kind := .tatpurusa, left := word "kumbhī" 1, rightSense := .bhagala,
   right := ⟨"kapāla",{lexical := .low},[{lexical := .high},{lexical := .low}]⟩}

example : outputs fragment .common none none = [[.low,.low,.low,.high,.svarita]] ∧
    outputs fragment .common none (some .svarita) = [[.low,.low,.low,.high,.low]] := by
  decide

private def given : Frame :=
  {kind := .tatpurusa, left := word "deva" 1, right := word "datta" 1,
   whole := "devadatta", named := true, rightAffix := some .kta,
   karaka := some .agent, sourceCase := .instrumental}

/-- In the kāraka case test both directions of the blessing constraint. -/
example : namedKta given = true ∧ outputs given .common none none = [] ∧
    outputs {given with blessing := true} .common none none = [[.low,.low,.low,.high]] ∧
    outputs {given with whole := "devapālita",right := word "pālita" 2,blessing := true}
      .common none none = [] := by decide

private def joint : Frame :=
  {kind := .tatpurusa, left := word "sam" 0, right := word "hita" 1,
   whole := "saṃhitā", named := true, rightAffix := some .kta, gati := true}

example : outputs joint .common none none = [] ∧
    outputs {joint with cow := true} .common none none = [[.low,.low,.high]] := by decide

end Panini.Whole.FinalToneChoice
