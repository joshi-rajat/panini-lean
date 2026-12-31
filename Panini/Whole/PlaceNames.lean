import Panini.Certified.Technical
import Panini.Certified.RegionalNames
import Panini.Certified.RegionalDerivation
import Panini.Certified.FeminineDerivations
import Panini.Grammar.Phonemes
import Panini.Whole.Pass

/-!
# A śaiṣika suffix for a derived name or a place

The contrast at 4.2.113 is decisive. Kāśi the clan and Kāśi the
place have the same sounds. Only the former looks back to the
prescription of iñ. Only the latter enters the geographical reading
of the kāśyādi list. Compare the Kāśikā at 4.2.111–114, 116–120,
especially Devadatta at 116, the three Uśīnara outcomes at 118 and
the eastern counterexample Mallavāstu at 120.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/01/

We work on the derivation branch after 4.1.82. Input is a supported
analysis to be checked, a semantic index as at 4.2.92, and independent
lexical facts. A prior suffix, its sense and clan belong to the previous
formation. They do not decide the present relation or the location of
a place. The geographical facts refer to a deśa, excluding rivers as
such. Vāhīka villages have their own input constructor. Other place
names include eastern villages. All words are given in the unaccented
SLP1 alphabet of Phonemes, with lexical identities disambiguated.
The technical and IAST views are derived from one parsed sequence.

This fragment assumes no competing prescription outside the specified
window. It excludes pronouns and bhavat (115), compound supplements to
116, personal-name options, other grounds for vṛddha, and 121–145.
We take only place uses of the explicit entries of 116 in the shared
alphabet. We exclude overlaps of that list with Vāhīka villages and
of either with u/ū-final places. Output records the source occurrence,
unaltered SLP1 base and technical affix before subsequent operations
such as marker deletion, accent, stem changes and inflection.
-/

namespace Panini.Whole.PlaceNames

open Certified Batch Grammar
open OriginSense (Frame Residual active active_iff)
open RegionalNames
open RegionalDerivation (Fresh Entry Area kashiFree)
open FeminineDerivations

inductive Reading where
  | derived (history : Prior)
  | place (eastern : Bool)
  | vahika (usinara : Bool)

structure Request where
  frame : Frame
  reading : Reading
  intended : Nat := 1
  index : List Entry := []
  headStem : String := "jana"

def area : Reading → Area
  | .derived _ => .nonPlace
  | .place true => .east
  | .place false => .elsewhere
  | .vahika _ => .vahika

def record (i : Request) (v : Bool) : Facts :=
  match i.reading with
  | .derived h => {prior := some h, vrddha := v}
  | .place e => {locality := .other, eastern := e, vrddha := v}
  | .vahika u => {locality := .village, vahika := true, usinara := u, vrddha := v}

theorem grade_field (i : Request) (v : Bool) : (record i v).vrddha = v := by
  cases h : i.reading <;> simp [record, h]

/-- Durations are half-mātrās. The first-vowel tests ignore pitch. -/
def timed (x : B163.Phone) : Technical.Phone :=
  Technical.phone x.base (match x with
    | .listed sym => if [Sound.e, .o, .ai, .au].contains sym then 4
                   else if B163.vowel x then 2 else 1
    | _ => 4)

def geography (i : Request) (xs : B163.Stem) : Technical.Place :=
  ⟨xs.map timed, if area i.reading == .east then .east else .elsewhere,
    if area i.reading == .nonPlace then .other else .territory⟩

def mark (i : Request) (xs : B163.Stem) :=
  Technical.gradeRun (xs.map timed) || Technical.eastRun (geography i xs)

def Vrddha (i : Request) (xs : B163.Stem) :=
  Technical.gradeSpec (xs.map timed) ∨ Technical.eastSpec (geography i xs)

theorem mark_iff (i : Request) (xs : B163.Stem) : mark i xs = true ↔ Vrddha i xs := by
  rw [mark, Bool.or_eq_true, Technical.exactVrddha.iff_spec, Technical.exactEast.iff_spec]
  rfl

def spelling (xs : B163.Stem) := Integration.Nasal.spell xs

def Separate (i : Request) (xs : B163.Stem) :=
  let u := Ends i.frame.stem 'u' ∨ Ends i.frame.stem 'U'
  let listed := spelling xs ∈ kashiFree ∨ spelling xs = "devadatta" ∧ area i.reading = .east
  match i.reading with
  | .derived _ => True
  | .place _ => ¬ (listed ∧ u)
  | .vahika _ => ¬ listed ∧ ¬ u

def separate (i : Request) (xs : B163.Stem) :=
  let u := RegionalNames.ends i.frame.stem 'u' || RegionalNames.ends i.frame.stem 'U'
  let listed := kashiFree.contains (spelling xs) ||
    (spelling xs == "devadatta" && area i.reading == .east)
  match i.reading with
  | .derived _ => true
  | .place _ => !(listed && u)
  | .vahika _ => !listed && !u

private theorem ends_ok (w : String) (c : Char) : RegionalNames.ends w c = true ↔ Ends w c :=
  beq_iff_eq.trans List.getLast?_eq_some_iff

private theorem negative (b : Bool) : (!b) = true ↔ ¬ b = true := by
  cases b <;> decide

theorem separate_iff (i : Request) (xs : B163.Stem) :
    separate i xs = true ↔ Separate i xs := by
  cases h : i.reading <;>
    simp only [separate, Separate, h, negative,
      Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq, ends_ok,
      iff_true, true_iff]

def Ready (i : Request) (xs : B163.Stem) :=
  Phonemes.slp xs = i.frame.stem ∧ Residual i.frame ∧ Fresh i.intended i.index ∧
    (∃ x ∈ xs, B163.vowel x = true) ∧ Separate i xs

def gate (i : Request) (xs : B163.Stem) :=
  active i.frame && !RegionalDerivation.prior i.intended i.index &&
    xs.any B163.vowel && separate i xs

theorem gate_iff (i : Request) (xs : B163.Stem) :
    Phonemes.readSLP? i.frame.stem = some xs ∧ gate i xs = true ↔ Ready i xs := by
  simp only [Ready, gate, Phonemes.readSLP_iff, Bool.and_eq_true, active_iff,
    RegionalDerivation.fresh_iff, List.any_eq_true, separate_iff, and_assoc]

/-! A veto names the earlier *prescription*. It does not erase all
instances of the same suffix or the ordinary fallback. -/

def ask (i : Request) (v : Bool) (y : Act) : Query :=
  ⟨i.frame, record i v, i.frame.source, i.frame.stem, y⟩

private theorem grant_iff {n : String} {p : Selection}
    {l : String → Facts → String → Prop} (h : RuleExact n (choose p) (Accepts l))
    {i : Request} (r : Residual i.frame) (v : Bool) (t : String) :
    choose p (ask i v (.grant t)) = true ↔ l i.frame.stem (record i v) t := by
  rw [h.iff_spec]
  simp [ask, Accepts, Law, r]

def ancestral (i : Request) (v : Bool) :=
  let q := ask i v (.grant "aṇ")
  choose kanva q || (choose inStem q && !run clanBar (ask i v (.bar 112 "aṇ")))

def Ancestral (i : Request) (v : Bool) :=
  let a := record i v
  (∃ d, a.prior = some d ∧ d.kanvadi = true ∧ d.gotra = true) ∨
  ((∃ d, a.prior = some d ∧ d.gotra = true ∧ d.suffix = "iñ") ∧
    ¬ ((∃ x y, B078.vowels i.frame.stem.toList = [x,y]) ∧
       ∃ d, a.prior = some d ∧ d.gotra = true ∧ d.suffix = "iñ" ∧
         (d.clan = .eastern ∨ d.clan = .bharata)))

theorem ancestral_iff {i : Request} (r : Residual i.frame) (v : Bool) :
    ancestral i v = true ↔ Ancestral i v := by
  simp only [ancestral, Bool.or_eq_true, Bool.and_eq_true, negative, grant_iff exactKanva r, grant_iff exactIn r, exactClan.iff_spec]
  simp [Ancestral, ask, Law, r]

def listedQuery (i : Request) (xs : B163.Stem) (t : String) : RegionalDerivation.Kashi :=
  ⟨{i.frame with stem := spelling xs}, area i.reading, none, [],
    i.frame.source, spelling xs, t⟩

private theorem respell (f : Frame) (k : String) : Residual {f with stem := k} ↔ Residual f := by
  have e (h : OriginSense.Heading) :
      OriginSense.environment h {f with stem := k} = OriginSense.environment h f := by
    cases h <;> rfl
  simp only [Residual, e]
  rfl

def Pair (t : String) := t = "ṭhañ" ∨ t = "ñiṭha"

def Listed (i : Request) (xs : B163.Stem) :=
  spelling xs ∈ kashiFree ∨ spelling xs = "devadatta" ∧ area i.reading = .east

private theorem listed_iff {i : Request} (r : Residual i.frame)
    (xs : B163.Stem) (t : String) :
    RegionalDerivation.kashi (listedQuery i xs t) = true ↔ Listed i xs ∧ Pair t := by
  rw [RegionalDerivation.exactKashi.iff_spec]
  simp [RegionalDerivation.kashiSpec, RegionalDerivation.TimeCompound, listedQuery,
    respell, r, Listed, Pair]

def localTest (i : Request) (xs : B163.Stem) (v : Bool) (t : String) :=
  let q := ask i v (.grant t)
  (place (record i v) && RegionalDerivation.kashi (listedQuery i xs t)) ||
    choose village q || choose usinara q ||
    (choose uSuffix q && !run eastU (ask i v (.bar 119 "ṭhañ")))

def LocalGrant (i : Request) (xs : B163.Stem) (v : Bool) (t : String) :=
  let a := record i v
  (Place a ∧ Listed i xs ∧ Pair t) ∨
  (VahikaVillage a ∧ Pair t) ∨
  (VahikaVillage a ∧ a.usinara = true ∧ (t = "ṭhañ" ∨ t = "ñiṭha" ∨ t = "cha")) ∨
  (UPlace i.frame.stem a ∧ t = "ṭhañ" ∧ (a.eastern = false ∨ v = true))

private theorem east_bar {i : Request} (r : Residual i.frame) (v : Bool) :
    run eastU (ask i v (.bar 119 "ṭhañ")) = true ↔
      (record i v).eastern = true ∧ UPlace i.frame.stem (record i v) ∧ v = false := by
  rw [exactEastU.iff_spec]
  simp [Law, ask, r, grade_field]

theorem local_iff {i : Request} (r : Residual i.frame)
    (xs : B163.Stem) (v : Bool) (t : String) :
    localTest i xs v t = true ↔ LocalGrant i xs v t := by
  simp only [localTest, Bool.or_eq_true, Bool.and_eq_true, negative, listed_iff r, grant_iff exactVillage r, grant_iff exactUsinara r,
    grant_iff exactU r, east_bar r, LocalGrant, Pair, place, Place, bne_iff_ne,
    or_assoc, and_assoc]
  apply or_congr_right
  apply or_congr_right
  apply or_congr_right
  apply and_congr_right
  intro hu
  simp only [hu, true_and]
  cases (record i v).eastern <;> cases v <;> simp

/-! All narrower licenses compete for the very same slot. The two
source types are disjoint. Even when several rules offer the same
marked affix we return one attachment, not a count of justifications. -/

def alternatives := ["ṭhañ", "ñiṭha", "cha"]

theorem within_alternatives {i : Request} {xs : B163.Stem} {v : Bool} {t : String}
    (g : LocalGrant i xs v t) : t ∈ alternatives := by
  simp only [LocalGrant, Pair] at g
  simp [alternatives]
  rcases g with ⟨_,_,h⟩ | ⟨_,h⟩ | ⟨_,_,h⟩ | ⟨_,h,_⟩
  · exact h.imp_right Or.inl
  · exact h.imp_right Or.inl
  · exact h
  · exact .inl h

theorem exclusive {i : Request} {xs : B163.Stem} {v : Bool} {t : String}
    (a : Ancestral i v) (g : LocalGrant i xs v t) : False := by
  cases h : i.reading with
  | derived d =>
    simp [LocalGrant, record, h, Place, VahikaVillage, UPlace] at g
  | place _ | vahika _ => simp [Ancestral, record, h] at a

def narrow (i : Request) (xs : B163.Stem) (v : Bool) :=
  if ancestral i v then ["aṇ"] else alternatives.filter (localTest i xs v)

def Special (i : Request) (xs : B163.Stem) (v : Bool) (t : String) :=
  (Ancestral i v ∧ t = "aṇ") ∨ LocalGrant i xs v t

theorem narrow_iff {i : Request} (r : Residual i.frame)
    (xs : B163.Stem) (v : Bool) (t : String) :
    t ∈ narrow i xs v ↔ Special i xs v t := by
  unfold narrow Special
  split <;> rename_i h <;> rw [ancestral_iff r] at h
  · have ng : ¬ LocalGrant i xs v t := exclusive h
    simp [h, ng]
  · rw [List.mem_filter, local_iff r]
    simp only [h, false_and, false_or, and_iff_right_iff_imp]
    exact within_alternatives

/-- The construction for 4.1.83 projects the selected two participants
of the frame. Both belong to the same intended relation. -/
def ordinary (i : Request) : Domain.Formation :=
  ⟨⟨42092, ⟨i.frame.source, i.frame.stem, .stem, i.intended⟩,
     [⟨i.frame.head, i.headStem, .stem, i.intended⟩]⟩,
    [], i.frame.source, i.frame.stem, "aṇ"⟩

private theorem ordinary_ok {i : Request} (r : Residual i.frame) :
    Domain.basic (ordinary i) = true := by
  rw [Domain.exactDefault.iff_spec]
  simp [Domain.basicSpec, ordinary, Domain.Related, Feminines.Nominal, Ne.symm r.1.2.1]

/-- Consult the default only when both the narrower licenses and the
general vṛddha prescription are absent. -/
def fallback (i : Request) (v : Bool) :=
  if choose general (ask i v (.grant "cha")) then ["cha"]
  else if Domain.basic (ordinary i) then ["aṇ"] else []

theorem fallback_eq {i : Request} (r : Residual i.frame) (v : Bool) :
    fallback i v = [if v then "cha" else "aṇ"] := by
  unfold fallback
  have hv : choose general (ask i v (.grant "cha")) = v := by
    apply Bool.eq_iff_iff.mpr
    rw [grant_iff exactGeneral r, grade_field, and_iff_left rfl]
  rw [hv, ordinary_ok r]
  cases v <;> simp

def select (i : Request) (xs : B163.Stem) (v : Bool) :=
  match narrow i xs v with
  | [] => fallback i v
  | t :: ts => t :: ts

def Winner (i : Request) (xs : B163.Stem) (v : Bool) (t : String) :=
  Special i xs v t ∨
    ((∀ other, ¬ Special i xs v other) ∧
      ((v = true ∧ t = "cha") ∨ (v = false ∧ t = "aṇ")))

-- connects: Panini.Certified.RegionalNames | Panini.Certified.FeminineDerivations | select_iff | Precisely the surviving local exceptions occupy the source slot before the general cha and ordinary aṇ choices.
theorem select_iff {i : Request} (r : Residual i.frame)
    (xs : B163.Stem) (v : Bool) (t : String) :
    t ∈ select i xs v ↔ Winner i xs v t := by
  simp only [Winner, ← narrow_iff r]
  unfold select
  cases narrow i xs v with
  | nil =>
    rw [fallback_eq r]
    cases v <;> simp
  | cons a as =>
    have h : ¬ (∀ other, other ∉ a :: as) := fun u => u a (by simp)
    simp only [h, false_and, or_false]

theorem nonempty {i : Request} (r : Residual i.frame) (xs : B163.Stem) (v : Bool) :
    select i xs v ≠ [] := by
  unfold select
  cases narrow i xs v <;> simp [fallback_eq r]

theorem finite_choices (i : Request) (xs : B163.Stem) (v : Bool) :
    (select i xs v).Nodup ∧ (select i xs v).length ≤ 3 := by
  have n : (narrow i xs v).Nodup ∧ (narrow i xs v).length ≤ 3 := by
    unfold narrow
    split
    · decide
    · exact ⟨List.Nodup.sublist List.filter_sublist (show alternatives.Nodup by decide),
        List.length_filter_le _ _⟩
  unfold select
  cases h : narrow i xs v with
  | nil => simp only [fallback]; split <;> first | decide | (split <;> decide)
  | cons t ts => rw [h] at n; exact n

abbrev Attachment := Nat × String × String

def attach (i : Request) (t : String) : Attachment := (i.frame.source, i.frame.stem, t)

/-- One evaluation of the designation, then at most three distinct
attachments. All scans use structural list traversal. -/
def derive (i : Request) : List (Bool × Attachment) :=
  match Phonemes.readSLP? i.frame.stem with
  | none => []
  | some xs =>
    if gate i xs then
      let v := mark i xs
      (select i xs v).map fun t => (v, attach i t)
    else []

def Licenses (i : Request) (v : Bool) (out : Attachment) :=
  ∃ xs, Ready i xs ∧ (v = true ↔ Vrddha i xs) ∧
    out.1 = i.frame.source ∧ out.2.1 = i.frame.stem ∧ Winner i xs v out.2.2

-- connects: Panini.Certified.Technical | Panini.Certified.RegionalNames | derive_iff | The first vowel and geographic reading of the parsed source determine vṛddha for every surviving lineage, place and village alternative.
-- connects: Panini.Certified.RegionalDerivation | Panini.Certified.RegionalNames | derive_iff | A fresh supported sense and the place reading of the mapped kāśyādi entry enter the same competition as the earlier clan suffix and the village options.
theorem derive_iff (i : Request) (v : Bool) (out : Attachment) :
    (v, out) ∈ derive i ↔ Licenses i v out := by
  constructor
  · intro h
    unfold derive at h
    cases he : Phonemes.readSLP? i.frame.stem with
    | none => simp [he] at h
    | some xs =>
      cases hg : gate i xs with
      | false => simp [he, hg] at h
      | true =>
        simp only [he, hg, if_true, List.mem_map, Prod.mk.injEq] at h
        obtain ⟨t, ht, rfl, rfl⟩ := h
        have ok := (gate_iff i xs).mp ⟨he, hg⟩
        exact ⟨xs, ok, mark_iff i xs, rfl, rfl, (select_iff ok.2.1 xs _ t).mp ht⟩
  · obtain ⟨id, base, t⟩ := out
    rintro ⟨xs, ok, hv, rfl, rfl, ht⟩
    obtain ⟨he, hg⟩ := (gate_iff i xs).mpr ok
    have ev : mark i xs = v := Bool.eq_iff_iff.mpr ((mark_iff i xs).trans hv.symm)
    simp only [derive, he, hg, if_true, ev, List.mem_map]
    exact ⟨t, (select_iff ok.2.1 xs v t).mpr ht, rfl⟩

theorem progress (i : Request) :
    (∃ xs, Ready i xs) ↔ ∃ v out, Licenses i v out := by
  constructor
  · rintro ⟨xs, ok⟩
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ (nonempty ok.2.1 xs (mark i xs))
    exact ⟨mark i xs, attach i t, xs, ok, mark_iff i xs, rfl, rfl,
      (select_iff ok.2.1 xs _ _).mp ht⟩
  · rintro ⟨_, _, xs, ok, _⟩
    exact ⟨xs, ok⟩

def derivation : Pass Request Bool Attachment where
  accepts i := ∃ xs, Ready i xs
  allows := Licenses
  run := derive
  checked := derive_iff
  progress := progress

theorem bounded (i : Request) : (derive i).length ≤ 3 := by
  unfold derive
  split
  · decide
  · split
    · rw [List.length_map]; exact (finite_choices i _ _).2
    · decide

theorem distinct (i : Request) : (derivation.outputs i).Nodup := by
  change ((derive i).map Prod.snd).Nodup
  unfold derive
  split
  · exact List.nodup_nil
  · split
    · simp only [List.map_map, Function.comp_def, List.Nodup, List.pairwise_map]
      apply List.Pairwise.imp _ (finite_choices i _ _).1
      intro a b hn he
      exact hn (congrArg (fun o : Attachment => o.2.2) he)
    · exact List.nodup_nil

/-- A spelling has just one analyzed sequence and hence one designation
even when there are several licensed suffixes. -/
theorem unique_view {i : Request} {xs ys : B163.Stem} {v w : Bool}
    (hx : Ready i xs) (hy : Ready i ys)
    (vx : v = true ↔ Vrddha i xs) (wy : w = true ↔ Vrddha i ys) :
    xs = ys ∧ v = w := by
  have h := Phonemes.slp_injective (hx.1.trans hy.1.symm)
  subst ys
  exact ⟨rfl, Bool.eq_iff_iff.mpr (vx.trans wy.symm)⟩

theorem attached (i : Request) (t : String) :
    attach i t ∈ derivation.outputs i ↔
      ∃ v xs, Ready i xs ∧ (v = true ↔ Vrddha i xs) ∧ Winner i xs v t := by
  rw [Pass.realizes]
  change (∃ v, Licenses i v (attach i t)) ↔ _
  simp [Licenses, attach]

/-- In this fragment a simultaneously available cha and ṭhañ force
the Uśīnara reading. Merely seeing the two paired affixes would also
admit the other Vāhīka villages or the named geographical list. -/
-- connects: Panini.Certified.RegionalNames | Panini.Certified.Technical | coexist_iff | Simultaneous cha and ṭhañ on one source characterize the Uśīnara option with a genuine vṛddha ground.
theorem coexist_iff (i : Request) :
    (attach i "cha" ∈ derivation.outputs i ∧ attach i "ṭhañ" ∈ derivation.outputs i) ↔
    i.reading = .vahika true ∧ ∃ xs, Ready i xs ∧ Vrddha i xs := by
  rw [attached, attached]
  constructor
  · rintro ⟨⟨v, xs, x, vx, c⟩, ⟨w, ys, y, wy, t⟩⟩
    obtain ⟨rfl, rfl⟩ := unique_view x y vx wy
    have special : Special i xs v "ṭhañ" := by
      rcases t with yes | ⟨_, no⟩
      · exact yes
      · simp at no
    have loc : LocalGrant i xs v "cha" := by
      rcases c with (⟨_, bad⟩ | h) | ⟨no, _⟩
      · contradiction
      · exact h
      · exact (no _ special).elim
    cases hr : i.reading <;>
      simp [LocalGrant, Pair, VahikaVillage, record, hr] at loc
    exact ⟨by rw [loc.2], xs, x, vx.mp loc.1⟩
  · rintro ⟨h, xs, x, v⟩
    have g : ∀ t ∈ alternatives, Winner i xs true t := by
      intro t ht
      apply Or.inl
      apply Or.inr
      simp [alternatives] at ht
      exact Or.inr (Or.inr (Or.inl ⟨by simp [VahikaVillage, record, h],
        by simp [record, h], ht⟩))
    exact ⟨⟨true, xs, x, iff_of_true rfl v, g _ (by decide)⟩,
      ⟨true, xs, x, iff_of_true rfl v, g _ (by decide)⟩⟩

private def sample (k : String) (d : Reading) : Request :=
  {frame := {stem := k, relation := .remaining .gen, role := .gen}, reading := d}

private def bharata := Reading.derived ⟨"iñ", true, false, .bharata⟩

/-- The same short-i citation has radically different histories.
The prohibition is lost when the iñ stem has more than two vowels. -/
theorem homonyms :
    derive (sample "kASi" bharata) = [(true, 1, "kASi", "cha")] ∧
    derive (sample "kASi" (.place true)) =
      [(true, 1, "kASi", "ṭhañ"), (true, 1, "kASi", "ñiṭha")] ∧
    derive (sample "pAnnAgAri" bharata) = [(true, 1, "pAnnAgAri", "aṇ")] := by
  exact ⟨rfl, rfl, rfl⟩

/-- Compare the non-gotra iñ of Sautaṅgami with the gotra iñ of
Dākṣi and an earlier Kaṇvādi formation. -/
theorem inherited :
    derive (sample "sOtaNgami" (.derived ⟨"iñ", false, false, .other⟩)) =
      [(true, 1, "sOtaNgami", "cha")] ∧
    derive (sample "dAkzi" (.derived ⟨"iñ", true, false, .other⟩)) =
      [(true, 1, "dAkzi", "aṇ")] ∧
    derive (sample "kARvya" (.derived ⟨"yañ", true, true, .other⟩)) =
      [(true, 1, "kARvya", "aṇ")] := by
  exact ⟨rfl, rfl, rfl⟩

theorem villages :
    derive (sample "SAkala" (.vahika false)) =
      [(true, 1, "SAkala", "ṭhañ"), (true, 1, "SAkala", "ñiṭha")] ∧
    derive (sample "AhvajAla" (.vahika true)) =
      [(true, 1, "AhvajAla", "ṭhañ"), (true, 1, "AhvajAla", "ñiṭha"),
       (true, 1, "AhvajAla", "cha")] := by
  exact ⟨rfl, rfl⟩

/-- The first e supports vṛddha in the east, not in Vāhīka. The
non-eastern Mallavāstu is a counterfactual test of the same sounds. -/
theorem direction :
    derive (sample "devadatta" (.place true)) =
      [(true, 1, "devadatta", "ṭhañ"), (true, 1, "devadatta", "ñiṭha")] ∧
    derive (sample "devadatta" (.vahika false)) = [(false, 1, "devadatta", "aṇ")] ∧
    derive (sample "mallavAstu" (.place true)) = [(false, 1, "mallavAstu", "aṇ")] ∧
    derive (sample "mallavAstu" (.place false)) = [(false, 1, "mallavAstu", "ṭhañ")] ∧
    derive (sample "nApitavAstu" (.place true)) = [(true, 1, "nApitavAstu", "ṭhañ")] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Negative controls for the present relation, the same reading
already classified under descent, lack of a vowel, bad SLP1, and a
lexical collision outside this fragment. -/
theorem refused :
    let q := sample "kASi" bharata
    derive {q with frame := {q.frame with links := []}} = [] ∧
    derive {q with frame := {q.frame with role := .loc}} = [] ∧
    derive {q with index := [(1, ⟨1, 92⟩)]} = [] ∧
    derive (sample "kS" (.place true)) = [] ∧
    derive (sample "kA$i" (.place true)) = [] ∧
    derive (sample "kASi" (.vahika true)) = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Panini.Whole.PlaceNames
