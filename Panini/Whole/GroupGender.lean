import Panini.Certified.LexicalNumber
import Panini.Whole.Nominal

/-!
# When the gender option in 2.4.31 changes a word

The Kāśikā distinguishes the aquatic and treasure readings of padma
and śaṅkha. It also gives sense restrictions on bhūta, saindhava, sāra
and dharma. Here the analysis supplies a reading, the independently
recorded citation, the assigned case and an ordinary cardinal count.
The citation must match. Only the listed substantive uses enter this
fragment. In particular the verbal bhūta and the referent-dependent
derivative saindhava require further agreement evidence and are omitted.
Ardharca and gomaya are the two examples of unrestricted entries.
We treat these as established lexical stems with regular inflection.
We do not analyze their formation or generalize to the whole gaṇa.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.31.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
* https://learnsanskrit.org/guide/nominals/a-stems/

The downstream assumptions are those of Whole.Nominal. We ask for the
seven non-address rows of ordinary short-a inflection at pause, with
both ablative singular realizations. The number is supplied only when
the corresponding count reading is intended. No external sandhi,
independent determination of countability, accent or Vedic options.
The tests beyond the example lexemes are generated forms.

A bare surface need not disclose the gender. The trace retains each
branch through inflection, even when the final strings coincide. The
last result compares the two semantic readings without any trace.
-/

namespace Panini.Whole.GroupGender

open Batch Certified Grammar Integration
open B063 (Case Count)
open Paradigm (Gender)
open LexicalNumber (WaterWord)

inductive Reading where
  | ardharca | gomaya
  | aquatic (w : WaterWord) | treasure (w : WaterWord)
  | spirit | salt
  | excellence | just | apurva | means
  deriving DecidableEq

def waterBase : WaterWord → String
  | .padma => "padm"
  | .shankha => "śaṅkh"

def base : Reading → String
  | .ardharca => "ardharc"
  | .gomaya => "gomay"
  | .aquatic w | .treasure w => waterBase w
  | .spirit => "bhūt"
  | .salt => "saindhav"
  | .excellence | .just => "sār"
  | .apurva | .means => "dharm"

def citation (r : Reading) := base r ++ "a"

structure Input where
  stem : String
  reading : Reading
  cas : Case
  count : Nat

def Domain (x : Input) := x.stem = citation x.reading ∧ 0 < x.count

/-- The two distinct identifiers here index only the local lexicon. -/
def identify : Reading → LexicalNumber.Entry
  | .ardharca => .generalMember 0
  | .gomaya => .generalMember 1
  | .aquatic w => .aquatic w
  | .treasure w => .treasure w
  | .spirit => .bhutaSpirit
  | .salt => .saindhavaSalt
  | .excellence => .saraExcellence
  | .just => .saraJust
  | .apurva => .dharmaApurva
  | .means => .dharmaMeans

def localGender : Gender → B028.Gender
  | .masc => .masc
  | .neuter => .neuter

def candidate (r : Reading) (g : Gender) :=
  CompoundGender.check LexicalNumber.choices ⟨identify r,localGender g⟩

/-- Independent semantic conditions. These refer to the supplied
reading and do not examine the local decision or the resulting word. -/
def Free (r : Reading) :=
  r = .ardharca ∨ r = .gomaya ∨ (∃ w, r = .aquatic w) ∨ r = .spirit ∨ r = .salt

def Allowed (r : Reading) (g : Gender) :=
  Free r ∨
    (g = .masc ∧ ((∃ w, r = .treasure w) ∨ r = .excellence ∨ r = .apurva)) ∨
    (g = .neuter ∧ (r = .just ∨ r = .means))

theorem candidate_iff (r : Reading) (g : Gender) :
    candidate r g = true ↔ Allowed r g := by
  rw [candidate,LexicalNumber.exactSenses.iff_spec]
  cases r <;> cases g <;>
    simp [LexicalNumber.Sense,LexicalNumber.Double,identify,localGender,Allowed,Free]

theorem available (r : Reading) : ∃ g, Allowed r g := by
  cases r <;> first | exact ⟨.masc,(candidate_iff ..).mp rfl⟩
                    | exact ⟨.neuter,(candidate_iff ..).mp rfl⟩

theorem both_iff (r : Reading) : Allowed r .masc ∧ Allowed r .neuter ↔ Free r := by
  cases r <;> simp [Allowed,Free]

def genders (x : Input) : List Gender :=
  if x.stem == citation x.reading && decide (0 < x.count)
  then [Gender.masc,.neuter].filter (candidate x.reading) else []

theorem genders_iff (x : Input) (g : Gender) :
    g ∈ genders x ↔ Domain x ∧ Allowed x.reading g := by
  have h : g ∈ [Gender.masc,.neuter] := by cases g <;> decide
  simp only [genders,List.mem_ite_nil_right,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,List.mem_filter,h,true_and,candidate_iff,Domain]

def request (x : Input) (g : Gender) : Nominal.Request := ⟨x.stem,g,x.cas,x.count⟩

def selection : Pass Input Gender Nominal.Request where
  accepts := Domain
  allows x g q := Domain x ∧ Allowed x.reading g ∧ q = request x g
  run x := (genders x).map fun g => (g,request x g)
  checked x g q := by
    simp only [List.mem_map,Prod.mk.injEq,genders_iff]
    constructor
    · rintro ⟨_,⟨d,a⟩,rfl,rfl⟩
      exact ⟨d,a,rfl⟩
    · rintro ⟨d,a,rfl⟩
      exact ⟨g,⟨d,a⟩,rfl,rfl⟩
  progress x := by
    constructor
    · intro d
      obtain ⟨g,h⟩ := available x.reading
      exact ⟨g,request x g,d,h,rfl⟩
    · rintro ⟨_,_,d,_⟩
      exact d

theorem parsed (r : Reading) : Retroflex.base? (citation r) = some (base r) := by
  cases r with
  | aquatic w | treasure w => cases w <;> decide +kernel
  | _ => decide +kernel

theorem feeds : selection.Feeds (Nominal.grammar false) := by
  rintro x g q ⟨⟨e,p⟩,_,rfl⟩
  change Nominal.Domain (request x g)
  have b : Retroflex.base? x.stem = some (base x.reading) := e.symm ▸ parsed x.reading
  exact ⟨⟨base x.reading,(Nominal.parse_iff ..).mp b⟩,p⟩

def grammar := selection.chain (Nominal.grammar false) feeds

abbrev History := Gender × Nominal.Request × Nominal.History

/-- The index, actual affixed form, competition decision, pre-pause
state, pause spelling and nasal scan are all checked on the same gender. -/
-- connects: Panini.Certified.LexicalNumber | Panini.Whole.Nominal | histories | A lexical reading feeds exactly its permitted short-a inflection histories, with no change of gender mid-derivation.
theorem histories (x : Input) (g : Gender) (q : Nominal.Request)
    (h : Nominal.History) (w : String) :
    ((g,q,h),w) ∈ grammar.run x ↔
      Domain x ∧ Allowed x.reading g ∧ q = request x g ∧ Nominal.Licenses q h w := by
  rw [Pass.checked]
  change (Domain x ∧ Allowed x.reading g ∧ q = request x g) ∧
    Nominal.Licenses q h w ↔ _
  simp only [and_assoc]

theorem continues (x : Input) (g : Gender) (d : Domain x) (a : Allowed x.reading g) :
    ∃ h w, ((g,request x g,h),w) ∈ grammar.run x :=
  selection.continues (Nominal.grammar false) feeds
    ((selection.checked ..).mpr ⟨d,a,rfl⟩)

theorem productive (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

def generate (x : Input) : List (Gender × String) :=
  (grammar.run x).map fun t => (t.1.1,t.2)

def words (x : Input) := (generate x).map Prod.snd

theorem generated (x : Input) :
    generate x = (genders x).flatMap fun g =>
      ((Nominal.grammar false).outputs (request x g)).map (fun w => (g,w)) := by
  simp [generate,grammar,Pass.chain,selection,Pass.outputs,List.map_flatMap,
    List.flatMap_map,Function.comp_def]

def column (k : Nat) : Count := if k = 1 then .sg else if k = 2 then .du else .pl

theorem numbered {k : Nat} (p : 0 < k) : Nominal.Numbered k (column k) := by
  unfold column
  split
  · assumption
  split
  · assumption
  change 3 ≤ k
  omega

theorem forms (x : Input) (g : Gender) (d : Domain x) :
    (Nominal.grammar false).outputs (request x g) =
      Paradigm.forms (base x.reading) g x.cas (column x.count) := by
  have b : Retroflex.base? x.stem = some (base x.reading) := d.1.symm ▸ parsed x.reading
  have n := (Nominal.column ..).mpr (numbered d.2)
  rw [Nominal.agreement]
  simp [request,Paradigm.derive?,b,n]

/-- A second characterization, with no intermediate certification
objects. The paradigm computes its own ending, contact and pause data. -/
-- connects: Panini.Certified.LexicalNumber | Panini.Whole.Nominal | exact | Resolve the sense first, then recover every permitted spelling, preserving gender even in syncretic cells.
theorem exact (x : Input) (g : Gender) (w : String) :
    (g,w) ∈ generate x ↔ Domain x ∧ Allowed x.reading g ∧
      w ∈ Paradigm.forms (base x.reading) g x.cas (column x.count) := by
  rw [generated]
  simp only [List.mem_flatMap,List.mem_map,Prod.mk.injEq,genders_iff]
  constructor
  · rintro ⟨_,⟨d,a⟩,_,m,rfl,rfl⟩
    exact ⟨d,a,by rwa [forms _ _ d] at m⟩
  · rintro ⟨d,a,m⟩
    exact ⟨g,⟨d,a⟩,w,by rwa [forms _ _ d],rfl,rfl⟩

theorem words_iff (x : Input) (w : String) :
    w ∈ words x ↔ ∃ g, (g,w) ∈ generate x := by
  simp [words,List.mem_map]

/-- Two candidates, each with at most two pause variants. Both
stages are total and finite, with no feedback to sense selection. -/
theorem bounded (x : Input) : (generate x).length ≤ 4 := by
  have lim (l : List Gender) (ok : ∀ g ∈ l, g ∈ genders x) :
      (l.flatMap fun g => ((Nominal.grammar false).outputs (request x g)).map
          (fun w => (g,w))).length ≤ 2 * l.length := by
    induction l with
    | nil => simp
    | cons g gs ih =>
      have d := ((genders_iff x g).mp (ok g List.mem_cons_self)).1
      have t := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
      rw [List.flatMap_cons,List.length_append,List.length_map,forms _ _ d,
        Paradigm.alternatives,List.length_cons]
      split <;> omega
  rw [generated]
  refine Nat.le_trans (lim (genders x) (fun _ h => h)) ?_
  have k : (genders x).length ≤ 2 := by
    unfold genders
    split
    · exact List.length_filter_le _ _
    · decide
  omega

/-- The cells in which gender is audible in these two paradigms. -/
def Distinct (c : Case) (k : Nat) := c = .nom ∨ (c = .acc ∧ k ≠ 1)

/-- In a differentiating cell even a *single* shared spelling is
impossible. Unequal lists by themselves would not imply this. -/
theorem shared {b w : String} {c : Case} {k : Nat}
    (m : w ∈ Paradigm.forms b .neuter c (column k)) :
    w ∈ Paradigm.forms b .masc c (column k) ↔ ¬ Distinct c k := by
  have sg : column k = .sg ↔ k = 1 := by
    unfold column
    split
    · simp_all
    · split <;> simp_all
  have equal : Paradigm.forms b .masc c (column k) =
      Paradigm.forms b .neuter c (column k) ↔ ¬ Distinct c k := by
    rw [Paradigm.gender_agreement_iff,sg]
    cases c <;> simp [Distinct]
  rw [← equal]
  constructor
  · intro a
    by_cases h : c = .abl ∧ column k = .sg
    · exact equal.mpr (by simp [Distinct,h.1])
    have one (g : Gender) (u : w ∈ Paradigm.forms b g c (column k)) :
        Paradigm.forms b g c (column k) = [w] := by
      have l := Paradigm.alternatives b g c (column k)
      rw [if_neg h] at l
      obtain ⟨v,e⟩ := List.length_eq_one_iff.mp l
      rw [e,List.mem_singleton] at u
      exact u.symm ▸ e
    exact (one .masc a).trans (one .neuter m).symm
  · intro e
    rwa [e]

-- connects: Panini.Certified.LexicalNumber | Panini.Grammar.Paradigm | ambiguity_iff | Two genuine gender paths reach the very same word exactly for a free reading in a nondifferentiating cell.
theorem ambiguity_iff (x : Input) :
    (∃ w, (Gender.masc,w) ∈ generate x ∧ (Gender.neuter,w) ∈ generate x) ↔
      Domain x ∧ Free x.reading ∧ ¬ Distinct x.cas x.count := by
  constructor
  · rintro ⟨w,a,b⟩
    obtain ⟨d,u,m⟩ := (exact ..).mp a
    obtain ⟨_,v,n⟩ := (exact ..).mp b
    exact ⟨d,(both_iff _).mp ⟨u,v⟩,(shared n).mp m⟩
  · rintro ⟨d,f,h⟩
    have p := (both_iff _).mpr f
    have n := Paradigm.form_mem (base x.reading) .neuter x.cas (column x.count)
    exact ⟨_,(exact ..).mpr ⟨d,p.1,(shared n).mpr h⟩,(exact ..).mpr ⟨d,p.2,n⟩⟩

def water (t : WaterWord) (c : Case) (k : Nat) : Input :=
  ⟨waterBase t ++ "a",.aquatic t,c,k⟩

def wealth (t : WaterWord) (c : Case) (k : Nat) : Input :=
  ⟨waterBase t ++ "a",.treasure t,c,k⟩

theorem water_iff (t : WaterWord) (c : Case) (k : Nat) (w : String) :
    w ∈ words (water t c k) ↔ 0 < k ∧
      (w ∈ Paradigm.forms (waterBase t) .masc c (column k) ∨
       w ∈ Paradigm.forms (waterBase t) .neuter c (column k)) := by
  rw [words_iff]
  have allowed (g : Gender) : Allowed (.aquatic t) g :=
    .inl (.inr (.inr (.inl ⟨t,rfl⟩)))
  simp only [exact,water,Domain,citation,base,allowed,true_and]
  constructor
  · rintro ⟨g,p,m⟩
    cases g
    · exact ⟨p,.inl m⟩
    · exact ⟨p,.inr m⟩
  · rintro ⟨p,m|m⟩
    · exact ⟨.masc,p,m⟩
    · exact ⟨.neuter,p,m⟩

theorem wealth_iff (t : WaterWord) (c : Case) (k : Nat) (w : String) :
    w ∈ words (wealth t c k) ↔
      0 < k ∧ w ∈ Paradigm.forms (waterBase t) .masc c (column k) := by
  rw [words_iff]
  simp [exact,wealth,Domain,citation,base,Allowed,Free]

/-- Change only the reading. Every treasure form survives. The
aquatic reading adds a word exactly in the nominative and in the
non-singular accusative. This also handles zero-count rejection. -/
-- connects: Panini.Certified.LexicalNumber | Panini.Grammar.Paradigm | sense_difference | Compare the full spelling sets for the two padma and śaṅkha readings across all cases and counts.
theorem sense_difference (t : WaterWord) (c : Case) (k : Nat) :
    (∀ w ∈ words (wealth t c k), w ∈ words (water t c k)) ∧
    ((∃ w ∈ words (water t c k), w ∉ words (wealth t c k)) ↔
      0 < k ∧ Distinct c k) := by
  constructor
  · intro w h
    obtain ⟨p,m⟩ := (wealth_iff ..).mp h
    exact (water_iff ..).mpr ⟨p,.inl m⟩
  constructor
  · rintro ⟨w,a,b⟩
    obtain ⟨p,u⟩ := (water_iff ..).mp a
    have f : w ∉ Paradigm.forms (waterBase t) .masc c (column k) :=
      fun m => b ((wealth_iff ..).mpr ⟨p,m⟩)
    exact ⟨p,Classical.byContradiction (fun ns => f ((shared (u.resolve_left f)).mpr ns))⟩
  · rintro ⟨p,d⟩
    have n := Paradigm.form_mem (waterBase t) .neuter c (column k)
    exact ⟨_,(water_iff ..).mpr ⟨p,.inr n⟩,
      fun b => (shared n).mp ((wealth_iff ..).mp b).2 d⟩

theorem direct_contrast :
    words (water .padma .nom 1) = ["padmaḥ","padmam"] ∧
    words (wealth .padma .nom 1) = ["padmaḥ"] ∧
    words (water .shankha .acc 4) = ["śaṅkhān","śaṅkhāni"] ∧
    words (wealth .shankha .acc 4) = ["śaṅkhān"] := by decide +kernel

theorem hidden_and_visible :
    generate (water .padma .acc 1) = [(.masc,"padmam"),(.neuter,"padmam")] ∧
    generate (wealth .padma .acc 1) = [(.masc,"padmam")] ∧
    words ⟨"dharma",.apurva,.nom,3⟩ = ["dharmāḥ"] ∧
    words ⟨"dharma",.means,.nom,3⟩ = ["dharmāṇi"] := by decide +kernel

theorem full_bound_and_rejection :
    generate ⟨"gomaya",.gomaya,.abl,1⟩ =
      [(.masc,"gomayāt"),(.masc,"gomayād"),(.neuter,"gomayāt"),(.neuter,"gomayād")] ∧
    generate ⟨"padma",.aquatic .shankha,.nom,1⟩ = [] ∧
    generate ⟨"padma",.aquatic .padma,.nom,0⟩ = [] ∧
    (Gender.neuter,"padmam") ∉ generate (wealth .padma .nom 1) := by decide +kernel

end Panini.Whole.GroupGender
