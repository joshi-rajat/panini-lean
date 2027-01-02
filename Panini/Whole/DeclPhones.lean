import Panini.Whole.DeclCode
import Panini.Whole.BodyCount

/-!
# One phone realization after an initial short a

Use the precomposed spellings of Grammar.Phonemes, with the two-character
tokens classified in BodyCount.pair_iff. Only one spelling witness is
needed here. Take every available digraph, with one recursive call on
the unconsumed characters. The choice carries no claim about boundaries
in the original analysis. In particular, set aside the short a *before*
decoding the rest, even when the next letter is i or u.

DeclCode supplies the comparison forms. Their core and adverb remainder
always have phone spellings. The rest of the base can obstruct realization,
since the alphabet of Integration.Nasal.iast omits ṃ.
-/

namespace Panini.Whole.DeclPhones
open Batch Grammar Integration
open B126 (Form)
open Phonemes (token? token_iff to126 from126)
open Paradigm (Gender)
open B063 (Case Count)
open DrinkGrade (Cue)

private def scan : List Char → Option Form
  | [] => some []
  | [a] => (token? [a]).map fun p => [to126 p]
  | a :: b :: cs =>
    match token? [a,b] with
    | some p => (scan cs).map (to126 p :: ·)
    | none => (token? [a]).bind fun p => (scan (b :: cs)).map (to126 p :: ·)

def choose (s : String) : Option Form := scan s.data

theorem known_spell (xs : Form) : BodyCount.known (Ru.spell xs) = true := by
  have h := BodyCount.known_text (BodyCount.toBody (xs.map from126))
  change BodyCount.known (Nasal.spell (BodyCount.toStem _)) = true at h
  rwa [BodyCount.toStem_toBody] at h

private theorem prepend {p : B163.Phone} {ds : List Char} (e : token? ds = some p) (xs : Form) :
    (Ru.spell (to126 p :: xs)).data = ds ++ (Ru.spell xs).data := by
  have f : from126 (to126 p) = p := by cases p <;> rfl
  simp only [Ru.spell,Phonemes.spell_data,List.map_cons,List.flatMap_cons,f,
    (token_iff ..).mp e]

private theorem scan_ok : ∀ cs xs, scan cs = some xs →
    (Ru.spell xs).data = cs ∧ xs.length + BodyCount.count cs = cs.length
  | [],xs,h => by
    simp only [scan,Option.some.injEq] at h
    subst xs
    exact ⟨rfl,rfl⟩
  | [a],xs,h => by
    rw [scan,Option.map_eq_some'] at h
    obtain ⟨p,e,rfl⟩ := h
    exact ⟨prepend e [],rfl⟩
  | a :: b :: cs,xs,h => by
    rw [scan] at h
    split at h
    · rename_i p e
      obtain ⟨ys,k,rfl⟩ := Option.map_eq_some'.mp h
      obtain ⟨s,n⟩ := scan_ok cs ys k
      have t : BodyCount.pair a b = true := Option.isSome_iff_exists.mpr ⟨_,e⟩
      have d : BodyCount.count (b :: cs) = BodyCount.count cs := by
        cases cs with
        | nil => rfl
        | cons c cs => rw [BodyCount.count,BodyCount.disjoint t c]; simp
      refine ⟨by rw [prepend e,s]; rfl,?_⟩
      rw [BodyCount.count,d,if_pos t]
      simp only [List.length_cons]
      omega
    · rename_i e
      obtain ⟨p,f,k⟩ := Option.bind_eq_some.mp h
      obtain ⟨ys,l,rfl⟩ := Option.map_eq_some'.mp k
      obtain ⟨s,n⟩ := scan_ok (b :: cs) ys l
      have t : BodyCount.pair a b = false := by rw [BodyCount.pair,e]; rfl
      refine ⟨by rw [prepend f,s]; rfl,?_⟩
      rw [BodyCount.count,t]
      simp only [List.length_cons] at n ⊢
      simp
      omega

theorem spell {s : String} {xs : Form} (h : choose s = some xs) : Ru.spell xs = s :=
  String.ext (scan_ok s.data xs h).1

/-- The result saves exactly one phone for each available digraph. -/
theorem length {s : String} {xs : Form} (h : choose s = some xs) :
    xs.length + BodyCount.digraphs s = s.data.length :=
  (scan_ok s.data xs h).2

private theorem complete : ∀ cs, cs.all BodyCount.letter = true → (scan cs).isSome = true
  | [],_ => rfl
  | [a],h => by simpa [scan,BodyCount.letter] using h
  | a :: b :: cs,h => by
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [scan]
    split
    · have k := h.2
      rw [List.all_cons,Bool.and_eq_true] at k
      simpa using complete cs k.2
    · obtain ⟨p,e⟩ := Option.isSome_iff_exists.mp h.1
      simpa [e] using complete (b :: cs) h.2

theorem exists_iff (s : String) : (choose s).isSome = true ↔ BodyCount.known s = true := by
  refine ⟨fun h => ?_,complete s.data⟩
  obtain ⟨xs,k⟩ := Option.isSome_iff_exists.mp h
  rw [← spell k,known_spell]

theorem realizable (s : String) : (∃ xs, Ru.spell xs = s) ↔ BodyCount.known s = true := by
  refine ⟨?_,fun h => ?_⟩
  · rintro ⟨xs,rfl⟩
    exact known_spell xs
  · obtain ⟨xs,k⟩ := Option.isSome_iff_exists.mp ((exists_iff s).mpr h)
    exact ⟨xs,spell k⟩

theorem known_append (s t : String) :
    BodyCount.known (s ++ t) = (BodyCount.known s && BodyCount.known t) := by
  simp only [BodyCount.known,String.data_append,List.all_append]

theorem core_known {live : Bool} {g : Gender} {c : Case} {n : Count} {t : String}
    (h : t ∈ DeclCode.core live g c n) : BodyCount.known t = true := by
  revert t
  cases live <;> cases g <;> cases c <;> cases n <;> decide +kernel

theorem tail_known (q : Cue) : BodyCount.known (DrinkGrade.tail q) = true := by
  cases q <;> decide +kernel

variable {b : String} {g : Gender} {c : Case} {n : Count} {q : Cue} {w : String}

theorem form_known (h : w ∈ DeclCode.forms b g c n q) :
    BodyCount.known w = BodyCount.known b := by
  obtain ⟨t,k,rfl⟩ := (DeclCode.form_iff ..).mp h
  simp only [known_append,core_known k,tail_known,Bool.and_true]

private theorem cut (h : w ∈ DeclCode.forms ("a" ++ b) g c n q) :
    w = "a" ++ String.mk w.data.tail ∧
      BodyCount.known (String.mk w.data.tail) = BodyCount.known b := by
  obtain ⟨t,k,rfl⟩ := (DeclCode.form_iff ..).mp h
  simp only [String.append_assoc]
  refine ⟨rfl,?_⟩
  change BodyCount.known (b ++ (t ++ DrinkGrade.tail q)) = _
  simp only [known_append,core_known k,tail_known,Bool.and_true]

theorem form_iff (h : w ∈ DeclCode.forms ("a" ++ b) g c n q) :
    (∃ xs, choose (String.mk w.data.tail) = some xs ∧ w = "a" ++ Ru.spell xs) ↔
      BodyCount.known b = true := by
  rw [← (cut h).2,← exists_iff,Option.isSome_iff_exists]
  exact ⟨fun ⟨xs,e,_⟩ => ⟨xs,e⟩,fun ⟨xs,e⟩ => ⟨xs,e,by rw [spell e]; exact (cut h).1⟩⟩

theorem form (hb : BodyCount.known b = true) (h : w ∈ DeclCode.forms ("a" ++ b) g c n q) :
    ∃ xs, choose (String.mk w.data.tail) = some xs ∧ w = "a" ++ Ru.spell xs :=
  (form_iff h).mpr hb

/-- Even an arbitrary segmentation of the rest has the same prerequisite. -/
theorem any_form_iff (h : w ∈ DeclCode.forms ("a" ++ b) g c n q) :
    (∃ xs, w = "a" ++ Ru.spell xs) ↔ BodyCount.known b = true := by
  constructor
  · rintro ⟨xs,e⟩
    have k := (cut h).2
    rw [e] at k
    exact k.symm.trans (known_spell xs)
  · intro hb
    obtain ⟨xs,_,e⟩ := form hb h
    exact ⟨xs,e⟩

theorem controls :
    choose "" = some [] ∧ choose "aikhṭhau" = some [.p .ai,.p .kh,.p .«ṭh»,.p .au] ∧
    choose "aṃ" = none ∧ choose "aḥ" = none ∧
    "aotra" ∈ DeclCode.forms ("a" ++ "") .masc .nom .sg .place ∧
    choose (String.mk "aotra".data.tail) = some [.p .o,.p .t,.p .r,.p .a] ∧
    "aṃotra" ∈ DeclCode.forms ("a" ++ "ṃ") .masc .nom .sg .place ∧
    choose (String.mk "aṃotra".data.tail) = none := by
  decide +kernel

end Panini.Whole.DeclPhones
