import Panini.Batch.B082
import Panini.Batch.B126
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B173
import Panini.Batch.B175
import Panini.Batch.B197
import Panini.Batch.B200
import Panini.Derivation.Feminine
import Panini.Derivation.InitialCompounds
import Panini.Derivation.Regional
import Panini.Grammar.Paradigm

/-!
# What is found there? From a locative relation to a derived word

The common input specifies a nominal or compound analysis, an outer
case and the referent of the derivative. The input alphabet for the
executable phonology is SLP1. The selector and the output use IAST.
We test selected regular and exceptional members of the commentary
lists, with preanalysed compounds whose two members concatenate without
additional sandhi. Internal pada-edge vṛddhi exceptions, accent, and
independent extensions to the gaṇas are outside this model. In particular,
only the pari + hanu example of the special ñya branch is realized here.
Absence from this fragment is not a global prohibition.

The referring expressions include sounds, articles of adornment and
other entities. Only the ornament examples use feminine ṭāp, with both direct cases. Other
output slots are masculine or neuter nominatives at pause. The two
anatomical readings are external semantic facts, never inferred by a
substring search. Numbering follows the project's pinned text.

Kāśikā, Nyāsa and Bālamanoramā:
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.53.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.54.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.55.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.56.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.57.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.58.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.59.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.60.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.61.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.62.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.63.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.64.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.65.htm
-/

namespace Panini.Derivation.ResidentForms

open Batch Grammar
open B082 (Affix Case Referent Compound)
open B063 (Count)

def glyph : Char → String
  | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'f' => "ṛ" | 'E' => "ai" | 'O' => "au"
  | 'D' => "dh" | 'B' => "bh" | 'T' => "th" | 'w' => "ṭ" | 'W' => "ṭh" | 'q' => "ḍ"
  | 'z' => "ṣ" | 'S' => "ś" | 'R' => "ṇ" | 'N' => "ṅ" | 'M' => "ṃ"
  | 'K' => "kh" | 'G' => "gh" | 'C' => "ch" | 'Y' => "ñ"
  | c => String.singleton c

def iast : List Char → String
  | [] => ""
  | x :: xs => glyph x ++ iast xs

theorem iast_append (xs ys : List Char) : iast (xs ++ ys) = iast xs ++ iast ys := by
  induction xs with
  | nil => simp [iast]
  | cons x xs ih => simp [iast, ih, String.append_assoc]

inductive Source where
  | noun (s : String) (part : Bool)
  | verb (s : String)
  | pair (kind : Compound) (p q : String)
  deriving DecidableEq, Repr

def Source.analysis : Source → B082.Base
  | .noun s part => .nominal (iast s.data) part
  | .verb s => .finiteVerb (iast s.data)
  | .pair k p q => .compound k (iast p.data) (iast q.data)

def Source.letters : Source → List Char
  | .noun s _ | .verb s => s.data
  | .pair _ p q => p.data ++ q.data

def mark : Affix → B170.Marker
  | .«aṇ» => .nit
  | .«ḍhañ» | .«ñya» | .«ṭhañ» | .«vuñ» => .nyit
  | _ => .plain

def ending (xs : List Char) : Affix → List Char
  | .yat | .«ñya» => ['y', 'a']
  | .«ḍhañ» => B159.expandInitial ['Q', 'a']
  | .cha => B159.expandInitial ['C', 'a']
  | .kha => B159.expandInitial ['K', 'a']
  | .«ṭhañ» => B173.thaSuffix (String.mk xs) "" ['W', 'a']
  | .kan => ['k', 'a']
  | .«aṇ» => ['a']
  | .vun | .«vuñ» => B159.glideAffix true ['v', 'u']

/-- Apply the bha edits on the vowel- and y-initial paths. Only kan
retains the final short a before its affixal k. The guṇa output o is
intermediate before ñya. -/
def body (xs : List Char) (a : Affix) : List Char :=
  let y := B170.strengthen (.taddhita (mark a) false) xs
  if a = .kan then y else
    let z := B158.nEdit (.tad .other) y
    B158.aiEdit (.tad .other) (B158.uEdit (.tad .other) z)

/-- A y-initial affix is explicitly tagged as such. The second test
handles the n of kha's substituted exponent inside a single pada. -/
def join (xs suffix : List Char) : List Char :=
  match suffix with
  | ['y', 'a'] =>
    if xs.getLast? = some 'o' then
      let joined := B126.junction true ⟨.internal, .nominal, some 0⟩ [] (.p .o) (.p .y) [.p .a]
      xs.dropLast ++ (joined.head?.getD []).map (fun x => B175.code x.radical)
    else xs ++ suffix
  | ['I', 'n', 'a'] => xs ++ ['I', B197.inPada (xs ++ ['I']), 'a']
  | _ => xs ++ suffix

def form (xs : List Char) (a : Affix) : List Char :=
  join (body xs a) (ending xs a)

def stems (b : Source) (c : Case) (r : Referent) : List (Affix × String) :=
  (B082.select b.analysis c (.present r)).map fun a => (a, iast (form b.letters a))

def words (b : Source) (c : Case) (r : Referent) (g : Paradigm.Gender)
    (n : Count) : List (Affix × String) :=
  (stems b c r).flatMap fun x =>
    if x.1 = .kan then [] else
      (Paradigm.forms (x.2.dropRight 1) g .nom n).map (x.1, ·)

theorem realizes (b : Source) (c : Case) (r : Referent) (a : Affix) (s : String) :
    (a,s) ∈ stems b c r ↔ a ∈ B082.select b.analysis c (.present r) ∧
      iast (form b.letters a) = s := by
  simp [stems, and_assoc, and_left_comm]

theorem word_iff (b : Source) (c : Case) (r : Referent) (a : Affix) (g : Paradigm.Gender)
    (n : Count) (w : String) :
    (a,w) ∈ words b c r g n ↔ a ∈ B082.select b.analysis c (.present r) ∧
      a ≠ .kan ∧ w ∈ Paradigm.forms ((iast (form b.letters a)).dropRight 1) g .nom n := by
  rw [words, List.mem_flatMap]
  constructor
  · rintro ⟨⟨a',s⟩, hs, h⟩
    obtain ⟨ha, rfl⟩ := (realizes ..).mp hs
    split at h
    · contradiction
    · obtain ⟨w', hw, he⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨ha, by assumption, hw⟩
  · rintro ⟨ha, hk, hw⟩
    exact ⟨(a,_), (realizes ..).mpr ⟨ha, rfl⟩, by simp [hk, hw]⟩

def neuter (b : Source) : List String :=
  (words b .loc .other .neuter .sg).map Prod.snd

-- coverage: 4.3.53 | town | Mathurā in the locative presence relation has the same unaccented stem as the independently licensed birth derivative.
-- connects: Panini.Batch.B082 | Panini.Derivation.Regional | town | Compare the locative aṇ stem through the new renderer with the two readings of Regional.
theorem town (t : Regional.Target) :
    stems (.noun "maTurA" false) .loc .other = [(.«aṇ», "māthura")] ∧
    (Regional.forms .mathura t .bornIn .locative).map (fun s => iast s.data) =
      (stems (.noun "maTurA" false) .loc .other).map Prod.snd ∧
    (Regional.forms .mathura t .presentIn .locative).map (fun s => iast s.data) =
      (stems (.noun "maTurA" false) .loc .other).map Prod.snd ∧
    neuter (.noun "sruGna" false) = ["sraughnam"] ∧
    stems (.noun "maTurA" false) .gen .other = [] := by
  rw [(Regional.town_control t).2.2.1, (Regional.town_control t).2.2.2]
  decide

-- coverage: 4.3.54 | ordinary_yat | Uncompounded diś and varga use ungraded yat.
-- coverage: 4.3.55 | ordinary_yat | The same ungraded suffix appears on danta, karṇa and oṣṭha in the ordinary anatomical reading.
theorem ordinary_yat :
    [Source.noun "diS" false, .noun "varga" false, .noun "danta" true,
     .noun "karRa" true, .noun "ozWa" true].map neuter =
    [["diśyam"], ["vargyam"], ["dantyam"], ["karṇyam"], ["oṣṭhyam"]] := by decide

-- coverage: 4.3.56 | drti | Six nominals yield eya after initial strengthening, including the nominal asti. The homographic verb fails to enter.
-- connects: Panini.Batch.B082 | Panini.Batch.B159 | drti | The ḍhañ selection uses the actual ḍh to ey substitution on each nominal.
theorem drti :
    [Source.noun "dfti" false, .noun "kukzi" true, .noun "kalaSi" false,
     .noun "vasti" false, .noun "asti" false, .noun "ahi" false, .verb "asti"].map neuter =
      [["dārteyam"], ["kaukṣeyam"], ["kālaśeyam"], ["vāsteyam"],
       ["āsteyam"], ["āheyam"], []] := by decide

-- coverage: 4.3.57 | two_griva | Both grīvā suffixes displace ordinary body-part yat, and their stems remain distinguishable.
-- connects: Panini.Batch.B082 | Panini.Batch.B170 | two_griva | The same initial ai survives two separately marked derivations.
theorem two_griva :
    stems (.noun "grIvA" true) .loc .other = [(.«aṇ», "graiva"), (.«ḍhañ», "graiveya")] ∧
    neuter (.noun "grIvA" true) = ["graivam", "graiveyam"] ∧
    (.yat, "grīvya") ∉ stems (.noun "grIvA" true) .loc .other := by decide

-- coverage: 4.3.58 | depth | The simple gambhīra takes ñya, inducing vṛddhi in contrast to ordinary yat.
theorem depth :
    neuter (.noun "gamBIra" false) = ["gāmbhīryam"] ∧
    iast (form "gamBIra".data .yat) = "gambhīrya" := by decide


/-! ## The last member varga

The phonological calculation does not need to inspect the first
member of the compound. The r of varga itself triggers ṇatva through
g and long ī. In the inverse comparison we consider two readings only,
sound and other, each subject to its own semantic appropriateness.
-/

private theorem lastA (xs : List Char) :
    B158.aiEdit (.tad .other)
      (B158.uEdit (.tad .other) (B158.nEdit (.tad .other) (xs ++ ['a']))) = xs := by
  have hn : B158.nEdit (.tad .other) (xs ++ ['a']) = xs ++ ['a'] := by
    simp [B158.nEdit]
  have hu : B158.uEdit (.tad .other) (xs ++ ['a']) = xs ++ ['a'] := by
    simp [B158.uEdit]
  rw [hn,hu]
  exact (B158.ai_loss _ 'a' (by decide) _).1

-- coverage: 8.4.2 | members | The r of varga reaches the n introduced by kha across g and ī, irrespective of the preceding member.
-- connects: Panini.Batch.B159 | Panini.Batch.B197 | members | The nasal of the expanded kha is reached within the common varga ending.
theorem members (xs : List Char) :
    form (xs ++ "varga".data) .cha = xs ++ "vargIya".data ∧
    form (xs ++ "varga".data) .yat = xs ++ "vargya".data ∧
    form (xs ++ "varga".data) .kha = xs ++ "vargIRa".data := by
  have ht : (xs ++ "varga".data) = (xs ++ "varg".data) ++ ['a'] := by
    rw [List.append_assoc]; rfl
  have hb : body (xs ++ "varga".data) .cha = xs ++ "varg".data := by
    rw [ht]
    exact lastA _
  have hk : body (xs ++ "varga".data) .kha = xs ++ "varg".data := hb
  have hy : body (xs ++ "varga".data) .yat = xs ++ "varg".data := hb
  have nr : B197.inPada ((xs ++ "varg".data) ++ ['I']) = 'R' := by
    rw [List.append_assoc]
    have h := B197.interveners (xs ++ ['v','a']) ['g','I'] 'r' (by decide) (by decide)
    rw [List.append_assoc] at h
    exact h
  have notO : (xs ++ "varg".data).getLast? ≠ some 'o' := by
    simp [show "varg".data = ['v','a','r','g'] from rfl]
  unfold form
  rw [hb, hy, hk]
  change (xs ++ "varg".data) ++ ['I','y','a'] = _ ∧
    (if (xs ++ "varg".data).getLast? = some 'o' then _ else
      (xs ++ "varg".data) ++ ['y','a']) = _ ∧
    (xs ++ "varg".data) ++ ['I', B197.inPada ((xs ++ "varg".data) ++ ['I']), 'a'] = _
  rw [if_neg notO, nr, List.append_assoc, List.append_assoc, List.append_assoc]
  exact ⟨rfl, rfl, rfl⟩

def family (p : String) : Source := .pair .ordinary p "varga"

-- coverage: 4.3.63 | family_stems | Cha always survives for a compound ending in varga, unlike unqualified varga itself.
-- coverage: 4.3.64 | family_stems | A non-sound referent also allows yat and kha with two different realized stems.
-- connects: Panini.Batch.B082 | Panini.Batch.B197 | family_stems | Derive the full triple for non-sounds with retroflex ṇ in just the kha exponent.
theorem family_stems (p : String) (r : Referent) :
    stems (family p) .loc r =
      [(.cha, iast p.data ++ "vargīya")] ++
      if r = .speechSound then []
      else [(.yat, iast p.data ++ "vargya"), (.kha, iast p.data ++ "vargīṇa")] := by
  have hb : (family p).analysis = .compound .ordinary (iast p.data) "varga" := rfl
  have hl : (family p).letters = p.data ++ "varga".data := rfl
  rw [stems, hb, B082.vargaOptions, hl]
  obtain ⟨hc,hy,hk⟩ := members p.data
  split <;> simp only [List.map_cons, List.map_nil, hc, hy, hk, iast_append] <;> rfl

def readings (b : Source) (r : Referent) (w : String) : List Affix :=
  ((stems b .loc r).filter (fun x => decide (x.2 = w))).map Prod.fst

theorem readings_iff (b : Source) (r : Referent) (w : String) (a : Affix) :
    a ∈ readings b r w ↔
      a ∈ B082.select b.analysis .loc (.present r) ∧ iast (form b.letters a) = w := by
  rw [← realizes]
  simp [readings, List.mem_filter, Prod.exists]

private theorem cancel (p x y : String) : (p ++ x = p ++ y) ↔ x = y := by
  constructor
  · intro h
    have e := congrArg String.data h
    simp only [String.data_append] at e
    exact congrArg String.mk (List.append_cancel_left e)
  · rintro rfl
    rfl

/-- Return both referent hypotheses rather than selecting the first.
The īya form alone leaves the distinction unresolved. -/
def familyReadings (p w : String) : List (Referent × Affix) :=
  ([.speechSound, .other] : List Referent).flatMap fun r =>
    (readings (family p) r w).map (r, ·)

theorem family_inverse (p : String) :
    familyReadings p (iast p.data ++ "vargīya") = [(.speechSound, .cha), (.other, .cha)] ∧
    familyReadings p (iast p.data ++ "vargya") = [(.other, .yat)] ∧
    familyReadings p (iast p.data ++ "vargīṇa") = [(.other, .kha)] ∧
    familyReadings p (iast p.data ++ "vargīna") = [] := by
  simp [familyReadings, readings, family_stems, cancel]

/-- The stop row of the designated sound fixes the first member.
Nonmembers of the five rows provide no such designation. -/
def rowName (p : B200.Place) := String.mk [B175.code (B200.stop p false false), 'a']

def soundLabel (phon : Sound) : List String :=
  (B200.varga phon).toList.flatMap fun p =>
    ((stems (family (rowName p)) .loc .speechSound).map Prod.snd)

def label (p : B200.Place) := iast (rowName p).data ++ "vargīya"

-- connects: Panini.Batch.B200 | Panini.Batch.B082 | row_iff | A technical class word identifies exactly one of the five stop rows, retaining all five members as possible sources.
theorem row_iff (phon : Sound) (p : B200.Place) :
    label p ∈ soundLabel phon ↔ B200.varga phon = some p := by
  unfold soundLabel
  cases B200.varga phon with
  | none => simp
  | some q => cases p <;> cases q <;> decide

theorem whole_row (p : B200.Place) (voice breath : Bool) :
    soundLabel (B200.stop p voice breath) = [label p] ∧
    soundLabel (B200.nasal p) = [label p] := by
  unfold soundLabel
  rw [B200.varga_stop, B200.varga_nasal]
  simp [family_stems, label]

theorem sound_controls :
    soundLabel .gh = ["kavargīya"] ∧ soundLabel .«ñ» = ["cavargīya"] ∧
    soundLabel .y = [] ∧
    words (family "vAsudeva") .loc .other .masc .sg =
      [(.cha, "vāsudevavargīyaḥ"), (.yat, "vāsudevavargyaḥ"), (.kha, "vāsudevavargīṇaḥ")] ∧
    words (family "ka") .loc .speechSound .masc .sg = [(.cha, "kavargīyaḥ")] := by decide


/-! ## Avyayībhāva and the source case of the compound

In the parihanu example the Nyāsa on 59 explicitly requires the two
steps u → o → av before y. For the two -grāma examples we use a
fifth-case exclusion with pari and a landmark near which something
lies with anu. These are specific licensed analyses. The inner case
is consumed in making the compound and need not be the outer locative.
The compound's adverbial citation ending is not a stem segment.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.146.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.11.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.14.htm
-/

-- coverage: 6.4.146 | before_ya | Final u receives guṇa before ñya in an ordinary taddhita context.
-- coverage: 6.1.79 | before_ya | The resulting nominal o expands to av before the suffixal y.
-- connects: Panini.Batch.B158 | Panini.Batch.B126 | before_ya | Pass the actual guṇa output to the y-junction while preserving arbitrary preceding material.
theorem before_ya (xs : List Char) :
    join (B158.uEdit (.tad .other) (xs ++ ['u'])) (ending (xs ++ ['u']) .«ñya») =
    xs ++ ['a','v','y','a'] := by
  rw [(B158.u_grade xs .other (by decide)).1]
  have h : (xs ++ ['o']).getLast? = some 'o' := by simp
  have hd : (xs ++ ['o']).dropLast = xs := by simp
  simp only [ending, join, h, if_true, hd]
  rfl

-- coverage: 4.3.59 | jaw | Pari + hanu in the designated compound class gives ñya with avya. Upakūla lies outside that list.
theorem jaw :
    body "parihanu".data .«ñya» = "pArihano".data ∧
    stems (.pair .avyayibhava "pari" "hanu") .loc .other = [(.«ñya», "pārihanavya")] ∧
    neuter (.pair .avyayibhava "pari" "hanu") = ["pārihanavyam"] ∧
    stems (.pair .ordinary "pari" "hanu") .loc .other = [] ∧
    neuter (.pair .avyayibhava "upa" "kUla") = ["aupakūlam"] := by decide

-- coverage: 4.3.60 | inside | Antar licenses ṭhañ in this compound class. Geha loses a, and veśman loses an, before ika.
-- connects: Panini.Batch.B158 | Panini.Batch.B173 | inside | The expanded exponent follows the edited āntarveśm and āntargeh bases.
theorem inside :
    neuter (.pair .avyayibhava "antar" "veSman") = ["āntarveśmikam"] ∧
    neuter (.pair .avyayibhava "antar" "geha") = ["āntargehikam"] ∧
    neuter (.pair .ordinary "antar" "geha") = [] := by decide

inductive Village where
  | exclusion | proximity
  deriving DecidableEq, Repr

def Village.first : Village → String
  | .exclusion => "pari" | .proximity => "anu"

def Village.result : Village → String
  | .exclusion => "pārigrāmikaḥ" | .proximity => "ānugrāmikaḥ"

/-- Reuse the case and compound selection functions before the
particular lexical work of InitialCompounds. The partner here is grāma. -/
def proposals (v : Village) (i : B018.Sup) (landmark : Bool) : List B019.Form :=
  match v with
  | .exclusion => InitialCompounds.ablative .pari .exclusion .pari .neither i
  | .proximity => InitialCompounds.oriented .anu .anu .near landmark i

def admissible (v : Village) (i : B018.Sup) (landmark : Bool) : Prop :=
  match v with
  | .exclusion => InitialCompounds.tag i = .abl
  | .proximity => InitialCompounds.tag i = .acc ∧ landmark = true

instance (v : Village) (i : B018.Sup) (m : Bool) : Decidable (admissible v i m) := by
  cases v <;> unfold admissible <;> infer_instance

def village (v : Village) (i : B018.Sup) (m : Bool) (c : Case) : List (Affix × String) :=
  (proposals v i m).flatMap fun
    | .joined .avyayibhava => words (.pair .avyayibhava v.first "grAma") c .other .masc .sg
    | _ => []

theorem initial (v : Village) (i : B018.Sup) (m : Bool) :
    proposals v i m = if admissible v i m then [.joined .avyayibhava, .phrase] else [] := by
  cases v with
  | exclusion => exact (InitialCompounds.exclusion .pari .neither {} i).1
  | proximity => exact (InitialCompounds.landmark .abhi .ganga { landmark := m } i).2.1

-- coverage: 4.3.61 | village_eq | The inner case and landmark test gate the avyayībhāva. Only the joined grāma form with outer locative receives ṭhañ.
-- connects: Panini.Derivation.InitialCompounds | Panini.Batch.B082 | village_eq | Discard the phrase option and apply the locative derivative only to the licensed compound.
theorem village_eq (v : Village) (i : B018.Sup) (m : Bool) (c : Case) :
    village v i m c = if admissible v i m ∧ c = .loc then
      [(.«ṭhañ», v.result)] else [] := by
  rw [village, initial]
  by_cases h : admissible v i m
  · simp only [h, if_true, true_and]
    cases v <;> cases c <;> rfl
  · simp [h]

theorem village_cases :
    village .exclusion 12 false .loc = [(.«ṭhañ», "pārigrāmikaḥ")] ∧
    village .proximity 3 true .loc = [(.«ṭhañ», "ānugrāmikaḥ")] ∧
    village .exclusion 3 true .loc = [] ∧
    village .proximity 12 true .loc = [] ∧
    village .proximity 3 false .loc = [] ∧
    village .proximity 3 true .nom = [] := by decide


/-! ## Anatomical exceptions

The words for the two ornaments supply the feminine reading. The
pre-k vowel belongs to the base and k belongs to the suffix. Change it
only after a direct āp has been selected, then run the feminine direct
cases. This separates morphological selection from the pre-k edit.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.44.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
-/

-- coverage: 4.3.62 | long_i | The tongue root and finger take cha rather than body-part yat. Both a and i are lost before the substituted īya.
-- connects: Panini.Batch.B159 | Panini.Batch.B158 | long_i | The cha expansion and bha edit give the same ending after two different stem vowels.
theorem long_i :
    neuter (.noun "jihvAmUla" true) = ["jihvāmūlīyam"] ∧
    neuter (.noun "aNguli" true) = ["aṅgulīyam"] ∧
    readings (.noun "aNguli" true) .other "aṅgulīya" = [.cha] ∧
    readings (.noun "aNguli" true) .other "aṅgulya" = [] := by decide

inductive Site where
  | ear | forehead
  deriving DecidableEq, Repr

def Site.base : Site → Source
  | .ear => .noun "karRa" true | .forehead => .noun "lalAwa" true

def Site.body : Site → String
  | .ear => "karṇik" | .forehead => "lalāṭik"

/-- The a-k-a window is read from the selected kan derivative. A bare
lexical k would not provide the suffix provenance required here. -/
def beforeAp (xs : List Char) (a : Affix) : List String :=
  let ys := form xs a
  let w := iast ys
  if a = .kan ∧ .extended w .tap ∈ B063.proposals .feminine (.regular w ['n']) then
    match ys.reverse with
    | 'a' :: k :: v :: rev =>
      let pre := iast rev.reverse
      let site : B173.Site :=
        { left := pre, vowel := v, next := k, inSuffix := (ending xs a).head? == some k }
      (B173.preK .variants site).map fun y => pre ++ iast [y,k]
    | _ => []
  else []

def ornaments (p : Site) (c : Case) (r : Referent) (d : B160.Direct) (n : B160.Count) :
    List String :=
  (B082.select p.base.analysis c (.present r)).flatMap fun a =>
    (beforeAp p.base.letters a).flatMap fun pre => Feminine.inflect pre .tap d n

-- coverage: 7.3.44 | before_ap | In the two kan formations a direct feminine ending changes a to i before suffixal k. A non-affixal k does not suffice.
-- connects: Panini.Batch.B063 | Panini.Batch.B173 | before_ap | Confirm ṭāp eligibility on the selected short-a derivative before applying the pre-k change.
theorem before_ap (p : Site) :
    beforeAp p.base.letters .kan = [p.body] ∧
    B173.preK .variants {left := p.body, inSuffix := false} = ['a'] ∧
    B173.preK .variants {left := p.body, contact := .noAp} = ['a'] := by
  cases p <;> exact ⟨rfl, rfl, rfl⟩

-- coverage: 4.3.65 | ornaments_eq | Both kan-derived ornament nouns decline in the six direct cells. Outside the ornament sense the replacement is blocked.
-- connects: Panini.Batch.B082 | Panini.Derivation.Feminine | ornaments_eq | The locative sense and kan history gate the entire āp inflection.
theorem ornaments_eq (p : Site) (c : Case) (r : Referent) (d : B160.Direct) (n : B160.Count) :
    ornaments p c r d n = if c = .loc ∧ r = .ornament then
      [p.body ++ Feminine.tail .tap d n] else [] := by
  have sel : B082.select p.base.analysis c (.present r) =
      if c = .loc then if r = .ornament then [.kan] else [.yat] else [] := by
    cases p <;> cases c <;> cases r <;> rfl
  have none : beforeAp p.base.letters .yat = [] := by cases p <;> rfl
  rw [ornaments, sel]
  by_cases h : c = .loc <;> by_cases hr : r = .ornament <;>
    simp [h, hr, none, (before_ap p).1, Feminine.inflect_eq]

def recoverOrnament (p : Site) (w : String) : List (B160.Direct × B160.Count) :=
  ([.nom, .acc] : List B160.Direct).flatMap fun d =>
    (([.sg, .du, .pl] : List B160.Count).filter fun n =>
      decide (w ∈ ornaments p .loc .ornament d n)).map (d, ·)

theorem ornament_iff (p : Site) (w : String) (d : B160.Direct) (n : B160.Count) :
    (d,n) ∈ recoverOrnament p w ↔ ∃ c r, w ∈ ornaments p c r d n := by
  unfold recoverOrnament
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨e, _, h⟩
    obtain ⟨m, hm, he⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨.loc, .ornament, of_decide_eq_true (List.mem_filter.mp hm).2⟩
  · rintro ⟨c,r,h⟩
    rw [ornaments_eq] at h
    split at h
    · refine ⟨d, by cases d <;> simp, List.mem_map.mpr ⟨n, ?_, rfl⟩⟩
      exact List.mem_filter.mpr ⟨by cases n <;> simp, by simpa [ornaments_eq] using h⟩
    · contradiction

/-- The direct cases are recoverable in the singular only. The number
is always recovered even when both case hypotheses survive. -/
theorem ornament_inverse (p : Site) (d e : B160.Direct) (n m : B160.Count) :
    (e,m) ∈ recoverOrnament p (p.body ++ Feminine.tail .tap d n) ↔
      n = m ∧ (d = e ∨ n = .du ∨ n = .pl) := by
  rw [ornament_iff]
  constructor
  · rintro ⟨c,r,h⟩
    rw [ornaments_eq] at h
    split at h
    · simpa [Feminine.cells_eq_iff] using h
    · contradiction
  · intro h
    exact ⟨.loc, .ornament, by simpa [ornaments_eq, Feminine.cells_eq_iff] using h⟩

theorem accessories :
    ornaments .ear .loc .ornament .nom .sg = ["karṇikā"] ∧
    ornaments .forehead .loc .ornament .nom .sg = ["lalāṭikā"] ∧
    neuter Site.ear.base = ["karṇyam"] ∧ neuter Site.forehead.base = ["lalāṭyam"] ∧
    recoverOrnament .ear "karṇikām" = [(.acc, .sg)] ∧
    recoverOrnament .forehead "lalāṭike" = [(.nom, .du), (.acc, .du)] ∧
    recoverOrnament .ear "karṇakā" = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Panini.Derivation.ResidentForms
