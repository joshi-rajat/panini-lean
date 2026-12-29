import Std

/-!
# Local stem changes, 7.1.85–103 and 7.2.1

The source rows are 3261–3280 of the pinned `panini-3983.json`.
The analyses and examples follow the Kāśikāvṛtti, especially its contrastive
examples and the priority of nuṭ at 7.1.97.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/

Each input sound is one SLP1 character. In particular T, B and K stand for
th, bh and kh, w and q for ṭ and ḍ, z and S for ṣ and ś, f and F for ṛ and ṝ,
A I U for ā ī ū and E O for ai au. We use the extra character Á for udātta ā.
Outputs are local intermediate forms with the markers removed. A retained
stem means only that the specific operation studied here leaves it alone.
There is no claim to derive full surface paradigms or select lexical senses.
-/

namespace Panini.Batch.B164

abbrev Sounds := List Char

def vowel (x : Char) : Bool := "aAÁiIuUfFxXeEoO".toList.contains x

inductive Vibhakti where
  | nom | acc | ins | dat | abl | gen | loc | voc
  deriving DecidableEq

inductive Vacana where
  | sg | du | pl
  deriving DecidableEq

structure Slot where
  v : Vibhakti
  n : Vacana

/-! The non-neuter sup inventory, with vocative use of the first triplet.
Only the singular of address has the technical label sambuddhi. We use the
onset after marker removal, before later substitutes specific to stem classes.
See 1.1.43, 1.4.17–18, 2.3.47–49, 4.1.2 and Cardona's discussion of 7.1.85–88
at https://sanskritlibrary.org/syntaxParis/papers/cardonaDer.pdf (p. 36).
-/

def Slot.strong (e : Slot) : Bool :=
  match e.v with
  | .nom | .voc => true
  | .acc => decide (e.n ≠ .pl)
  | _ => false

def Slot.su (e : Slot) : Bool :=
  decide (e.n = .sg ∧ (e.v = .nom ∨ e.v = .voc))

def Slot.address (e : Slot) : Bool := decide (e.v = .voc ∧ e.n = .sg)

def Slot.onset (e : Slot) : Char :=
  match e.v, e.n with
  | .nom, .sg | .voc, .sg | .loc, .pl => 's'
  | .nom, .du | .voc, .du | .acc, .du => 'O'
  | .nom, .pl | .voc, .pl | .acc, _ | .abl, .sg | .gen, .sg => 'a'
  | .ins, .sg | .gen, .pl => 'A'
  | .dat, .sg => 'e'
  | .loc, .sg => 'i'
  | .gen, .du | .loc, .du => 'o'
  | _, _ => 'B'

def Slot.bha (e : Slot) : Bool := !e.strong && vowel e.onset

theorem su_without_address (e : Slot) :
    (e.su && !e.address) = true ↔ e.v = .nom ∧ e.n = .sg := by
  obtain ⟨v, n⟩ := e
  cases v <;> cases n <;> decide

/-! ## 7.1.85–89

The original stem determines lexical eligibility throughout the chain.
The analyses of pathin and pums follow
https://ashtadhyayi.com/sutraani/7.1.87 and
https://avg-sanskrit.org/sutras/7-1-89.html .
The asuṅ operation uses the intended case slot, before num and lengthening.
We write underlying pums with m before any anusvāra rule.
-/

def pathin := "paTin".toList
def mathin := "maTin".toList
def rbhuksin := "fBukzin".toList
def pums := "pums".toList

def replaceLast (s r : Sounds) : Sounds := s.dropLast ++ r

/-- Delete the last vowel and all sounds to its right. -/
def dropTi (s : Sounds) : Sounds :=
  ((s.reverse.dropWhile fun x => !vowel x).drop 1).reverse

def beforeSu (s : Sounds) (e : Slot) : Sounds :=
  if e.su && [pathin, mathin, rbhuksin].contains s then replaceLast s ['A']
  else s

def inStem (s : Sounds) (e : Slot) : Sounds :=
  if [pathin, mathin, rbhuksin].contains s then
    if e.strong then
      let a := (beforeSu s e).map fun x => if x == 'i' then 'a' else x
      a.flatMap fun x => if x == 'T' then ['n', 'T'] else [x]
    else if e.bha then dropTi s else s
  else s

-- coverage: 7.1.85 | final_n_to_long_a | In the three lexical stems only su replaces final n with ā at this stage.
theorem final_n_to_long_a (e : Slot) :
    (beforeSu pathin e = "paTiA".toList ∧
     beforeSu mathin e = "maTiA".toList ∧
     beforeSu rbhuksin e = "fBukziA".toList) ↔ e.su = true := by
  unfold beforeSu
  cases e.su <;> decide

-- coverage: 7.1.86 | strong_rbhuksin | Strong ṛbhukṣin replaces i with a under both su and the other strong endings.
theorem strong_rbhuksin (e : Slot) (h : e.strong = true) :
    inStem rbhuksin e = (if e.su then "fBukzaA".toList else "fBukzan".toList) := by
  simp only [inStem, h, if_true, beforeSu]
  cases e.su <;> decide

-- coverage: 7.1.87 | strong_pathin_mathin | Strong pathin and mathin gain n immediately before th alongside i to a.
theorem strong_pathin_mathin (e : Slot) (h : e.strong = true) :
    inStem pathin e = (if e.su then "panTaA".toList else "panTan".toList) ∧
    inStem mathin e = (if e.su then "manTaA".toList else "manTan".toList) := by
  simp only [inStem, h, if_true, beforeSu]
  cases e.su <;> decide

-- coverage: 7.1.88 | bha_removes_in | All three stems lose exactly the final in in weak vowel-initial slots.
theorem bha_removes_in (e : Slot) (h : e.bha = true) :
    inStem pathin e = "paT".toList ∧ inStem mathin e = "maT".toList ∧
    inStem rbhuksin e = "fBukz".toList := by
  have hs : e.strong = false := by
    have t := h
    simp [Slot.bha] at t
    exact t.1
  simp only [inStem, hs, h, Bool.false_eq_true, if_false, if_true]
  decide

theorem in_stem_boundaries :
    inStem pathin ⟨.acc, .pl⟩ = "paT".toList ∧
    inStem pathin ⟨.ins, .du⟩ = pathin ∧
    inStem "balin".toList ⟨.nom, .sg⟩ = "balin".toList ∧
    inStem "balin".toList ⟨.ins, .sg⟩ = "balin".toList := by decide

theorem outside_trio (s : Sounds) (e : Slot)
    (hp : s ≠ pathin) (hm : s ≠ mathin) (hr : s ≠ rbhuksin) :
    inStem s e = s ∧ beforeSu s e = s := by
  simp [inStem, beforeSu, hp, hm, hr]

def asung (s : Sounds) (e : Slot) : Sounds :=
  if e.strong && s == pums then replaceLast s ['a', 's'] else s

-- coverage: 7.1.89 | pumas_iff_strong | The final s of underlying pums becomes as exactly for the intended strong slots.
theorem pumas_iff_strong (e : Slot) :
    asung pums e = "pumas".toList ↔ e.strong = true := by
  unfold asung
  cases e.strong <;> decide

/-! ## 7.1.90–94

The nominal ṇit transfer is restricted to go itself and sakhi. We compute
its final-vowel vṛddhi consequence (7.2.115) after anaṅ has had a chance to
remove the vowel. For 7.1.94 we model the ordinary prescription, excluding
the special vārttika on vocative uśanas. A pair of adjacent a's has not yet
contracted. See https://ashtadhyayi.com/sutraani/7/1/94 .
-/

def go := "go".toList
def sakhi := "saKi".toList

def nit (s : Sounds) (e : Slot) : Bool :=
  e.strong && (s == go || (s == sakhi && !e.address))

def anang (s : Sounds) (e : Slot) : Sounds :=
  if e.su && !e.address &&
      (s.getLast? == some 'f' ||
        [sakhi, "uSanas".toList, "purudaMsas".toList, "anehas".toList].contains s)
  then replaceLast s ['a', 'n']
  else s

def grade (x : Char) : Sounds :=
  if x == 'i' || x == 'I' then ['E']
  else if x == 'u' || x == 'U' || x == 'o' then ['O']
  else if x == 'f' || x == 'F' then ['A', 'r']
  else [x]

def finalGrade (s : Sounds) : Sounds :=
  match s.reverse with
  | [] => []
  | x :: xs => xs.reverse ++ grade x

def nominalGrade (s : Sounds) (e : Slot) : Sounds :=
  let a := anang s e
  if nit s e then finalGrade a else a

-- coverage: 7.1.90 | go_grade | The transferred ṇit induces o to au on go exactly before a strong case ending.
theorem go_grade (e : Slot) :
    nominalGrade go e = "gO".toList ↔ e.strong = true := by
  unfold nominalGrade anang nit
  cases e.su <;> cases e.address <;> cases e.strong <;> decide

/-! Ṇal is shared by the first and third person singular of the perfect.
We take the reduplicated input before 7.2.116, with penultimate a, and
exhibit both outputs for the speaker in the Kāśikā's papaca example.
The final a is the audible part of ṇal. -/

inductive NalPerson where
  | speaker | third
  deriving DecidableEq

def aUpadha (s : Sounds) : Sounds :=
  match s.reverse with
  | c :: 'a' :: xs => xs.reverse ++ ['A', c]
  | _ => s

def nalForms (who : NalPerson) (s : Sounds) : List Sounds :=
  let marks := if who = .speaker then [false, true] else [true]
  marks.map fun marked => (if marked then aUpadha s else s) ++ ['a']

-- coverage: 7.1.91 | nal_choices | For reduplicated inputs with penultimate a the speaker has two ṇal realizations and the third person only lengthening.
theorem nal_choices (xs : Sounds) (c : Char) :
    nalForms .speaker (xs ++ ['a', c]) =
      [xs ++ ['a', c, 'a'], xs ++ ['A', c, 'a']] ∧
    nalForms .third (xs ++ ['a', c]) = [xs ++ ['A', c, 'a']] := by
  simp [nalForms, aUpadha]

theorem nal_papac :
    nalForms .speaker "papac".toList = ["papaca".toList, "papAca".toList] ∧
    nalForms .third "papac".toList = ["papAca".toList] ∧
    nalForms .speaker "cakar".toList = ["cakara".toList, "cakAra".toList] := by
  decide

-- coverage: 7.1.92 | sakhi_grade | Sakhi reaches ai exactly in strong slots other than the two singular su uses, one blocked by anaṅ.
theorem sakhi_grade (e : Slot) :
    nominalGrade sakhi e = "saKE".toList ↔ e.strong = true ∧ e.su = false := by
  obtain ⟨v, n⟩ := e
  cases v <;> cases n <;> decide

-- coverage: 7.1.93 | sakhan_iff_nom_sg | Anaṅ replaces i in sakhi only in nominative singular and preempts final-vowel grading.
theorem sakhan_iff_nom_sg (e : Slot) :
    nominalGrade sakhi e = "saKan".toList ↔ e.v = .nom ∧ e.n = .sg := by
  obtain ⟨v, n⟩ := e
  cases v <;> cases n <;> decide

theorem sakhi_address :
    nit sakhi ⟨.voc, .sg⟩ = false ∧ nominalGrade sakhi ⟨.voc, .sg⟩ = sakhi ∧
    nit sakhi ⟨.nom, .sg⟩ = true ∧ nit sakhi ⟨.voc, .du⟩ = true := by decide

-- coverage: 7.1.94 | anang_final_r | Every short ṛ-final input takes final an in non-neuter nominative singular only.
theorem anang_final_r (xs : Sounds) (e : Slot) :
    anang (xs ++ ['f']) e = (if e.su && !e.address then xs ++ ['a', 'n']
                             else xs ++ ['f']) := by
  simp [anang, replaceLast]

theorem anang_named_stems :
    anang "uSanas".toList ⟨.nom, .sg⟩ = "uSanaan".toList ∧
    anang "purudaMsas".toList ⟨.nom, .sg⟩ = "purudaMsaan".toList ∧
    anang "anehas".toList ⟨.nom, .sg⟩ = "anehaan".toList ∧
    anang "pitf".toList ⟨.voc, .sg⟩ = "pitf".toList ∧
    anang "manas".toList ⟨.nom, .sg⟩ = "manas".toList := by decide

/-! ## 7.1.95–97

For kroṣṭu, tṛjvat is a transfer of form to kroṣṭṛ. The operation supplies
the base for further morphology. In the feminine it precedes ī suffixation
under 4.1.5. For the masculine genitive plural we apply the Kāśikā's
priority of nuṭ over the optional transfer, so the effective onset is n.
See also the Nyāsa at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.1.97.htm .
No neuters, gender-changing compounds or deleted feminine suffixes here.
-/

inductive Gender where
  | masc | fem
  deriving DecidableEq

def krostu := "krozwu".toList

def Slot.instrumentalOn (e : Slot) : Bool :=
  match e.v with
  | .ins | .dat | .abl | .gen | .loc => true
  | _ => false

def Slot.krostuOnset (e : Slot) : Char :=
  if e.v = .gen ∧ e.n = .pl then 'n' else e.onset

def jackal (g : Gender) (e : Slot) : List Sounds :=
  let agent := replaceLast krostu ['f']
  if g = .fem then [agent]
  else if e.strong && !e.address then [agent]
  else if e.instrumentalOn && vowel e.krostuOnset then [krostu, agent]
  else [krostu]

-- coverage: 7.1.95 | jackal_required | Masculine kroṣṭu must take the ṛ form exactly for strong endings other than sambuddhi.
theorem jackal_required (e : Slot) :
    jackal .masc e = ["krozwf".toList] ↔ e.strong = true ∧ e.address = false := by
  obtain ⟨v, n⟩ := e
  cases v <;> cases n <;> decide

/-- The output of the transfer can in turn trigger the rule for ṛ-final stems. -/
theorem jackal_anang :
    (jackal .masc ⟨.nom, .sg⟩).map (fun s => anang s ⟨.nom, .sg⟩) =
      ["krozwan".toList] ∧
    jackal .masc ⟨.voc, .sg⟩ = [krostu] ∧
    jackal .masc ⟨.voc, .du⟩ = ["krozwf".toList] := by decide

/-- In this feminine derivation ṛ before ī becomes the glide r. -/
def feminineI (s : Sounds) : Sounds :=
  if s.getLast? == some 'f' then replaceLast s ['r', 'I'] else s ++ ['I']

-- coverage: 7.1.96 | obligatory_krostri | The feminine transfer feeds ī suffixation to give kroṣṭrī even outside strong slots.
theorem obligatory_krostri (e : Slot) :
    (jackal .fem e).map feminineI = ["krozwrI".toList] := by rfl

-- coverage: 7.1.97 | jackal_optional | Masculine transfer gives both bases in the five oblique singulars and genitive and locative dual only, accounting for nuṭ.
theorem jackal_optional (e : Slot) :
    jackal .masc e = [krostu, "krozwf".toList] ↔
      (e.n = .sg ∧ (e.v = .ins ∨ e.v = .dat ∨ e.v = .abl ∨ e.v = .gen ∨ e.v = .loc)) ∨
      (e.n = .du ∧ (e.v = .gen ∨ e.v = .loc)) := by
  obtain ⟨v, n⟩ := e
  cases v <;> cases n <;> decide

theorem jackal_exclusions :
    jackal .masc ⟨.acc, .pl⟩ = [krostu] ∧
    jackal .masc ⟨.ins, .du⟩ = [krostu] ∧
    jackal .masc ⟨.gen, .pl⟩ = [krostu] := by decide

/-! ## 7.1.98–99

Following 1.1.47, insert the vowel of the m-marked augment after the last
vowel, before final r or h. The left member of a compound is supplied
separately. This includes the Kāśikā's priya compounds without licensing
the numeral four itself as a singular. Number compatibility is external.
Only the long augment's prescribed accent is marked. We stop before yaṇ,
num or final cluster changes. See https://avg-sanskrit.org/sutras/7-1-99.html .
-/

def insertAfterVowel (s : Sounds) (a : Char) : Sounds :=
  let rev := s.reverse
  let body := rev.dropWhile fun x => !vowel x
  let tail := rev.takeWhile fun x => !vowel x
  if body.isEmpty then s else body.reverse ++ a :: tail.reverse

def augmented (left last : Sounds) (e : Slot) : Sounds :=
  left ++ (if e.strong && ["catur".toList, "anaquh".toList].contains last
           then insertAfterVowel last (if e.address then 'a' else 'Á')
           else last)

-- coverage: 7.1.98 | long_augment | In ordinary strong slots udātta ā precedes r of catur and h of anaḍuh, preserving any left member.
theorem long_augment (left : Sounds) (e : Slot) (hs : e.strong = true)
    (ha : e.address = false) :
    augmented left "catur".toList e = left ++ "catuÁr".toList ∧
    augmented left "anaquh".toList e = left ++ "anaquÁh".toList := by
  unfold augmented
  rw [hs, ha]
  exact ⟨rfl, rfl⟩

-- coverage: 7.1.99 | short_augment | Vocative singular overrides the long augment in compounds ending in catur or anaḍuh.
theorem short_augment (left : Sounds) :
    augmented left "catur".toList ⟨.voc, .sg⟩ = left ++ "catuar".toList ∧
    augmented left "anaquh".toList ⟨.voc, .sg⟩ = left ++ "anaquah".toList :=
  ⟨rfl, rfl⟩

theorem augment_boundaries :
    augmented "priya".toList "catur".toList ⟨.voc, .sg⟩ = "priyacatuar".toList ∧
    augmented [] "anaquh".toList ⟨.voc, .du⟩ = "anaquÁh".toList ∧
    augmented [] "anaquh".toList ⟨.ins, .sg⟩ = "anaquh".toList ∧
    augmented [] "marut".toList ⟨.nom, .pl⟩ = "marut".toList := by decide

/-! ## 7.1.100–103

For roots reaching this step without a competing guṇa or vṛddhi, the
replacement includes the following r from 1.1.51. We stop before any
later vowel lengthening. The Kāśikā at 7.1.102 includes dental-labial v
and excludes consonants outside the root. The labial override here is
for final ṝ. The separate penultimate branch keeps the last sound intact.

The Vedic extension is limited to the nonlabial roots of the two cited
forms taturim (Ṛgveda 4.39.2) and jaguriḥ (10.108.1) in the ki/kin
derivation. The specific reduplicative onsets are supplied below. No
unrestricted optionality or claim about other Vedic words is intended.
See also https://ashtadhyayi.com/sutraani/7/1/103 .
-/

inductive Domain where
  | nominal | root | vedicKi
  deriving DecidableEq

def labial (x : Char) : Bool := "pPbBmv".toList.contains x

def longR (d : Domain) (s : Sounds) : Sounds :=
  if d = .nominal then s else
  match s.reverse with
  | [] => s
  | x :: rev =>
    if x = 'F' then
      let special := decide (d = .vedicKi) && [['t'], ['g']].contains rev
      let rounded := rev.head?.any labial || special
      rev.reverse ++ [if rounded then 'u' else 'i', 'r']
    else
      match rev with
      | 'F' :: rest => rest.reverse ++ ['i', 'r', x]
      | _ => s

-- coverage: 7.1.100 | final_long_r | Final ṝ after a nonlabial in a regular root becomes ir and preserves the entire earlier sequence.
theorem final_long_r (xs : Sounds) (x : Char) (hx : labial x = false) :
    longR .root (xs ++ [x, 'F']) = xs ++ [x, 'i', 'r'] := by
  simp [longR, hx]

-- coverage: 7.1.101 | penultimate_long_r | Penultimate ṝ becomes ir in a root whose last sound is different, preserving both flanks.
theorem penultimate_long_r (xs : Sounds) (x : Char) (hx : x ≠ 'F') :
    longR .root (xs ++ ['F', x]) = xs ++ ['i', 'r', x] := by
  simp [longR, hx]

-- coverage: 7.1.102 | labial_override | A root-internal labial including v changes the final ṝ outcome from ir to ur.
theorem labial_override (xs : Sounds) (x : Char) (hx : labial x = true) :
    longR .root (xs ++ [x, 'F']) = xs ++ [x, 'u', 'r'] := by
  simp [longR, hx]

theorem long_r_boundaries (s : Sounds) :
    longR .nominal s = s ∧
    longR .root "kFt".toList = "kirt".toList ∧
    longR .root "vF".toList = "vur".toList ∧
    "sam".toList ++ longR .root ['F'] = "samir".toList ∧
    longR .root "kf".toList = "kf".toList := by
  exact ⟨rfl, by decide⟩

def kiStem (d : Domain) (s : Sounds) : Option Sounds :=
  if s = ['t', 'F'] then some (['t', 'a'] ++ longR d s ++ ['i'])
  else if s = ['g', 'F'] then some (['j', 'a'] ++ longR d s ++ ['i'])
  else none

-- coverage: 7.1.103 | vedic_nonlabials | The Vedic ki or kin witnesses taturi and jaguri show ur after nonlabials where the ordinary local operation gives ir.
theorem vedic_nonlabials :
    kiStem .vedicKi ['t', 'F'] = some "taturi".toList ∧
    kiStem .vedicKi ['g', 'F'] = some "jaguri".toList ∧
    longR .root ['t', 'F'] = "tir".toList ∧
    longR .root ['g', 'F'] = "gir".toList ∧
    kiStem .vedicKi ['p', 'F'] = none := by decide

/-! ## 7.2.1

Only the ordinary final ik targets i, ī, u, ū, ṛ, ṝ are handled. We use the
Kāśikā's active versus middle contrast and its observation that ṅit blocks
vṛddhi. Suffix type, marker status and pada are supplied by prior stages.
This excludes the consonant-final extensions beginning at 7.2.2 and the
later specific exceptions. No aorist augment or ending is assembled.
-/

inductive AoristSuffix where
  | sic | sicNgit | ang
  deriving DecidableEq

inductive Pada where
  | parasmai | atmane
  deriving DecidableEq

def sicStep (s : Sounds) (a : AoristSuffix) (p : Pada) : Sounds :=
  if a = .sic ∧ p = .parasmai then
    if s.getLast?.any (fun v => "iIuUfF".toList.contains v)
    then finalGrade s else s
  else s

-- coverage: 7.2.1 | active_sic_grades | Unblocked parasmaipada sic grades final i and ī to ai, u and ū to au, ṛ and ṝ to ār.
theorem active_sic_grades (xs : Sounds) :
    sicStep (xs ++ ['i']) .sic .parasmai = xs ++ ['E'] ∧
    sicStep (xs ++ ['I']) .sic .parasmai = xs ++ ['E'] ∧
    sicStep (xs ++ ['u']) .sic .parasmai = xs ++ ['O'] ∧
    sicStep (xs ++ ['U']) .sic .parasmai = xs ++ ['O'] ∧
    sicStep (xs ++ ['f']) .sic .parasmai = xs ++ ['A', 'r'] ∧
    sicStep (xs ++ ['F']) .sic .parasmai = xs ++ ['A', 'r'] := by
  simp [sicStep, finalGrade]
  all_goals decide

theorem blocked_sic (s : Sounds) :
    sicStep s .sic .atmane = s ∧ sicStep s .sicNgit .parasmai = s ∧
    sicStep s .ang .parasmai = s := by
  simp [sicStep]

theorem sic_examples :
    sicStep "ci".toList .sic .parasmai = "cE".toList ∧
    sicStep "nI".toList .sic .parasmai = "nE".toList ∧
    sicStep "kf".toList .sic .parasmai = "kAr".toList ∧
    sicStep "vad".toList .sic .parasmai = "vad".toList := by decide

end Panini.Batch.B164
