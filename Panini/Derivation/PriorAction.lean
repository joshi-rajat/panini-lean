import Panini.Batch.B005
import Panini.Batch.B058
import Panini.Batch.B059
import Panini.Batch.B089
import Panini.Batch.B154
import Panini.Batch.B165
import Panini.Batch.B170
import Panini.Batch.B175
import Panini.Batch.B187
import Panini.Derivation.Khac
import Panini.Derivation.MotionLabels
import Panini.Derivation.RestrictedCompounds

/-!
# Distinguishing a prior action from other uses of ktvā and ṇamul

This is a local query on the constructions of 3.4.18–28. The outputs
are unaccented IAST word lists up to the continuation. We leave any
matrix verb, addressee, landmark noun and the surrounding yad clause
unprinted. Display repeated words separately before external sandhi.
At an m + k junction show one permitted spelling, anusvāra between
free words and the homorganic nasal within the compound.

We adopt the eastern and northern licenses in 18 and 19 respectively.
Ordinary prior action uses bhuj 'eat', with the third person singular
present bhuṅkte as a supplied finite alternative. The three temporal
adverbs have a single-occurrence reading. The interpretation of kṛ
distinguishes actual modification of a separate object from modifying
the manner of the main event. We take B058's strict prior condition for
the abusive utterance and seasoning. As in B059 the reply has a suitable
agent and event relation supplied. No global competition with finite
paraphrases or other gerunds is settled by a negative result.

Kāśikāvṛtti 3.4.18–28 including the two independently available taste
constructions and the omissions under 27 and 28. See also 1.2.8, 2.2.20,
4.4.21, 6.1.71, 101, 6.3.67, 6.4.69–70, 7.1.37, 7.2.115, 7.3.86,
8.2.30 and 8.4.55. Imported modules document local rule assumptions.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.20.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.21.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
-/

namespace Panini.Derivation.PriorAction
open Batch Grammar Integration
open B058 (Event prior)

abbrev Words := List String

/-! ## Exceptional constructions before the ordinary temporal rule -/

/-- In the lexical seṭ reading of rud, the k marking survives the
augment. In particular the usual light-penultimate grade is blocked. -/
def cry : List String :=
  (B165.slot (B165.root "rud") .ktva).flatMap fun right =>
    (B005.ktva ⟨[.r],.u,[.d]⟩ (right.data.head? == some 'i')).paths.filterMap fun kit => do
      let x :: xs := right.data | none
      let graded := B175.regular "rud".data .simple
        {kind := .ardha, first := x, rest := xs, mark := if kit then .kit else .free}
      Phonemes.slpToIAST? (String.mk (graded ++ right.data))

def cryingNoun : List String :=
  let stem := B175.regular "rud".data .simple {kind := .ardha, first := 'a', rest := ['n','a']}
  Paradigm.forms (String.mk stem ++ "an") .neuter .instr .sg

inductive Prohibition where
  | doNot | doNotCry
  deriving DecidableEq, Repr

/-- The separate instrumental paraphrase is illustrated only with alam
and rud. The request here asks specifically for the ktvā construction. -/
def forbid (particle : String) (prohibitive : Bool) (v : Prohibition) : List Words :=
  if B058.exceptional (.particle particle prohibitive) = some .ktva then
    let left := if particle = "अलम्" then "alaṃ" else "khalu"
    let right := match v with
      | .doNot => MotionLabels.realize .kr false
      | .doNotCry => cry
    right.map fun word => [left,word]
  else []

-- coverage: 3.4.18 | prohibition | The two prohibitive particles license free ktvā under the eastern analysis. The same particles in other senses give no output.
-- coverage: 1.2.8 | prohibition | The augmented ktvā form retains the u of rud, contrasted with the graded noun's instrumental.
-- connects: Panini.Batch.B058 | Panini.Batch.B005 | prohibition | The selected prohibitive gerund carries its seṭ context into the kit rule for rud.
-- connects: Panini.Batch.B165 | Panini.Batch.B175 | prohibition | The slot's actual iṭ onset and effective marker govern the root's grade.
theorem prohibition (p : String) (b : Bool) (v : Prohibition) :
    forbid p b v = (if b ∧ (p = "अलम्" ∨ p = "खलु") then
      [[if p = "अलम्" then "alaṃ" else "khalu", if v = .doNot then "kṛtvā" else "ruditvā"]]
    else []) ∧ cryingNoun = ["rodanena"] := by
  have hx : cry = ["ruditvā"] := by decide +kernel
  refine ⟨?_, by decide +kernel⟩
  simp only [forbid, B058.prohibitiveParticles]
  cases v <;> simp only [hx, MotionLabels.kr_forms, List.map_cons, List.map_nil] <;> rfl

/-- The preverb apa is an overt, non-negative first member. For this
additional member use the same affirmative rule as MotionLabels. -/
def lyap (cs : List Char) : Option String := do
  let aff ← MotionLabels.affix (MotionLabels.replacement true)
  let xs ← Phonemes.readSLP? (String.mk cs)
  let last :: rev := (xs.map Phonemes.to126).reverse | none
  return String.join ((B126.beforeKrt rev.reverse last aff ++ aff.body).map MotionLabels.spell)

def exchange (root : String) (reciprocal : Bool) : List String :=
  if B058.exceptional (.transaction root reciprocal) = some .ktva then
    ((B154.aBases .mayate .lyap).filterMap lyap).map ("apa" ++ ·)
  else []

def byExchange (root : String) (reciprocal : Bool) (src : B089.Source) :=
  (exchange root reciprocal).flatMap fun w =>
    (B089.forms w (B089.resultOf src (.lyap w))).filterMap id

-- coverage: 3.4.19 | exchange_eq | Lexical meṅ in exchange yields both apa forms independently of temporal ordering. Measurement māṅ fails the lexical test.
-- coverage: 6.4.70 | exchange_eq | The short i option is confined to mayate in the homophonous pair.
-- coverage: 6.1.71 | exchange_eq | Only the short i of the two lyap stems acquires t.
-- coverage: 4.4.21 | exchange_eq | Only the bare apamitya path, not the long-vowel alternative, feeds the kak result.
-- connects: Panini.Batch.B058 | Panini.Batch.B154 | exchange_eq | The exchange condition on meṅ leads to precisely the two ā and i options before lyap.
-- connects: Panini.Batch.B154 | Panini.Batch.B126 | exchange_eq | The current vowel controls the augment on the two lyap branches.
-- connects: Panini.Batch.B154 | Panini.Batch.B089 | exchange_eq | The optional short vowel is essential to the later apamitya-specific derivative.
theorem exchange_eq (r : String) (b : Bool) (src : B089.Source) :
    exchange r b = (if r = "मेङ्" ∧ b then ["apamāya","apamitya"] else []) ∧
    byExchange r b src =
      (if r = "मेङ्" ∧ b ∧ src = .bare then ["āpamityaka"] else []) ∧
    (B154.aBases .measure .lyap).filterMap lyap = ["māya"] := by
  have hm : (B154.aBases .mayate .lyap).filterMap lyap = ["māya","mitya"] := by
    decide +kernel
  refine ⟨?_,?_,by decide +kernel⟩
  · simp only [exchange, (B058.exchangeRoot r b).1, hm]
    rfl
  · simp only [byExchange, exchange, (B058.exchangeRoot r b).1, hm]
    by_cases h : r = "मेङ्" ∧ b = true
    · obtain ⟨rfl,rfl⟩ := h
      cases src <;> decide +kernel
    · rw [if_neg h, if_neg (fun t => h ⟨t.1,t.2.1⟩)]
      rfl


inductive Relation where
  | near | far
  deriving DecidableEq, Repr

/-- In aprāpya, the pra + āp compound is formed before the negative
outer member. The positive members pra and ati both take lyap. -/
def locate (position landmark : Nat) (r : Relation) : List String :=
  let frame := match r with
    | .near => B058.Construction.beforeReaching position landmark
    | .far => .afterPassing position landmark
  if B058.exceptional frame = some .ktva then
    match r with
    | .near =>
      let root := B128.homogeneous "pr".data .a .short .a .long ['p']
      (lyap root).toList.map ("a" ++ ·)
    | .far => (lyap "kram".data).toList.map ("ati" ++ ·)
  else []

-- coverage: 3.4.20 | position_iff | The position relative to a landmark determines the sampled aprāpya or atikramya reading. Equality licenses neither.
-- coverage: 6.1.101 | position_iff | Short a of pra and long ā of āp yield a single long vowel inside the negative expression.
-- connects: Panini.Batch.B058 | Panini.Batch.B128 | position_iff | The before-reaching test gates the coalesced pra plus āp expression, contrasted with ati plus kram.
theorem position_iff (x y : Nat) (r : Relation) (s : String) :
    s ∈ locate x y r ↔
      (r = .near ∧ x < y ∧ s = "aprāpya") ∨ (r = .far ∧ y < x ∧ s = "atikramya") := by
  have h : lyap (B128.homogeneous "pr".data .a .short .a .long ['p']) =
      some "prāpya" := by decide +kernel
  have g : lyap "kram".data = some "kramya" := by decide +kernel
  cases r
  · by_cases less : x < y <;> simp [locate, B058.exceptional, less, h] <;> rfl
  · by_cases less : y < x <;> simp [locate, B058.exceptional, less, g] <;> rfl

/-! ## Two grades and two consonant outcomes in the bhuj series -/

def amGrade (marker : B170.Marker) (xs : List Char) : String :=
  let strong := B170.strengthen (.ordinary marker) xs
  String.mk (B175.regular strong .simple {kind := .ardha,first := 'a', rest := ['m']} ++ ['a','m'])

/-- The gh in other palatal alternations is immaterial. Here the
palatal j faces a dental t. The intermediate g is devoiced by khar. -/
def stopBeforeT (pre rest : List Char) : List (List Char) :=
  (B187.finals (B187.verb "Buj") ⟨pre,'j','t' :: rest⟩).filterMap fun c =>
    if c = 'g' then some (pre ++ B175.code (B200.before .velar true false .t) :: 't' :: rest)
    else none

-- coverage: 8.2.30 | jt_contact | Final j of ordinary bhuj gives g before the t of unaugmented ktvā.
-- coverage: 8.4.55 | jt_contact | Following t causes that derived g to surface as k.
-- connects: Panini.Batch.B187 | Panini.Batch.B200 | jt_contact | The palatal change precedes devoicing at the same internal junction.
theorem jt_contact (pre rest : List Char) :
    stopBeforeT pre rest = [pre ++ 'k' :: 't' :: rest] := by
  rw [stopBeforeT, (B187.palatalToVelar pre rest).2.2.1]
  rfl

def eaten : List String :=
  (B165.slot (B165.root "Buj" .unmarked true) .ktva).flatMap fun slot =>
    let graded := B175.regular "Buj".data .simple
      {kind := .ardha, first := 't', rest := slot.data.tail, mark := .kit}
    match graded.reverse, slot.data with
    | 'j' :: rest, 't' :: after =>
      (stopBeforeT rest.reverse after).filterMap fun w => Phonemes.slpToIAST? (String.mk w)
    | _, _ => []

def eating := (Phonemes.slpToIAST? (amGrade .nit "Buj".data)).toList

-- coverage: 7.3.86 | two_grades | The short u in bhuj takes guṇa before ṇamul, but survives before kit ktvā.
-- connects: Panini.Batch.B165 | Panini.Batch.B187 | two_grades | The unaugmented gerund exposes the stop contact before t.
-- connects: Panini.Batch.B170 | Panini.Batch.B175 | two_grades | Ṇit does not strengthen penultimate u to au. Ordinary guṇa supplies o.
theorem two_grades :
    eaten = ["bhuktvā"] ∧ eating = ["bhojam"] ∧
    B170.strengthen (.ordinary .nit) "Buj".data = "Buj".data := by
  decide +kernel

inductive First where
  | agre | prathama | purva
  deriving DecidableEq, Repr

def First.key : First → String
  | .agre => "अग्रे" | .prathama => "प्रथम" | .purva => "पूर्व"

def First.word : First → String
  | .agre => "agre" | .prathama => "prathamam" | .purva => "pūrvam"

inductive Clause where
  | independent | yad (expects : Bool)
  deriving DecidableEq, Repr

def permitted : Clause → Bool
  | .independent => true
  | .yad b => b

def repeated (a b : Event) (c : Clause) (extra : Nat) : List Words :=
  let cue := match c with
    | .independent => B058.Cue.plain extra
    | .yad more => .yad more extra
  (B058.sequenceForms a b cue).flatMap fun
    | .single .ktva => eaten.map (fun w => [w])
    | .twice .ktva => eaten.map (fun w => [w,w])
    | .twice .namul => eating.map (fun w => [w,w])
    | _ => []

def initial (a b : Event) (f : First) : List Words :=
  (B058.sequenceForms a b (.adverb f.key)).flatMap fun x =>
    if (RestrictedCompounds.joining .first [.namul,.ktva] x).isSome then [] else
    let heads := match x with
      | .single .ktva => eaten
      | .single .namul => eating
      | .finite => ["bhuṅkte"]
      | _ => []
    heads.map fun w => [f.word,w]

-- coverage: 3.4.21 | repeated_eq | One earlier eating event gives only free bhuktvā when both actions have the same agent.
-- coverage: 3.4.22 | repeated_eq | Every positive additional count gives two identical copies of bhojam or two of bhuktvā, excluding mixed pairs.
-- coverage: 3.4.23 | repeated_eq | Self-contained yad suppresses both alternatives, whereas pending yad permits the ordinary and repeated readings.
-- connects: Panini.Batch.B058 | Panini.Batch.B187 | repeated_eq | The repeated token reproduces the complete ktvā junction on the same temporal condition as the graded ṇamul choice.
theorem repeated_eq (a b : Event) (c : Clause) (n : Nat) :
    repeated a b c n = if prior a b ∧ permitted c then
        if n = 0 then [["bhuktvā"]] else [["bhojam","bhojam"],["bhuktvā","bhuktvā"]]
      else [] := by
  cases c with
  | independent =>
    by_cases h : prior a b <;> cases n <;>
      simp [repeated, permitted, B058.sequenceForms, h, B058.byFrequency, two_grades]
  | yad y =>
    by_cases h : prior a b <;> cases y <;> cases n <;>
      simp [repeated, permitted, B058.sequenceForms, h, B058.byFrequency, two_grades]

-- coverage: 3.4.24 | initial_eq | All three temporal adverbs admit both single gerunds and the finite option under the same strict prior condition.
-- connects: Panini.Batch.B058 | Panini.Derivation.RestrictedCompounds | initial_eq | No jointly prescribed earlier-action form here joins the temporal adverb in a compound.
theorem initial_eq (a b : Event) (f : First) :
    initial a b f = if prior a b then
      [[f.word,"bhojam"],[f.word,"bhuktvā"],[f.word,"bhuṅkte"]] else [] := by
  have h : f.key ∈ B058.temporalWords := by cases f <;> decide
  by_cases p : prior a b <;>
    simp only [initial, B058.sequenceForms, h, p, ↓reduceIte, two_grades.1, two_grades.2.1] <;> rfl


/-! ## Kṛ with an upapada

Use the marker identities of khamuñ and ṇamul, each with residue am.
Khamuñ has initial kh and hence a separate mum operation. For the
taste expressions the stipulated m is supplied as in the commentary.
-/

def kar (khit : Bool) : String :=
  amGrade (if khit then .nyit else .nit) "kf".data

-- coverage: 7.2.115 | two_markers | The final ñ of khamuñ and initial ṇ of ṇamul give the same vṛddhi of kṛ.
theorem two_markers : kar true = "kAram" ∧ kar false = "kAram" := by decide

inductive Name where
  | cora | dasyu
  deriving DecidableEq, Repr

def Name.text : Name → String
  | .cora => "cora" | .dasyu => "dasyu"

def abuse (a b : Event) (isObject abusive : Bool) (name : Name) : List Words :=
  (B058.krForms "कृ" (.naming a b isObject abusive)).flatMap fun
    | .khamun =>
      (B147.khit name.text (kar true) false).filterMap fun w =>
        (Khac.join w (kar true)).map (fun s => [s])
    | _ => []

-- coverage: 3.4.25 | abuse_eq | The two abusive names used as objects yield khamuñ compounds only on the prior same-agent utterance branch.
-- coverage: 6.3.67 | abuse_eq | Khit supplies m on both vowel-final words before the velar nasal spelling.
-- connects: Panini.Batch.B058 | Panini.Batch.B147 | abuse_eq | The khamuñ prescription feeds mum before the kṛ derivative only in an abusive object frame.
-- connects: Panini.Batch.B147 | Panini.Derivation.Khac | abuse_eq | The inserted m is the input to the same boundary assimilation as in other khit derivatives.
theorem abuse_eq (a b : Event) (obj bad : Bool) (x : Name) :
    abuse a b obj bad x =
      if prior a b ∧ obj ∧ bad then [[x.text ++ "ṅkāram"]] else [] := by
  simp only [abuse, B058.krForms, ↓reduceIte]
  split
  · cases x <;> decide +kernel
  · rfl

inductive Taste where
  | svadu | sampanna | lavana
  deriving DecidableEq, Repr

def Taste.key : Taste → String
  | .svadu => "स्वादु" | .sampanna => "सम्पन्न" | .lavana => "लवण"

def Taste.slp : Taste → String
  | .svadu => "svAdu" | .sampanna => "sampanna" | .lavana => "lavaRa"

def Taste.text : Taste → String
  | .svadu => "svādu" | .sampanna => "sampanna" | .lavana => "lavaṇa"

def freeKr (word : String) : List Words :=
  (MotionLabels.realize .kr false).map fun right => [word,right]

def compoundKr (line : Nat) (word : String) : List Words :=
  if B023.upapadaForce (.indecl line [.namul] .namul) = some .required then
    (Khac.join word (kar false)).toList.map (fun s => [s])
  else []

def flavor (a b : Event) (t : Taste) : List Words :=
  (B058.krForms "कृ" (.seasoning a b t.key)).flatMap fun
    | .namul => compoundKr 26 (t.slp ++ "m")
    | .ktva => freeKr (t.text ++ "ṃ")
    | _ => []

-- coverage: 3.4.26 | flavor_eq | All three taste expressions admit a single ṇamul compound and a free ktvā alternative under the same temporal condition.
-- coverage: 2.2.20 | flavor_eq | Only the upapada-specific ṇamul enters the compulsory compound. Independent ktvā remains separate.
-- connects: Panini.Batch.B058 | Panini.Batch.B023 | flavor_eq | The two local options for seasoning have distinct word divisions.
-- connects: Panini.Batch.B170 | Panini.Derivation.Khac | flavor_eq | Vṛddhi on kṛ and assimilation of the stipulated m jointly supply the compound.
theorem flavor_eq (a b : Event) (t : Taste) :
    flavor a b t = if prior a b then
      [[t.text ++ "ṅkāram"],[t.text ++ "ṃ","kṛtvā"]] else [] := by
  have h : t.key ∈ B058.tasteWords := by cases t <;> decide
  simp only [flavor, B058.krForms, h, and_true, ↓reduceIte]
  split
  · cases t <;> decide +kernel
  · rfl

inductive Manner where
  | anyatha | evam | katham | ittham | yatha | tatha
  deriving DecidableEq, Repr

def Manner.key : Manner → String
  | .anyatha => "अन्यथा" | .evam => "एवम्" | .katham => "कथम्"
  | .ittham => "इत्थम्" | .yatha => "यथा" | .tatha => "तथा"

def Manner.text : Manner → String
  | .anyatha => "anyathā" | .evam => "evam" | .katham => "katham"
  | .ittham => "ittham" | .yatha => "yathā" | .tatha => "tathā"

def Manner.slp : Manner → String
  | .anyatha => "anyaTA" | .evam => "evam" | .katham => "kaTam"
  | .ittham => "itTam" | .yatha => "yaTA" | .tatha => "taTA"

def Manner.reply : Manner → Bool
  | .yatha | .tatha => true
  | _ => false

def Manner.combined : Manner → String
  | .evam => "evaṅkāram" | .katham => "kathaṅkāram" | .ittham => "itthaṅkāram"
  | x => x.text ++ "kāram"

/-- For a fixed adverb and verb the two possible meanings differ only
by the presence of a separately changed object. These numbers identify
the two readings for the *same* request. They are not global meaning IDs. -/
def meaning : B058.Meaning → Nat
  | .modified .. => 0
  | .changeThenAct .. => 1

def meaningAt (m : Manner) (v : String) (s : B058.Scope) (overt : Bool) :=
  meaning (B058.interpret s m.key v overt)

theorem omission (m : Manner) (v : String) (s : B058.Scope) :
    (meaningAt m v s true = meaningAt m v s false ↔
      B058.interpret s m.key v true = B058.interpret s m.key v false) ∧
    (meaningAt m v s true = meaningAt m v s false ↔ s = .mainVerb) := by
  cases s <;> simp [meaningAt, B058.interpret, meaning]

def manner (m : Manner) (v : String) (s : B058.Scope) (angry : Bool) : List Words :=
  let general := (B058.krForms "कृ" (.manner s m.key v)).flatMap fun
    | .namul => compoundKr 27 m.slp
    | _ => []
  let response := B059.forms m.text .adverb .kr (some (.other v))
    (.response angry (meaningAt m v s true) (meaningAt m v s false))
  general ++ response.map (fun w => [w])

private theorem each_manner (m : Manner) (v : String) (s : B058.Scope) (angry : Bool) :
    manner m v s angry = if s = .mainVerb ∧ (m.reply = false ∨ angry) then
      [[m.combined]] else [] := by
  have h (x : String) :
      B058.interpret (.object x) m.key v true ≠ B058.interpret (.object x) m.key v false :=
    by simp [B058.interpret]
  cases s
  · simp only [manner, B058.krForms, B058.interpret, meaningAt, meaning, B059.forms,
      B059.pairedBase, B059.independent, ↓reduceIte, true_and]
    cases m <;> cases angry <;> decide +kernel
  · simp only [manner, B058.krForms, h, and_false, ↓reduceIte]
    cases m <;> cases angry <;> rfl

-- coverage: 3.4.27 | manner_iff | All four manner adverbs require semantic invariance on omission of kṛ. Independent object change fails.
-- coverage: 3.4.28 | manner_iff | Yathā and tathā require the same omission test and additionally an indignant response.
-- connects: Panini.Batch.B058 | Panini.Batch.B059 | manner_iff | Interpreting both versions of a single expression supplies the meaning comparison in the neighboring reply rule.
theorem manner_iff (m : Manner) (v : String) (s : B058.Scope) (angry : Bool) (w : Words) :
    w ∈ manner m v s angry ↔
      B058.interpret s m.key v true = B058.interpret s m.key v false ∧
      (m.reply = false ∨ angry) ∧ w = [m.combined] := by
  rw [each_manner, ← (omission m v s).1, (omission m v s).2]
  by_cases h : s = .mainVerb <;> simp [h]


/-! ## Put the actual-change reading back into the temporal query

When the adverb describes a separate change, the omission-based
compound fails. We then ask the ordinary unrepeated question about
that earlier change. The two routes use the same kṛ and adverb.
-/

def Manner.free : Manner → String
  | .evam => "evaṃ" | .katham => "kathaṃ" | .ittham => "itthaṃ"
  | x => x.text

def modify (a b : Event) (m : Manner) (v : String) (s : B058.Scope)
    (angry : Bool) : List Words :=
  let extra := match s with
    | .mainVerb => []
    | .object _ => (B058.sequenceForms a b (.plain 0)).flatMap fun
      | .single .ktva => freeKr m.free
      | _ => []
  manner m v s angry ++ extra

-- coverage: 3.4.21 | change_eq | A separate earlier change to an object permits free kṛtvā only with shared agency and precedence.
-- coverage: 3.4.27 | change_eq | A separately changed object defeats the omission test, even when the ordinary temporal branch remains.
-- coverage: 3.4.28 | change_eq | Even an indignant reply cannot restore the ṇamul compound for an actual separate change.
-- connects: Panini.Batch.B059 | Panini.Derivation.MotionLabels | change_eq | Failure of the omission test in the reply branch leaves only the independently licensed free gerund.
theorem change_eq (a b : Event) (m : Manner) (v x : String) (angry : Bool) :
    modify a b m v (.object x) angry =
      if prior a b then [[m.free,"kṛtvā"]] else [] := by
  by_cases h : prior a b <;>
    simp [modify, each_manner, B058.sequenceForms, h, B058.byFrequency, freeKr,
      MotionLabels.kr_forms]

/-! ## One inverse on all the displayed expressions

Reading retains whether the clause was a pending yad construction,
but identifies all strictly positive numbers of extra repetitions.
The words pin down the latter binary distinction. -/

inductive Request where
  | prohibit (p : String) (negative : Bool) (v : Prohibition)
  | trade (root : String) (reciprocal : Bool)
  | landmark (x y : Nat) (r : Relation)
  | sequence (a b : Event) (c : Clause) (extra : Nat)
  | adverb (a b : Event) (f : First)
  | name (a b : Event) (obj bad : Bool) (x : Name)
  | season (a b : Event) (t : Taste)
  | mannerOf (a b : Event) (m : Manner) (verb : String) (s : B058.Scope) (angry : Bool)

def forms : Request → List Words
  | .prohibit p b v => forbid p b v
  | .trade r b => (exchange r b).map fun w => [w]
  | .landmark x y r => (locate x y r).map fun w => [w]
  | .sequence a b c n => repeated a b c n
  | .adverb a b f => initial a b f
  | .name a b obj bad x => abuse a b obj bad x
  | .season a b t => flavor a b t
  | .mannerOf a b m v s angry => modify a b m v s angry

inductive Reading where
  | stop (alam : Bool) (v : Prohibition)
  | exchange
  | landmark (r : Relation)
  | temporal (yad many : Bool)
  | initial (f : First)
  | insult (x : Name)
  | seasoning (t : Taste)
  | adverbial (m : Manner)
  | separateChange (m : Manner)
  deriving DecidableEq, Repr

def classify : Request → Option Reading
  | .prohibit p b v =>
    if b ∧ (p = "अलम्" ∨ p = "खलु") then some (.stop (p == "अलम्") v) else none
  | .trade r b => if r = "मेङ्" ∧ b then some .exchange else none
  | .landmark x y r =>
    if (r = .near ∧ x < y) ∨ (r = .far ∧ y < x) then some (.landmark r) else none
  | .sequence a b c n =>
    if prior a b ∧ permitted c then some (.temporal (c != .independent) (n != 0)) else none
  | .adverb a b f => if prior a b then some (.initial f) else none
  | .name a b obj bad x => if prior a b ∧ obj ∧ bad then some (.insult x) else none
  | .season a b t => if prior a b then some (.seasoning t) else none
  | .mannerOf a b m _ s angry =>
    match s with
    | .mainVerb => if m.reply = false ∨ angry then some (.adverbial m) else none
    | .object _ => if prior a b then some (.separateChange m) else none

def readings : List Reading :=
  let adv := [Manner.anyatha,.evam,.katham,.ittham,.yatha,.tatha]
  [.stop true .doNot, .stop true .doNotCry, .stop false .doNot, .stop false .doNotCry,
   .exchange, .landmark .near, .landmark .far,
   .temporal false false,.temporal true false,.temporal false true,.temporal true true,
   .initial .agre,.initial .prathama,.initial .purva,.insult .cora,.insult .dasyu,
   .seasoning .svadu,.seasoning .sampanna,.seasoning .lavana] ++
    adv.map Reading.adverbial ++ adv.map Reading.separateChange

/-- Closed-form specification used by the inverse. -/
def alternatives : Reading → List Words
  | .stop p v => [[if p then "alaṃ" else "khalu", if v = .doNot then "kṛtvā" else "ruditvā"]]
  | .exchange => [["apamāya"],["apamitya"]]
  | .landmark .near => [["aprāpya"]]
  | .landmark .far => [["atikramya"]]
  | .temporal _ false => [["bhuktvā"]]
  | .temporal _ true => [["bhojam","bhojam"],["bhuktvā","bhuktvā"]]
  | .initial f => [[f.word,"bhojam"],[f.word,"bhuktvā"],[f.word,"bhuṅkte"]]
  | .insult x => [[x.text ++ "ṅkāram"]]
  | .seasoning t => [[t.text ++ "ṅkāram"],[t.text ++ "ṃ","kṛtvā"]]
  | .adverbial m => [[m.combined]]
  | .separateChange m => [[m.free,"kṛtvā"]]

theorem forms_iff (q : Request) (w : Words) :
    w ∈ forms q ↔ ∃ r, classify q = some r ∧ w ∈ alternatives r := by
  cases q with
  | prohibit p b v =>
    simp only [forms, (prohibition p b v).1, classify]
    split <;> simp [alternatives]
  | trade r b =>
    simp only [forms, (exchange_eq r b .bare).1, classify]
    split <;> simp [alternatives]
  | landmark x y r =>
    cases r <;> simp [forms, position_iff, classify, alternatives]
    · by_cases h : x < y <;> simp [h, alternatives, eq_comm]
    · by_cases h : y < x <;> simp [h, alternatives, eq_comm]
  | sequence a b c n =>
    simp only [forms, repeated_eq, classify]
    split
    · cases n <;> simp [alternatives]
    · simp
  | adverb a b f =>
    simp only [forms, initial_eq, classify]
    split <;> simp [alternatives]
  | name a b obj bad x =>
    simp only [forms, abuse_eq, classify]
    split <;> simp [alternatives]
  | season a b t =>
    simp only [forms, flavor_eq, classify]
    split <;> simp [alternatives]
  | mannerOf a b m v s angry =>
    cases s
    · simp only [forms, modify, each_manner, classify, true_and, List.append_nil]
      split <;> simp [alternatives]
    · simp only [forms, change_eq, classify]
      split <;> simp [alternatives]


def recover (w : Words) := readings.filter fun r => decide (w ∈ alternatives r)

def peers : Reading → List Reading
  | .temporal _ n => [.temporal false n,.temporal true n]
  | x => [x]

private theorem all_readings (r : Reading) : r ∈ readings := by
  cases r with
  | stop b v => cases b <;> cases v <;> decide
  | temporal y b => cases y <;> cases b <;> decide
  | exchange => decide
  | _ => rename_i x; cases x <;> decide

theorem inverse (q : Request) (w : Words) :
    w ∈ forms q ↔ ∃ r ∈ recover w, classify q = some r := by
  rw [forms_iff]
  simp only [recover, List.mem_filter, all_readings, true_and, decide_eq_true_eq]
  simp only [and_comm]

set_option maxHeartbeats 800000 in
private theorem classes :
    ∀ r ∈ readings, ∀ w ∈ alternatives r, recover w = peers r := by
  decide +kernel

/-- Among all the local readings, the only unresolved distinction
in a generated word list is whether an omitted surrounding yad clause
was pending. The two occurrences must be of the same gerund. -/
theorem recover_exact (q : Request) (w : Words) (h : w ∈ forms q) :
    ∃ r, classify q = some r ∧ recover w = peers r := by
  obtain ⟨r,hr,hw⟩ := (forms_iff q w).mp h
  exact ⟨r,hr,classes r (all_readings r) w hw⟩

theorem multiple_iff (q : Request) (w : Words) (h : w ∈ forms q) :
    (recover w).length = 2 ↔ ∃ y n, classify q = some (.temporal y n) := by
  obtain ⟨r,hr,hp⟩ := recover_exact q w h
  rw [hr,hp]
  cases r <;> simp [peers]

theorem recover_frequency (a b : Event) (c : Clause) (n : Nat) (w : Words)
    (h : w ∈ repeated a b c n) :
    prior a b ∧ permitted c = true ∧
      recover w = [.temporal false (n != 0),.temporal true (n != 0)] := by
  obtain ⟨r,hr,hp⟩ := recover_exact (.sequence a b c n) w h
  simp only [classify] at hr
  split at hr
  · rename_i ok
    obtain rfl := Option.some.inj hr
    exact ⟨ok.1,ok.2,hp⟩
  · contradiction

/-- Tests compare actual morphology and ordering rather than labels. -/
theorem controls :
    forbid "अलम्" true .doNotCry = [["alaṃ","ruditvā"]] ∧
    forbid "अलम्" false .doNot = [] ∧
    exchange "माङ्" true = [] ∧ exchange "मेङ्" false = [] ∧
    recover ["bhuktvā","bhojam"] = [] ∧ recover ["bhojam"] = [] ∧
    recover ["agre","bhojam","bhojam"] = [] ∧
    recover ["coraṅkāram"] = [.insult .cora] ∧
    recover ["sampannaṃ","kṛtvā"] = [.seasoning .sampanna] ∧
    recover ["lavaṇaṅkāram"] = [.seasoning .lavana] ∧
    recover ["itthaṅkāram"] = [.adverbial .ittham] ∧
    recover ["yathākāram"] = [.adverbial .yatha] ∧
    recover ["yathā","kṛtvā"] = [.separateChange .yatha] ∧
    recover ["agre","bhuṅkte"] = [.initial .agre] := by decide +kernel

end Panini.Derivation.PriorAction
