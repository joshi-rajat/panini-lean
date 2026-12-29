import Panini.Batch.B001
import Panini.Batch.B008
import Panini.Batch.B053
import Panini.Batch.B054
import Panini.Batch.B089
import Panini.Batch.B126
import Panini.Batch.B128
import Panini.Batch.B132
import Panini.Batch.B151
import Panini.Batch.B152
import Panini.Batch.B153
import Panini.Batch.B154
import Panini.Batch.B175
import Panini.Batch.B187
import Panini.Batch.B199
import Panini.Grammar.Phonemes

/-!
# Primary nominal stems, markers, and accent in 3.3.88–97

The inherited meaning variable describes the kṛt. The separate
instrumental relation in 4.4.20 describes the use of that derivative.
This file distinguishes both from the role of an object in composition.
As in B053, names presuppose a suitable designation. The paradigms
below supply selected lexemes and meanings, with independent controls,
without inferring all rival affixes in the language.

Outputs are complete nominal stems before inflection. SLP1 is used
internally and IAST externally. We show the accent peak only where
specified below, without post-accent tones. Absence of accent information
never means that no syllable has accent.

Kāśikā on the marked roots, including the prohibition on isolated
ktri derivatives in this construction. Root citations preserve
indicators but omit accent. See also 1.3.5, and the explicit analysis
of pac in the discussion of dhātu citations.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.88.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.89.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.20.htm
https://ashtadhyayi-lite.github.io/sutra/1.3.5.html
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/dhAtu-siddhiH/articles/svarUpaH/dhAtu-vijJNAnam/
-/

namespace Panini.Derivation.AbstractNouns

open Batch Grammar
open B053 (Use eligible Affix action)
open B008 (Phone oral)

def ka : Phone := .c (.stop .velar .voiceless)
def ca : Phone := .c (.stop .palatal .voiceless)
def ta : Phone := .c (.stop .dental .voiceless)
def na : Phone := .c (.stop .dental .nasal)
def nga : Phone := .c (.stop .velar .nasal)
def pa : Phone := .c (.stop .labial .voiceless)
def du : List Phone := [.c (.stop .retroflex .voiced), oral .u]
def tu : List Phone := [.c (.stop .retroflex .voiceless), oral .u]

/-- Partial transliteration of the overt residue. An unsupported
phone cannot be ignored silently. -/
def letter : Phone → Option Char
  | .c (.stop .velar .voiceless) => some 'k'
  | .c (.stop .palatal .voiceless) => some 'c'
  | .c (.stop .dental .voiceless) => some 't'
  | .c (.stop .dental .voicelessAsp) => some 'T'
  | .c (.stop .dental .nasal) => some 'n'
  | .c (.stop .labial .voiceless) => some 'p'
  | .c .r => some 'r' | .c .v => some 'v'
  | .c .sh => some 'S' | .c .ss => some 'z'
  | .v .a _ false => some 'a' | .v .i _ false => some 'i'
  | .v .u _ false => some 'u' | .v .e _ false => some 'e'
  | .v .vocalicR _ false => some 'f'
  | _ => none

/-- Exactly the six affixes in 88–97. -/
inductive Ending where
  | ktri | athuc | nang | nan | ki | ktin
  deriving DecidableEq, Repr

def Ending.affix : Ending → Affix
  | .ktri => .ktri | .athuc => .athuc | .nang => .nang
  | .nan => .nan | .ki => .ki | .ktin => .ktin

def taught : Ending → List Phone
  | .ktri => [ka,ta,.c .r,oral .i]
  | .athuc => [oral .a,.c (.stop .dental .voicelessAsp),oral .u,ca]
  | .nang => [na,oral .a,nga]
  | .nan => [na,oral .a,na]
  | .ki => [ka,oral .i]
  | .ktin => [ka,ta,oral .i,na]

def markers (k : Ending) := (B008.analyse (.affix false false) (taught k)).flatMap B008.Piece.lost
def body (k : Ending) := (B008.surface (.affix false false) (taught k)).mapM letter

-- coverage: 1.3.3 | suffix_record | Distinguish final c, ṅ and n markers, including the final n but not the initial n of nan.
-- coverage: 1.3.8 | suffix_record | The k of ktri, ktin and ki is an initial kṛt marker.
-- coverage: 1.3.9 | suffix_record | Compute overt residues and keep complete distinct marker histories for the six suffixes.
theorem suffix_record (k : Ending) :
    body k = some (match k with
      | .ktri => "tri".data | .athuc => "aTu".data | .nang | .nan => "na".data
      | .ki => ['i'] | .ktin => "ti".data) ∧
    (ka ∈ markers k ↔ k = .ktri ∨ k = .ki ∨ k = .ktin) ∧
    (na ∈ markers k ↔ k = .nan ∨ k = .ktin) ∧
    (nga ∈ markers k ↔ k = .nang) ∧ (ca ∈ markers k ↔ k = .athuc) := by
  cases k <;> decide

inductive Marked where
  | pac | vap | kr | vep | svi | ksu
  deriving DecidableEq, Repr

def citation : Marked → List Phone
  | .pac => du ++ [pa,oral .a,ca,.v .a .unspecified true,.c .ss]
  | .vap => du ++ [.c .v,oral .a,pa,.v .a .unspecified true]
  | .kr => B008.dukrn
  | .vep => tu ++ [.c .v,oral .e,pa,.v .vocalicR .unspecified true]
  | .svi => tu ++ [.v .o .unspecified true,.c .sh,.c .v,oral .i]
  | .ksu => tu ++ [ka,.c .ss,oral .u]

def Marked.root : Marked → String
  | .pac => "pac" | .vap => "vap" | .kr => "kṛ"
  | .vep => "vep" | .svi => "śvi" | .ksu => "kṣu"

def Marked.tag : Marked → String
  | .pac | .vap | .kr => "ḍu"
  | _ => "ṭu"

def normalize (ps : List Phone) : Option (String × String) := do
  let .opening c .u :: rest := B008.analyse .root ps | none
  let tag ← match c with
    | .stop .retroflex .voiced => some "ḍu"
    | .stop .retroflex .voiceless => some "ṭu"
    | _ => none
  let r ← (rest.flatMap B008.Piece.overt).mapM letter
  guard (!r.isEmpty)
  return (tag, ← Phonemes.slpToIAST? (String.mk r))

def license (u : Use) (ps : List Phone) : Option (Affix × String) := do
  let (tag, r) ← normalize ps
  return (← B053.markedAffix u (tag ++ r).data, r)

-- coverage: 1.3.2 | citation_test | Nasal vowels within ḍupac, ḍuvap, ṭuvep and ṭuśvi citations vanish before root spelling.
-- coverage: 1.3.5 | citation_test | The compound opening marker is required even after all indicatory sounds have been removed.
-- connects: Panini.Batch.B008 | Panini.Batch.B053 | citation_test | Actual initial it pairs select distinct affixes. Replaying just the surviving material cannot reproduce this selection.
theorem citation_test (u : Use) (r : Marked) :
    normalize (citation r) = some (r.tag,r.root) ∧
    license u (citation r) =
      (if eligible u then some ((if r.tag = "ḍu" then .ktri else .athuc),r.root)
       else none) ∧
    license u (B008.surface .root (citation r)) = none ∧
    license u du = none ∧ license u tu = none := by
  unfold license B053.markedAffix
  cases eligible u <;> cases r <;> decide +kernel

def beforeAthu (r : String) : Option String := do
  let s ← match r with
    | "vep" => some "vep" | "śvi" => some "Svi" | "kṣu" => some "kzu"
    | _ => none
  let z ← body .athuc
  let onset ← z.head?
  let stem := B175.regular s.data .simple {kind := .ardha, first := onset}
  let expansion := fun (x : Sound) =>
    (B126.beforeVowel (.p x)).map fun p => B175.code p.radical
  let left := match stem.reverse with
    | 'e' :: xs => xs.reverse ++ expansion .e
    | 'o' :: xs => xs.reverse ++ expansion .o
    | _ => stem
  Phonemes.slpToIAST? (String.mk (left ++ z))

def ktriCore (r : String) : Option String := do
  let z ← body .ktri
  let host ← match r with
    | "pac" =>
      (B187.finals (B187.verb "pac") ⟨['p','a'],'c',z⟩).head?.map (fun c => ['p','a',c])
    | "vap" =>
      if ka ∈ markers .ktri then some (B128.samprasarana .v .root 'a' ['p']) else none
    | "kṛ" =>
      some (B175.regular "kf".data .simple
        {kind := .ardha, first := 't', mark := if ka ∈ markers .ktri then .kit else .free})
    | _ => none
  Phonemes.slpToIAST? (String.mk host)

def result (s : String) (src : B089.Source) : List String :=
  ((body .ktri).bind fun xs => Phonemes.slpToIAST? (String.mk xs)).toList.flatMap fun tri =>
    (B089.resultOf src (.ktri s)).filterMap (B089.render (s ++ tri))

-- coverage: 4.4.20 | obligatory | For any supplied pre-tri allomorph only the instrumental result relation yields the derivative in ma.
-- connects: Panini.Batch.B008 | Panini.Batch.B089 | obligatory | The audible tri recovered from ktri is the actual input for compulsory map, unlike numeral tri.
theorem obligatory (s : String) (src : B089.Source) :
    result s src = (if src = .instr then [s ++ "trima"] else []) ∧
    B089.resultOf src (.nominal "tri") = [] := by
  have hs : (body .ktri).bind (fun xs => Phonemes.slpToIAST? (String.mk xs)) =
      some "tri" := by decide
  rw [result, hs]
  cases src <;> simp [B089.resultOf, B089.render, String.append_assoc] <;> rfl

def initialForms (u : Use) (ps : List Phone) (src : Option B089.Source) : List String :=
  (license u ps).toList.flatMap fun pair =>
    match pair.1, src with
    | .ktri, some rel => (ktriCore pair.2).toList.flatMap (result · rel)
    | .athuc, none => (beforeAthu pair.2).toList
    | _, _ => []

-- coverage: 3.3.88 | marked_realization | Pac, vap and kṛ licensed from ḍu require the result suffix. No free ktri noun is emitted.
-- coverage: 3.3.89 | marked_realization | Vep, śvi and kṣu licensed from ṭu yield vepathu, śvayathu and kṣavathu without map.
-- connects: Panini.Batch.B053 | Panini.Batch.B089 | marked_realization | Match the independent marker-based selection and secondary derivation against the six local named results.
-- connects: Panini.Batch.B175 | Panini.Batch.B126 | marked_realization | Final guṇa feeds the e or o expansion before athu.
theorem marked_realization (u : Use) (r : Marked) (src : Option B089.Source) :
    initialForms u (citation r) src =
      if src = none ∨ src = some .instr then
        (B053.markedStem u (r.tag ++ r.root) src.isSome).toList.map B053.Form.stem
      else [] := by
  rw [initialForms, (citation_test u r).2.1]
  unfold B053.markedStem B053.markedAffix
  cases src with
  | none => cases eligible u <;> cases r <;> decide +kernel
  | some k => cases eligible u <;> cases k <;> cases r <;> decide +kernel


/-! ### The two suffixes whose overt material is na

Following the examples, only the yāc formation here has a final
feminine ā. This gender choice is supplied. For pracch take the
Kāśikā's unsamprasārita base. The pitch of naṅ remains unspecified.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.90.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.91.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.19.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.44.htm
-/

def following (c : Char) (m : B199.Member) : Char :=
  let initial := match c with
    | 'c' => (B199.Coronal.palatal, B199.Member.stop .first)
    | 'j' => (.palatal,.stop .third)
    | 'S' => (.palatal,.sib)
    | 'z' => (.retroflex,.sib)
    | _ => (.dental,.stop .first)
  B175.code (B199.contact .internal initial.1 initial.2 .dental m).2

def nJoin (left : String) (feminine : Bool) : Option String := do
  let last ← left.data.getLast?
  let n := following last (.stop .nasal)
  Phonemes.slpToIAST? (String.mk (left.data ++ [n, if feminine then 'A' else 'a']))

def nSpell (k : Ending) (s : String) : List String :=
  match body k with
  | some ['n','a'] =>
    let mark := if nga ∈ markers k then B151.Mark.ngit else .unmarked
    (B151.verb (.other 'n' mark) s).filterMap (nJoin · (s == "yAc"))
  | _ => []

def nForms (u : Use) (s : String) : List B053.Form :=
  let k := if s = "svap" then Ending.nan else .nang
  if eligible u && ["yaj","yAc","yat","vicC","pracC","rakz","svap"].contains s then
    (nSpell k s).map fun w =>
      ⟨k.affix, w, if na ∈ markers k then .initial else .unmarked⟩
  else []

-- coverage: 3.3.90 | nasal_replay | Compute all six naṅ formations in the event or named nonagent setting, including the feminine yācñā.
-- coverage: 3.3.91 | nasal_replay | Only svap takes nan in this selection and is assigned initial accent from its marker.
-- coverage: 6.4.19 | nasal_replay | Cch becomes ś before n in vicch and pracch.
-- coverage: 8.4.40 | nasal_replay | J and c attract the dental nasal in yajña and yācñā.
-- coverage: 8.4.41 | nasal_replay | Internal ṣ attracts the following nasal in rakṣṇa.
-- coverage: 8.4.44 | nasal_replay | A preceding ś blocks palatalization of n in viśna and praśna.
-- connects: Panini.Batch.B151 | Panini.Batch.B199 | nasal_replay | The resulting ś does not attract n in viśna and praśna, a different outcome from the two palatal stops.
-- connects: Panini.Batch.B008 | Panini.Batch.B053 | nasal_replay | Reconstruct the two suffix identities and initial-accent annotation from their distinct markers despite equal na residues.
theorem nasal_replay (u : Use) :
    ["yaj","yAc","yat","vicC","pracC","rakz","svap"].flatMap (nForms u) =
      (B053.nangRoots ++ ["svap"]).filterMap (B053.nasal u) ∧
    (nForms u "svap" = [⟨.nan,"svapna",.initial⟩] ↔ eligible u = true) := by
  unfold nForms B053.nasal
  cases eligible u <;> decide +kernel

theorem nasal_contrast :
    body .nan = body .nang ∧ markers .nan ≠ markers .nang ∧
    ["yaj","yAc","yat","vicC","pracC","rakz","svap"].flatMap
      (fun r => (nForms action r).map B053.Form.stem) =
        ["yajña","yācñā","yatna","viśna","praśna","rakṣṇa","svapna"] := by
  decide +kernel

/-! ### A ghu root and the ki derivative

Take dā 'give' and dhā 'place'. Contrast the excluded dāp with the
same visible dā and pā outside ghu. The preceding stem is supplied
in composition form, with its grammatical relation kept separately.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.92.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.93.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.64.htm
-/

inductive GhuTest where
  | give | place | dap | drink
  deriving DecidableEq, Repr

def GhuTest.id : GhuTest → B001.Root
  | .give => .duda | .place => .dudha | .dap => .dap | .drink => .paa

def GhuTest.stem : GhuTest → String
  | .give | .dap => "dā" | .place => "dhā" | .drink => "pā"

def GhuTest.onset : GhuTest → Char
  | .give | .dap => 'd' | .place => 'D' | .drink => 'p'

def dropA (root : GhuTest) (k : Ending) : Option String := do
  let z ← body k
  let tag := if ka ∈ markers k then B154.Marker.kit else .plain
  let left := B154.beforeVowel [root.onset] ⟨z,tag,true,false⟩
  Phonemes.slpToIAST? (String.mk (left ++ z))

def ki (u : Use) (rel : B053.LeftRole) (left : String) (root : GhuTest) :
    Option B053.Form := do
  guard (B001.isGhu root.id)
  let accepted ← B053.ki u rel left root.stem
  guard (accepted.krt = .ki)
  let stem ← dropA root .ki
  return ⟨.ki, left ++ stem, .unmarked⟩

-- coverage: 6.4.64 | vowel_trigger | The vowel-initial kit ki removes ā from dā and dhā, in contrast to the t-initial kit control at this step.
-- connects: Panini.Batch.B008 | Panini.Batch.B154 | vowel_trigger | The same k marker accompanies two different overt onsets, only one causing ā deletion.
theorem vowel_trigger :
    dropA .give .ki = some "di" ∧ dropA .place .ki = some "dhi" ∧
    dropA .give .ktin = some "dāti" ∧ dropA .place .ktin = some "dhāti" := by
  decide +kernel

-- coverage: 3.3.92 | ki_exact | Before ki, preverb use requires an eligible meaning as well as genuine ghu identity.
-- coverage: 3.3.93 | ki_exact | For the preceding-object use, the result must denote a named locus.
-- connects: Panini.Batch.B001 | Panini.Batch.B053 | ki_exact | Ghu status restricts the simple dā or dhā spelling test, excluding dāp.
-- connects: Panini.Batch.B053 | Panini.Batch.B154 | ki_exact | Compute the licensed derivative with the actual vowel-initial kit operation.
theorem ki_exact (u : Use) (rel : B053.LeftRole) (left : String) (r : GhuTest) :
    ki u rel left r =
      (if r = .dap then none else B053.ki u rel left r.stem) ∧
    ((ki u rel left r).isSome = true ↔
      (r = .give ∨ r = .place) ∧
       ((rel = .preverb ∧ eligible u = true) ∨
        (rel = .object ∧ u.role = .locus ∧ u.named = true))) := by
  have hd : String.mk "dā".toList.dropLast ++ "i" = "di" := rfl
  have hh : String.mk "dhā".toList.dropLast ++ "i" = "dhi" := rfl
  have hd₁ : B001.isGhu .duda = true := by decide
  have hd₂ : B001.isGhu .dudha = true := by decide
  have hd₃ : B001.isGhu .dap = false := by decide
  have hd₄ : B001.isGhu .paa = false := by decide
  cases r <;> cases rel <;>
    simp [ki, guard, GhuTest.id, GhuTest.stem, B053.ki, B053.ghuSample, hd₁, hd₂, hd₃, hd₄,
      String.append_assoc, hd, hh, vowel_trigger.1, vowel_trigger.2.1] <;>
    split <;> simp_all

theorem ki_examples :
    ki action .preverb "pra" .give = some ⟨.ki,"pradi",.unmarked⟩ ∧
    ki action .preverb "pra" .dap = none ∧
    ki action .preverb "pra" .place = some ⟨.ki,"pradhi",.unmarked⟩ ∧
    ki ⟨.locus,true⟩ .object "jala" .place = some ⟨.ki,"jaladhi",.unmarked⟩ ∧
    ki ⟨.patient,true⟩ .object "jala" .place = none ∧
    ki action .object "jala" .place = none := by decide +kernel


/-! ### Feminine event nouns

The two short-vowel roots illustrate the default. We compute only the
ktin member for kṛ here, leaving the other two analyses in B053.
For the protected and accented rows below, the dictionary supplies
the pre-ti allomorphs except for pac, av and san. Accent overrides on
ktin refer to mantra usage specifically. In the unprefixed event sample
the ordinary noun of wishing from iṣ uses śa instead.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.94.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.95.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.96.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.97.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.100.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.101.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.20.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.42.htm
-/

def shortTi (f : Bool) (u : Use) (r : String) : Option String := do
  let .ktin ← B053.regular f u (.simple [.consonant,.short] false) | none
  let s ← match r with
    | "ci" => some "ci"
    | "kṛ" => some "kf"
    | _ => none
  let z ← body .ktin
  let onset ← z.head?
  let stem := B175.regular s.data .simple
    {kind := .ardha, first := onset, mark := if ka ∈ markers .ktin then .kit else .free}
  Phonemes.slpToIAST? (String.mk (stem ++ z))

-- coverage: 3.3.94 | short_default | The feminine and meaning gates apply together, with k blocking guṇa before ti.
-- connects: Panini.Batch.B053 | Panini.Batch.B175 | short_default | Apply the marked default suffix to the short final i and ṛ.
theorem short_default (f : Bool) (u : Use) :
    (shortTi f u "ci", shortTi f u "kṛ") =
      if f && eligible u then (some "citi", some "kṛti") else (none, none) := by
  unfold shortTi B053.regular
  cases f <;> cases eligible u <;> decide +kernel

def align : Affix → Option B054.Affix
  | .ktin => some .ktin | .sha => some .sha | .kyap => some .kyap | _ => none

-- coverage: 3.3.100 | kr_alternatives | The two additional feminine event formations kriyā and kṛtyā coexist with the default kṛti.
-- connects: Panini.Batch.B053 | Panini.Batch.B054 | kr_alternatives | Compare the entire ordered list of realized kṛ choices to the downstream feminine inventory.
theorem kr_alternatives :
    let forms := B053.feminineForms action false "" "kṛ"
    forms.map (fun f => align f.krt) = (B054.feminine .kr).map some ∧
    forms.map B053.Form.stem = ["kriyā","kṛtyā"] ++ (shortTi true action "kṛ").toList ∧
    initialForms action (citation .kr) (some .instr) = ["kṛtrima"] := by
  decide +kernel

def tiLeft (r : String) (z : List Char) : Option String :=
  match r with
  | "pac" => (B187.finals (B187.verb "pac") ⟨['p','a'],'c',z⟩).head?.map
      (fun c => String.mk ['p','a',c])
  | "av" => some (B152.contract "av" .ktin)
  | "san" => (B153.nasal .san .ktin).head?.map String.mk
  | "sthā" => some "sTi" | "gā" => some "gI" | "pā" => some "pI"
  | "vṛṣ" => some "vfz" | "iṣ" | "yaj" => some "iz" | "man" => some "ma"
  | "vid" => some "vit" | "bhū" => some "BU" | "vī" => some "vI" | "rā" => some "rA"
  | "yu" => some "yU" | "ju" => some "jU" | "hi" => some "he" | "kīrtay" => some "kIr"
  | _ => none

def ti (r : String) : Option String := do
  let z ← body .ktin
  let 't' :: rest := z | none
  let s ← tiLeft r z
  let last ← s.data.getLast?
  let onset := following last (.stop .first)
  Phonemes.slpToIAST? (String.mk (s.data ++ onset :: rest))

def retained (f : Bool) (u : Use) (left r : String) : Option String := do
  guard f
  let a ← B053.protectedTi u left r
  guard (a.krt = .ktin)
  return left ++ (← ti r)

-- coverage: 3.3.95 | protected_event | In the protected ktin branch, event meaning is required even for a designated instrument. No claim of exclusivity against aṅ.
-- connects: Panini.Batch.B053 | Panini.Batch.B187 | protected_event | Derive pakti through the same pac alternation used before tri and test all four event licences.
theorem protected_event (f : Bool) (u : Use) (left r : String) :
    retained f u left r =
      if f ∧ u.role = .event ∧ r ∈ B053.protectedRoots then
        some (left ++ B053.tiStem r) else none := by
  have h : r ∈ B053.protectedRoots → ti r = some (B053.tiStem r) := by
    simp only [B053.protectedRoots, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl) <;> decide +kernel
  by_cases hr : r ∈ B053.protectedRoots
  · cases f <;> by_cases e : u.role = .event <;>
      simp [retained, guard, B053.protectedTi, hr, e, h hr]
  · simp [retained, B053.protectedTi, hr, guard]

theorem protected_examples :
    retained true action "pra" "sthā" = some "prasthiti" ∧
    retained true action "ud" "gā" = some "udgīti" ∧
    retained true action "pra" "pā" = some "prapīti" ∧
    retained true action "" "pac" = some "pakti" ∧
    retained true ⟨.instrument,true⟩ "" "pac" = none := by decide +kernel


/-! ### The n marker and the observable pitch

There is precisely one vowel before ti in every accented example
below. Reconstruct the relevant final marker for the B132 pitch test
from the lost sounds. At this stage the manuscript spelling of the
suffix alone would wrongly predict suffix accent. In the special
classes in 96 and 97 that same suffix accent is prescribed.
-/

def pool := B053.mantraRoots ++ B053.fixedRoots

def ordinary : B132.Pattern :=
  B132.byMarker 0 1 (if na ∈ markers .ktin then "ktin" else "ti")

def melody (m : Bool) (r : String) : B132.Pattern :=
  if r ∈ B053.fixedRoots ∨ (m = true ∧ r ∈ B053.mantraRoots)
  then B132.acute 1 0 else ordinary

-- coverage: 6.1.197 | hidden_n | The n marker yields the initial peak on the two-vowel default. Re-evaluating the bare ti gives a different peak.
-- connects: Panini.Batch.B008 | Panini.Batch.B132 | hidden_n | The erased n determines the default accent by the marker calculation, despite its absence from ti.
theorem hidden_n :
    ordinary = B132.acute 0 1 ∧
    (body .ktin).map (fun xs => B132.byMarker 0 1 (String.mk xs)) =
      some (B132.acute 1 0) ∧ ordinary ≠ B132.acute 1 0 := by decide

theorem one_acute (m : Bool) (r : String) :
    (melody m r).length = 2 ∧ (melody m r).count .udatta = 1 ∧
    ((melody m r).idxOf .udatta = 1 ↔
      r ∈ B053.fixedRoots ∨ (m = true ∧ r ∈ B053.mantraRoots)) := by
  rw [melody, hidden_n.1]
  split <;> simp_all [(B132.one_peak 1 0).1, (B132.one_peak 0 1).1,
    (B132.one_peak 1 0).2.1, (B132.one_peak 0 1).2.1,
    (B132.one_peak 1 0).2.2, (B132.one_peak 0 1).2.2]

/-- Compute the unprefixed feminine event sample independently of
B053's precomputed stems. The additional allomorph icch is supplied.
No pitch is specified here for the śa formation. -/
def event (m : Bool) (r : String) : Option B053.Form := do
  guard (r ∈ pool)
  if r = "iṣ" ∧ m = false then return ⟨.sha,"icchā",.unmarked⟩
  let s ← ti r
  let a := if (melody m r).idxOf .udatta = 0 then B053.Accent.initial else .suffix
  return ⟨.ktin,s,a⟩

-- coverage: 3.3.96 | event_replay | Mantra recovers suffix accent in all eight examples, taking ktin even for the event iṣ.
-- coverage: 3.3.97 | event_replay | Across the two registers the six lexical items retain suffix accent.
-- coverage: 3.3.101 | event_replay | The ordinary iṣ action noun icchā replaces the mantra ktin branch.
-- coverage: 6.4.20 | event_replay | The contraction of av supplies ū in ūti.
-- coverage: 6.4.42 | event_replay | The nasal operation on san before ktin supplies sā in sāti.
-- connects: Panini.Batch.B053 | Panini.Batch.B132 | event_replay | The two-vowel pitch, including the marker default and the two overrides, yields the same analyses as the lexical reading list.
-- connects: Panini.Batch.B053 | Panini.Batch.B152 | event_replay | Feed the contracted pre-ti av into both register analyses.
-- connects: Panini.Batch.B053 | Panini.Batch.B153 | event_replay | Compute the pre-ti san by nasal replacement in both register analyses.
theorem event_replay (m : Bool) (r : String) (hr : r ∈ pool) :
    (event m r).toList = B053.feminineForms action m "" r := by
  have h : pool.map (fun x => (event m x).toList) =
      pool.map (B053.feminineForms action m "") := by cases m <;> decide +kernel
  exact List.map_eq_map_iff.mp h r hr

/-- Place a combining acute after a selected IAST vowel. This is
restricted to the monophthong spellings in the present list. -/
def writePeak (i : Nat) : List Char → List Char
  | [] => []
  | c :: cs =>
    if c ∈ "aāiīuūṛṝeo".data then
      if i = 0 then c :: '́' :: cs else c :: writePeak (i-1) cs
    else c :: writePeak i cs

def display (tone : Bool) (f : B053.Form) : String :=
  if tone then match f.tone with
    | .unmarked => f.stem
    | .initial => String.mk (writePeak 0 f.stem.data)
    | .suffix => String.mk (writePeak 1 f.stem.data)
  else f.stem

def spelling (tone m : Bool) (r : String) :=
  (event m r).map (display tone)

theorem mantra_spellings :
    B053.mantraRoots.filterMap (spelling true true) =
      ["vṛṣṭí","iṣṭí","paktí","matí","vittí","bhūtí","vītí","rātí"] ∧
    B053.mantraRoots.filterMap (spelling true false) =
      ["vṛ́ṣṭi","icchā","pákti","máti","vítti","bhū́ti","vī́ti","rā́ti"] ∧
    B053.fixedRoots.filterMap (spelling true false) =
      ["ūtí","yūtí","jūtí","sātí","hetí","kīrtí"] := by decide +kernel


/-! ### Recovering readings

Only unprefixed feminine events in the fourteen-root pool are in
the inverse. A reading is the root and whether this is mantra usage.
A word with a combining accent is an observation of pitch, except
for icchā where we leave the accent unrecorded throughout. Matching
is literal, with no Unicode normalization.
-/

def readings (tone : Bool) (word : String) : List (String × Bool) :=
  (pool.flatMap fun r => [(r,false),(r,true)]).filter
    (fun p => spelling tone p.2 p.1 == some word)

theorem readings_iff (tone m : Bool) (r w : String) :
    (r,m) ∈ readings tone w ↔ r ∈ pool ∧ spelling tone m r = some w := by
  cases m <;> simp [readings]

def recovered (tone m : Bool) (r : String) : List (String × Bool) :=
  (spelling tone m r).toList.flatMap (readings tone)

/-- Recovery is exact for every generated observation. No word in
the sample loses its root. Without pitch only the wish contrast
identifies register. With pitch the six fixed roots remain ambiguous. -/
theorem recovery (tone m : Bool) (r : String) (hr : r ∈ pool) :
    recovered tone m r =
      if r = "iṣ" ∨ (tone = true ∧ r ∈ B053.mantraRoots) then [(r,m)]
      else [(r,false),(r,true)] := by
  have all : pool.map (recovered tone m) =
      pool.map (fun x => if x = "iṣ" ∨ (tone = true ∧ x ∈ B053.mantraRoots)
        then [(x,m)] else [(x,false),(x,true)]) := by
    cases m <;> cases tone <;> decide +kernel
  exact List.map_eq_map_iff.mp all r hr

theorem no_register_decider :
    ¬ ∃ f : String → Bool, ∀ m r w, r ∈ B053.fixedRoots →
      spelling true m r = some w → f w = m := by
  rintro ⟨f,h⟩
  have a := h false "san" "sātí" (by decide) (by decide)
  have b := h true "san" "sātí" (by decide) (by decide)
  exact Bool.false_ne_true (a.symm.trans b)

theorem contrasts :
    readings true "pákti" = [("pac",false)] ∧
    readings true "paktí" = [("pac",true)] ∧
    readings false "pakti" = [("pac",false),("pac",true)] ∧
    readings true "ū́ti" = [] ∧
    readings true "íṣṭi" = [] ∧
    readings false "iṣṭi" = [("iṣ",true)] ∧
    readings false "icchā" = [("iṣ",false)] := by decide +kernel

/-- A counterexample to extending the preceding uniqueness claim
to unrestricted meanings. In B053 the same iṣṭi spelling also has
two distinct instrument analyses. -/
theorem beyond_events :
    let instrument : Use := ⟨.instrument,true⟩
    ti "iṣ" = some "iṣṭi" ∧ ti "yaj" = ti "iṣ" ∧
    B053.feminineForms instrument false "" "yaj" =
      B053.feminineForms instrument false "" "iṣ" ∧
    (B053.feminineForms instrument false "" "yaj").map (display false) =
      (spelling false true "iṣ").toList ∧
    (B053.feminineForms action false "" "yaj").map (display false) = ["ijyā"] := by
  decide +kernel

end Panini.Derivation.AbstractNouns
