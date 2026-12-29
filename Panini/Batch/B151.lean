import Std

/-!
# Aṣṭādhyāyī 6.3.139 and 6.4.1–19 — length and substitution at a stem boundary

Source IDs follow the project's Pāṇini data (ashtadhyayi-com/data, 1ad4bfdf).
Interpretation, examples and contrasts follow the Kāśikāvṛtti ad loc.
* https://sa.wikisource.org/wiki/काशिकावृत्तिः/षष्टोध्यायः (6.3.139–6.4.19)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.2.htm
  (also the Nyāsa on aṇ, the internal consonant and finality)
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.6.htm
  (also the Laghu-Siddhānta-Kaumudī on nṛ)
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.12.htm
  (restriction to śi, with the extension to su in the next rule)
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.16.htm
  (gam as replacement for iṅ)
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.18.htm
  (iṭ, lyap, and the exception to obligatory lengthening)
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.19.htm
  (replacement of cch including tuk, and of v)

This is a local derivation stage. Input uses SLP1, one character per phoneme.
The caller supplies segmentation, derivational provenance and the actual
affix at this stage. Output normally shows the stem alone. No accent,
reduplication, other substitutions, nasal deletion, retroflexion or subsequent
sandhi is inferred. Negative results exclude only changes studied here.
-/

namespace Panini.Batch.B151

/-- Store the final phoneme at the head, so locations 0, 1 and 2 count from the right. -/
abbrev RWord := List Char

def revWord (s : String) : RWord := s.toList.reverse

def spell (w : RWord) : String := String.mk w.reverse

def lengthen : Char → Char
  | 'a' => 'A'
  | 'i' => 'I'
  | 'u' => 'U'
  | 'f' => 'F'
  | c => c

def longAt : Nat → RWord → RWord
  | _, [] => []
  | 0, c :: w => lengthen c :: w
  | n+1, c :: w => c :: longAt n w

theorem longAt_size (n : Nat) (w : RWord) : (longAt n w).length = w.length := by
  induction n generalizing w with
  | zero => cases w <;> rfl
  | succ n ih => cases w <;> simp [longAt, ih]

/-- Lengthening changes no phonemes to the left or right of the chosen vowel. -/
theorem longAt_context (left right : RWord) (c : Char) :
    longAt right.length (right ++ c :: left) = right ++ lengthen c :: left := by
  induction right with
  | nil => rfl
  | cons _ _ ih => simp [longAt, ih]

inductive Change where
  | keep
  | must (index : Nat)
  | may (index : Nat)
  | replace (count : Nat) (sound : Char)
  deriving DecidableEq, Repr

/-- An optional operation keeps the unchanged stem as the first alternative. -/
def Change.run (p : Change) (w : RWord) : List RWord :=
  match p with
  | .keep => [w]
  | .must n => [longAt n w]
  | .may n => [w, longAt n w]
  | .replace n c => [c :: w.drop n]

theorem optional_exact (n : Nat) (w out : RWord) :
    out ∈ (Change.may n).run w ↔ out = w ∨ out = longAt n w := by
  simp [Change.run]

/-- A 6.4 operation is computed entirely on the aṅga. The material preceding
it (such as an upasarga) is rejoined only after this local operation. -/
def onAnga (rule : RWord → Change) (prior stem : RWord) : List RWord :=
  ((rule stem).run stem).map (fun w => w ++ prior)

theorem anga_scope (rule : RWord → Change) (prior stem out : RWord) :
    out ∈ onAnga rule prior stem ↔
      ∃ base ∈ (rule stem).run stem, base ++ prior = out := by
  simp only [onAnga, List.mem_map]

/-! ## Samprasāraṇa

The origin records the yaṇ replaced to produce the *last* sound, if any.
Only i and u are used for lengthening here. An internal samprasāraṇa does
not give a final mark. Compound examples assume a licensed compound with a
following member under 6.3.1. No derivation of that compound is attempted.
-/
inductive Source where
  | plain | fromY | fromV | fromR | fromL
  deriving DecidableEq, Repr

def derivedIU : Source → RWord → Bool
  | .fromY, 'i' :: _ => true
  | .fromV, 'u' :: _ => true
  | _, _ => false

def compound (src : Source) (first second : RWord) : RWord :=
  second ++ (if !second.isEmpty && derivedIU src first then longAt 0 first else first)

-- coverage: 6.3.139 | compoundDerivedI | Length of final i from y before a nonempty following compound member.
theorem compoundDerivedI (xs ys : RWord) (c : Char) :
    compound .fromY ('i' :: xs) (c :: ys) = (c :: ys) ++ 'I' :: xs ∧
    compound .plain ('i' :: xs) (c :: ys) = (c :: ys) ++ 'i' :: xs ∧
    compound .fromY ('i' :: xs) [] = 'i' :: xs := by
  exact ⟨rfl, rfl, rfl⟩

example : spell (compound .fromY (revWord "kArIzaganDi") (revWord "putra")) =
    "kArIzaganDIputra" := by decide

def consonant (c : Char) : Bool :=
  "kKgGNcCjJYwWqQRtTdDnpPbBmyrlvSzsh".toList.contains c

def afterHal (src : Source) (stem : RWord) : Change :=
  match stem with
  | _ :: c :: _ => if derivedIU src stem && consonant c then .must 0 else .keep
  | _ => .keep

-- coverage: 6.4.1 | externalHal | The consonant of any preceding material cannot license lengthening on a one-sound anga.
theorem externalHal (prior : RWord) (v : Char) (src : Source) :
    onAnga (afterHal src) prior [v] = [v :: prior] := by
  rfl

-- coverage: 6.4.2 | internalHal | Lengthen stem-final i or u from y or v only after an internal consonant.
theorem internalHal (xs : RWord) (c : Char) (hc : consonant c = true) :
    onAnga (afterHal .fromY) [] ('i' :: c :: xs) = ['I' :: c :: xs] ∧
    onAnga (afterHal .fromV) [] ('u' :: c :: xs) = ['U' :: c :: xs] ∧
    onAnga (afterHal .plain) [] ('u' :: c :: xs) = ['u' :: c :: xs] := by
  simp [onAnga, afterHal, derivedIU, hc, Change.run, longAt, lengthen]

example : onAnga (afterHal .fromV) [] (revWord "hu") = [revWord "hU"] ∧
    onAnga (afterHal .fromV) (revWord "nir") (revWord "u") = [revWord "niru"] ∧
    afterHal .fromR (revWord "tf") = .keep ∧
    afterHal .fromY (revWord "viD") = .keep ∧
    afterHal .fromY (revWord "ai") = .keep := by decide

/-! ## Nominal stem changes

Cases are supplied after resolution of the sup ending. The first five strong
endings below mean the non-neuter uses. Śi is the neuter plural substitute.
The separate sambuddhi constructor is the singular vocative. The genitive
plural with nuṭ is distinct from bare ām. Vedic examples are restricted to
the cited contexts where chandas (6.4.5) or nigama (6.4.9) applies.
-/

inductive Register where
  | ordinary | vedic
  deriving DecidableEq, Repr

inductive Ending where
  | su | au | jas | am | auT | shi
  | sambuddhi | nAm | bareAm | locative
  deriving DecidableEq, Repr

def strong : Ending → Bool
  | .su | .au | .jas | .am | .auT | .shi => true
  | _ => false

/-- tṛn and tṛc distinguish agent derivatives. The atu class includes
matup, ktavatu and ḍavatu, before num. The root tag marks dhātu-final as. -/
inductive Formation where
  | lexical | trn | trc | atu | root
  deriving DecidableEq, Repr

def beforeNam (r : Register) (w : RWord) : Change :=
  match w with
  | 'n' :: _ => .must 1
  | 'f' :: _ =>
      if w == revWord "tisf" || w == revWord "catasf" then
        if r == .vedic then .may 0 else .keep
      else if w == revWord "nf" then .may 0 else .must 0
  | 'a' :: _ | 'i' :: _ | 'u' :: _ => .must 0
  | _ => .keep

/-- Check in, han, pūṣan and aryaman at the right edge of an n-stem.
The head n has already been removed for the comparison. -/
def restrictedN (v : Char) (xs : RWord) : Bool :=
  v == 'i' || (v == 'a' && (xs.head? == some 'h' ||
    (revWord "pUz").isPrefixOf xs || (revWord "aryam").isPrefixOf xs))

/-- Śi and non-vocative su take priority over the general n-stem rule
for the restricted class. The ṣ test looks immediately left of the vowel. -/
def beforeStrongN (r : Register) (e : Ending) (v : Char) (xs : RWord) : Change :=
  if restrictedN v xs then
    if e == .shi || e == .su then .must 1 else .keep
  else if r == .vedic && xs.head? == some 'z' then .may 1
  else .must 1

/-- Listed ṛ-stems enter this comparison after guṇa, with -ar.
The lexemes are tested as whole words in this fragment. -/
def apClass (d : Formation) (w : RWord) : Bool :=
  match w with
  | 'r' :: 'a' :: _ =>
      d == .trn || d == .trc ||
      ["svasar", "naptar", "nezwar", "tvazwar", "kzattar",
       "hotar", "potar", "praSAstar"].any (fun s => w == revWord s)
  | _ => w == revWord "ap"

def preNumOrAs (d : Formation) : RWord → Bool
  | 't' :: 'a' :: _ => d == .atu
  | 's' :: 'a' :: _ => d != .root
  | _ => false

def strongRule (r : Register) (e : Ending) (d : Formation) (w : RWord) : Change :=
  match w with
  | 'n' :: v :: xs => beforeStrongN r e v xs
  | 's' :: 'n' :: _ => .must 2
  | 't' :: 'n' :: _ => if w == revWord "mahant" then .must 2 else .keep
  | _ =>
      if apClass d w || (e == .su && preNumOrAs d w) then .must 1 else .keep

def nominalRule (r : Register) (e : Ending) (d : Formation) (w : RWord) : Change :=
  if e == .nAm then beforeNam r w
  else if strong e then strongRule r e d w else .keep

def nominal (r : Register) (e : Ending) (d : Formation) (w : RWord) : List RWord :=
  (nominalRule r e d w).run w

def noun (r : Register) (e : Ending) (s : String) (d : Formation := .lexical) :
    List String :=
  (nominal r e d (revWord s)).map spell

-- coverage: 6.4.3 | namFinals | Final short a, i and u before genitive plural with nut, contrasting bare am.
theorem namFinals (r : Register) (d : Formation) (xs : RWord) :
    nominal r .nAm d ('a' :: xs) = ['A' :: xs] ∧
    nominal r .nAm d ('i' :: xs) = ['I' :: xs] ∧
    nominal r .nAm d ('u' :: xs) = ['U' :: xs] ∧
    nominal r .bareAm d ('i' :: xs) = ['i' :: xs] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

example : noun .ordinary .nAm "agni" = ["agnI"] ∧
    noun .ordinary .nAm "vAyu" = ["vAyU"] ∧
    noun .ordinary .nAm "kartf" = ["kartF"] := by decide

-- coverage: 6.4.4 | ordinaryThreeFour | Block length in the ordinary genitive plural of feminine three and four.
theorem ordinaryThreeFour :
    noun .ordinary .nAm "tisf" = ["tisf"] ∧
    noun .ordinary .nAm "catasf" = ["catasf"] ∧
    noun .ordinary .nAm "svasf" = ["svasF"] := by decide

-- coverage: 6.4.5 | vedicThreeFour | Both vowel quantities for the two feminine numeral stems in Vedic genitive plural.
theorem vedicThreeFour :
    noun .vedic .nAm "tisf" = ["tisf", "tisF"] ∧
    noun .vedic .nAm "catasf" = ["catasf", "catasF"] ∧
    noun .vedic .nAm "agni" = ["agnI"] := by decide

/-- Follows the reading of 6.4.6 which does not continue chandasi.
Both quantities are available in ordinary usage as well. -/
-- coverage: 6.4.6 | nrBoth | Short and long vocalic r for nr before nam in both registers on the Kaumudi reading.
theorem nrBoth (r : Register) :
    noun r .nAm "nf" = ["nf", "nF"] ∧ noun r .bareAm "nf" = ["nf"] := by
  cases r <;> decide

-- coverage: 6.4.7 | namNStem | The penult of an n-stem is targeted before nam while the final n is preserved at this stage.
theorem namNStem (r : Register) (v : Char) (xs : RWord) :
    nominal r .nAm .lexical ('n' :: v :: xs) = ['n' :: lengthen v :: xs] ∧
    nominal r .bareAm .lexical ('n' :: v :: xs) = ['n' :: v :: xs] := by
  exact ⟨rfl, rfl⟩

example : noun .ordinary .nAm "paYcan" = ["paYcAn"] ∧
    noun .ordinary .bareAm "carman" = ["carman"] := by decide

theorem vocativeExclusion (r : Register) (d : Formation) (w : RWord) :
    nominal r .sambuddhi d w = [w] := by rfl

-- coverage: 6.4.8 | rajanStrong | All modeled strong endings of rajan contrasted with singular vocative and locative.
theorem rajanStrong (e : Ending) (r : Register) (hne : e ≠ .nAm) :
    noun r e "rAjan" = [if strong e then "rAjAn" else "rAjan"] := by
  cases e <;> cases r <;> first | decide | contradiction

-- coverage: 6.4.9 | taksanVedic | Optional length after s-retroflex for Vedic taksan with accusative singular, opposed to ordinary usage.
theorem taksanVedic :
    noun .vedic .am "takzan" = ["takzan", "takzAn"] ∧
    noun .ordinary .am "takzan" = ["takzAn"] ∧
    noun .vedic .am "rAjan" = ["rAjAn"] ∧
    noun .vedic .sambuddhi "takzan" = ["takzan"] := by decide

-- coverage: 6.4.10 | nsOrMahant | Vowel before ns and before nt in mahant after nasal insertion, contrasting another nt stem.
theorem nsOrMahant (xs : RWord) (r : Register) :
    nominal r .shi .lexical ('s' :: 'n' :: 'a' :: xs) = ['s' :: 'n' :: 'A' :: xs] ∧
    noun r .au "mahant" = ["mahAnt"] ∧
    noun r .au "Bavant" = ["Bavant"] ∧
    noun r .sambuddhi "mahant" = ["mahant"] := by
  refine ⟨rfl, ?_⟩
  cases r <;> decide

example : noun .ordinary .shi "payans" = ["payAns"] ∧
    noun .ordinary .au "Sreyans" = ["SreyAns"] := by decide

-- coverage: 6.4.11 | apAndAgents | Lengthen ap and post-guna ar of listed or agent stems, contrasting ordinary kinship nouns.
theorem apAndAgents :
    noun .ordinary .jas "ap" = ["Ap"] ∧
    noun .ordinary .au "kartar" .trn = ["kartAr"] ∧
    noun .ordinary .au "hartar" .trc = ["hartAr"] ∧
    noun .ordinary .au "svasar" = ["svasAr"] ∧
    noun .ordinary .au "naptar" = ["naptAr"] ∧
    noun .ordinary .au "pitar" = ["pitar"] ∧
    noun .ordinary .au "mAtar" = ["mAtar"] ∧
    noun .ordinary .sambuddhi "svasar" = ["svasar"] := by decide

-- coverage: 6.4.12 | inStemRestriction | Final in lengthens before neuter shi but resists the general n-stem change in the strong dual.
theorem inStemRestriction (r : Register) (xs : RWord) :
    nominal r .shi .lexical ('n' :: 'i' :: xs) = ['n' :: 'I' :: xs] ∧
    nominal r .au .lexical ('n' :: 'i' :: xs) = ['n' :: 'i' :: xs] := by
  exact ⟨rfl, rfl⟩

example : noun .ordinary .shi "bahuvftrahan" = ["bahuvftrahAn"] ∧
    noun .ordinary .shi "bahupUzan" = ["bahupUzAn"] ∧
    noun .ordinary .shi "bahvaryaman" = ["bahvaryamAn"] ∧
    noun .ordinary .au "vftrahan" = ["vftrahan"] ∧
    noun .ordinary .au "pUzan" = ["pUzan"] ∧
    noun .ordinary .au "aryaman" = ["aryaman"] := by decide

-- coverage: 6.4.13 | suRestores | Non-vocative su restores length for all four restricted n classes, before final n deletion.
theorem suRestores :
    noun .ordinary .su "daRqin" = ["daRqIn"] ∧
    noun .ordinary .su "vftrahan" = ["vftrahAn"] ∧
    noun .ordinary .su "pUzan" = ["pUzAn"] ∧
    noun .ordinary .su "aryaman" = ["aryamAn"] ∧
    noun .ordinary .sambuddhi "daRqin" = ["daRqin"] := by decide

-- coverage: 6.4.14 | atuAndAs | Pre-num atu derivatives and non-root as with non-vocative su, contrasted with root-final as and other at.
theorem atuAndAs :
    noun .ordinary .su "gomat" .atu = ["gomAt"] ∧
    noun .ordinary .su "kftavat" .atu = ["kftavAt"] ∧
    noun .ordinary .su "Bavat" .atu = ["BavAt"] ∧
    noun .ordinary .su "Bavat" = ["Bavat"] ∧
    noun .ordinary .su "supayas" = ["supayAs"] ∧
    noun .ordinary .su "piRqagras" .root = ["piRqagras"] ∧
    noun .ordinary .au "gomat" .atu = ["gomat"] ∧
    noun .ordinary .sambuddhi "supayas" = ["supayas"] := by decide

/-! ## Affix-conditioned changes

For 6.4.15–19 we distinguish kvi(p), san, ktvā, the substitute lyap,
and other affixes classified by actual onset and effective it status.
The two dedicated Boolean arguments record the presence of augment iṭ.
The san fragment is confined to the vowel-final roots, han, the two
origins of gam and simple tan. No claims about other roots before san,
the choice of iṭ, a conflicting nasal deletion, or the following 6.4.20.
-/

inductive Mark where
  | kit | ngit | unmarked
  deriving DecidableEq, Repr

inductive Affix where
  | kvi
  | san (withIt : Bool)
  | ktva (withIt : Bool)
  | lyap
  | other (initial : Char) (mark : Mark)
  deriving DecidableEq, Repr

inductive RootSource where
  | original | replacesIN
  deriving DecidableEq, Repr

def nasal (c : Char) : Bool := "NYRnm".toList.contains c

def jhal (c : Char) : Bool := "JBGQDjbgqdKPCWTcwtkpSzsh".toList.contains c

/-- The overt phoneme after any iṭ augmentation. Kvi is handled independently. -/
def onset : Affix → Option Char
  | .kvi => none
  | .san true | .ktva true => some 'i'
  | .san false => some 's'
  | .ktva false => some 't'
  | .lyap => some 'y'
  | .other c _ => some c

def jhalInitial (a : Affix) : Bool := (onset a).any jhal

def kviOrMarked (a : Affix) : Bool :=
  match a with
  | .kvi => true
  | .ktva _ => jhalInitial a
  | .other _ m => jhalInitial a && m != .unmarked
  | _ => false

/-- Shared 6.4.15 environment and the added nasal onset of 6.4.19.
The latter concerns the onset of the affix, as distinct from the former
rule's nasal at the end of the stem. The cluster cC includes tuk. -/
def ordinaryChange (a : Affix) (w : RWord) : Change :=
  let marked := kviOrMarked a
  let substitution := marked || (onset a).any nasal
  match w with
  | 'C' :: 'c' :: _ => if substitution then .replace 2 'S' else .keep
  | 'v' :: _ => if substitution then .replace 1 'U' else .keep
  | c :: _ => if marked && nasal c then .must 1 else .keep
  | [] => .keep

def sanChange (src : RootSource) (w : RWord) : Change :=
  match w with
  | 'a' :: _ | 'i' :: _ | 'u' :: _ | 'f' :: _ => .must 0
  | _ =>
      if w == revWord "han" || (w == revWord "gam" && src == .replacesIN) then
        .must 1
      else if w == revWord "tan" then .may 1 else .keep

/-- For kram + ktvā the optional change overrides the otherwise
obligatory change before a jhal-initial kit affix. -/
def rootRule (a : Affix) (src : RootSource) (w : RWord) : Change :=
  match a with
  | .san _ => if jhalInitial a then sanChange src w else .keep
  | .ktva _ =>
      if jhalInitial a && w == revWord "kram" then .may 1 else ordinaryChange a w
  | _ => ordinaryChange a w

def rootAlternatives (a : Affix) (w : RWord) (src : RootSource := .original) :
    List RWord :=
  (rootRule a src w).run w

def verb (a : Affix) (s : String) (src : RootSource := .original) : List String :=
  (rootAlternatives a (revWord s) src).map spell

-- coverage: 6.4.15 | nasalPenult | Lengthen a penult before final m in kvi and jhal-initial kit or ngit environments, with unmarked contrast.
theorem nasalPenult (xs : RWord) (v c : Char) (hc : jhal c = true) :
    rootAlternatives .kvi ('m' :: v :: xs) = ['m' :: lengthen v :: xs] ∧
    rootAlternatives (.other c .kit) ('m' :: v :: xs) = ['m' :: lengthen v :: xs] ∧
    rootAlternatives (.other c .ngit) ('m' :: v :: xs) = ['m' :: lengthen v :: xs] ∧
    rootAlternatives (.other c .unmarked) ('m' :: v :: xs) = ['m' :: v :: xs] := by
  have hm : nasal 'm' = true := by decide
  simp [rootAlternatives, rootRule, ordinaryChange, kviOrMarked, jhalInitial,
    onset, hc, hm, Change.run, longAt]

example :
    verb (.other 't' .kit) "Sam" = ["SAm"] ∧
    verb (.other 't' .ngit) "SaMSam" = ["SaMSAm"] ∧
    verb (.other 't' .kit) "pac" = ["pac"] ∧
    verb (.other 'y' .kit) "gam" = ["gam"] ∧
    verb (.other 't' .unmarked) "gam" = ["gam"] := by decide

-- coverage: 6.4.16 | sanTargets | Jhal-initial san lengthens vowel-final bases, han and gam replacing iN, with original gam excluded.
theorem sanTargets (xs : RWord) :
    rootAlternatives (.san false) ('i' :: xs) = ['I' :: xs] ∧
    rootAlternatives (.san false) ('u' :: xs) = ['U' :: xs] ∧
    verb (.san false) "han" = ["hAn"] ∧
    verb (.san false) "gam" .replacesIN = ["gAm"] ∧
    verb (.san false) "gam" .original = ["gam"] := by
  refine ⟨rfl, rfl, ?_⟩
  decide

theorem sanWithIt (w : RWord) (src : RootSource) :
    rootAlternatives (.san true) w src = [w] := by
  rfl

-- coverage: 6.4.17 | tanAlternatives | Exactly short and long variants of simple tan with s-initial san but only short with it augmentation.
theorem tanAlternatives :
    verb (.san false) "tan" = ["tan", "tAn"] ∧
    verb (.san true) "tan" = ["tan"] ∧
    verb (.san false) "han" = ["hAn"] := by decide

-- coverage: 6.4.18 | kramAlternatives | Kram with unaugmented ktva overrides mandatory length, unlike augmented ktva and lyap.
theorem kramAlternatives :
    ordinaryChange (.ktva false) (revWord "kram") = .must 1 ∧
    verb (.ktva false) "kram" = ["kram", "krAm"] ∧
    verb (.ktva true) "kram" = ["kram"] ∧
    verb .lyap "kram" = ["kram"] ∧
    verb (.ktva false) "Sam" = ["SAm"] := by decide

-- coverage: 6.4.19 | pairedSubstitution | Replace cch including tuk by sh and v by long u before nasal onset, with kvi and marked jhal examples.
theorem pairedSubstitution (xs : RWord) (c : Char) (hc : nasal c = true) :
    rootAlternatives (.other c .unmarked) ('C' :: 'c' :: xs) = ['S' :: xs] ∧
    rootAlternatives (.other c .unmarked) ('v' :: xs) = ['U' :: xs] ∧
    rootAlternatives .kvi ('C' :: 'c' :: xs) = ['S' :: xs] ∧
    rootAlternatives (.other 't' .kit) ('v' :: xs) = ['U' :: xs] := by
  refine ⟨?_, ?_, rfl, rfl⟩ <;>
    simp [rootAlternatives, rootRule, ordinaryChange, onset, hc, Change.run]

/-- Before the subsequent vowel sandhi div + tvā reaches diū, whereas
iṭ blocks the replacement. An unmarked non-nasal onset also fails. -/
example :
    verb (.other 'n' .unmarked) "pracC" = ["praS"] ∧
    verb (.other 'n' .unmarked) "siv" = ["siU"] ∧
    verb (.other 't' .kit) "pfcC" = ["pfS"] ∧
    verb (.ktva false) "div" = ["diU"] ∧
    verb (.ktva true) "div" = ["div"] ∧
    verb (.other 'B' .unmarked) "div" = ["div"] ∧
    verb (.other 'n' .unmarked) "tan" = ["tan"] := by decide

end Panini.Batch.B151
