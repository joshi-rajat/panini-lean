import Std

/-!
# Aṣṭādhyāyī 8.2.30–48 at a single junction

The model uses the readings, contrasts, and examples of the Kāśikāvṛtti
on 8.2.30–48 and its discussion on 8.2.1 and 8.2.3 of exceptions and
niṣṭhā visibility.
https://sa.wikisource.org/wiki/काशिका/अष्टमोऽध्यायः/द्वितीयः_पादः

Additional references for the baś series, jyā under lvādi, and bhugna are
https://sanskritdictionary.com/panini/8-2-37
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.44.htm
https://ashtadhyayi.com/laghukaumudi/34

Unaccented SLP1 (https://sanskritlibrary.org/help-text.html) uses one
character per segment. In particular S, z, s stand for ś, ṣ, s, and
q, Q, D, G, T stand for ḍ, ḍh, dh, gh, th. Inputs are already segmented.
The current root portion excludes preverbs and may reflect earlier vowel
changes, loss of nasals, 8.2.29, etc. A lexical key preserves its identity.
The right side is the actual sequence after the junction, including any iṭ.

Outputs are local intermediate forms. No general derivation of the input,
subsequent retroflexion, devoicing, cluster reduction, or later exceptions
such as 8.2.57 are attempted. The pipeline is for the specified examples
and ordinary contacts without other competing rules.
-/

namespace Panini.Batch.B187

abbrev Sounds := List Char

structure Joint where
  lead : Sounds
  last : Char
  right : Sounds
  deriving DecidableEq, Repr

def Joint.sounds (x : Joint) : Sounds := x.lead ++ x.last :: x.right

inductive Ending where
  | kta | ktavatu | other
  deriving DecidableEq, BEq, Repr

/-- The root key is a normalized verbal form stripped of markers.
For the āh substitute of brū use the key Ah. For a nonverbal base use none.
The two semantic features refer to a tactile quality and an apādāna
argument in the construction, respectively. -/
structure Reading where
  root : Option String := none
  markers : Sounds := []
  ending : Ending := .other
  tactile : Bool := false
  hasSource : Bool := false
  padaEnd : Bool := false
  deriving DecidableEq, Repr

def verb (r : String) : Reading := { root := some r }

def participle (r : String) (e : Ending := .kta) : Reading :=
  { root := some r, ending := e }

def vowel (c : Char) : Bool := "aAiIuUfFxXeEoO".toList.contains c

def jhal (c : Char) : Bool := "kKgGcCjJwWqQtTdDpPbBSzsh".toList.contains c

def jhas (c : Char) : Bool := "JBGQD".toList.contains c

def yan (c : Char) : Bool := "yrlv".toList.contains c

def consonant (c : Char) : Bool := yan c || "NYRnm".toList.contains c || jhal c

def nextJhal (r : Sounds) : Bool :=
  match r with
  | c :: _ => jhal c
  | [] => false

def dental (r : Sounds) : Bool :=
  r.head? == some 't' || r.head? == some 'T'

/-! ## Deciding on niṣṭhā n, 8.2.42–48

The shared test is defined first because 8.2.36 can see a niṣṭhā
substitution which 8.2.30 cannot see (Kāśikā on 8.2.3, vṛkṇa).
Lexical distinctions and semantic roles come from the analysis.
The lvādi sample is restricted to lū, dhū and jyā in their relevant senses.
The o marker may be supplied by gaṇa analysis. Long ī in kṣi and the
śī allomorph of śyai are supplied after the earlier operations.
-/

def clusteredGlide (root : String) : Bool :=
  let onset := root.toList.takeWhile consonant
  decide (2 ≤ onset.length) && onset.any yan

def takesN (a : Reading) (x : Joint) : Bool :=
  match a.root with
  | none => false
  | some r =>
    !a.padaEnd && a.ending != .other && x.right.head? == some 't' &&
    (x.last == 'r' || x.last == 'd' ||
     a.markers.contains 'o' ||
     (x.last == 'A' && clusteredGlide r) ||
     ["lU", "DU", "jyA"].contains r ||
     (r == "kzi" && x.last == 'I') ||
     (r == "SyE" && !a.tactile) ||
     (r == "aYc" && !a.hasSource))

def nasalize (a : Reading) (x : Joint) : Joint :=
  if takesN a x then
    { x with last := if x.last == 'd' then 'n' else x.last,
             right := 'n' :: x.right.tail }
  else x

/-! ## Final consonant candidates, 8.2.30–36

The inherited context is a following jhal or the end of a pada.
Within this context the four optional roots precede the d-initial test.
The special āh substitution requires an actual following jhal.
For 8.2.30 we use oral palatals only, leaving the disputed nasal
environments (e.g. kruñc in the Kāśikā) outside the model.
-/

def velar : Char → Char
  | 'c' => 'k'
  | 'C' => 'K'
  | 'j' => 'g'
  | 'J' => 'G'
  | other => other

def optionalH (r : String) : Bool := ["druh", "muh", "snuh", "snih"].contains r

def hFinal (a : Reading) (right : Sounds) : Sounds :=
  match a.root with
  | none => ['Q']
  | some r =>
    if optionalH r then ['G', 'Q']
    else if r == "nah" then ['D']
    else if r == "Ah" && nextJhal right then ['T']
    else if r.toList.head? == some 'd' then ['G']
    else ['Q']

def wantsSha (a : Reading) (x : Joint) : Bool :=
  x.last == 'C' || x.last == 'S' ||
  ((x.last == 'c' || x.last == 'j') &&
    match a.root with
    | none => false
    | some r => ["vraSc", "Brasj", "sfj", "mfj", "yaj", "rAj", "BrAj"].contains r)

/-- Each character in this list is a separate alternative for the last
segment. The niṣṭhā test blocks ṣ, leaving velarization available. -/
def finals (a : Reading) (x : Joint) : Sounds :=
  if a.padaEnd || nextJhal x.right then
    if x.last == 'h' then hFinal a x.right
    else if wantsSha a x && !takesN a x then ['z']
    else [velar x.last]
  else [x.last]

/-! ## Aspiration, final voicing, and contact with a suffix, 8.2.37–41

The caller isolates a verbal portion. We count its vowels and map baś
in the portion before the last stop, restricting examples to a single
candidate. The dhv sequence is read at the onset of the supplied ending.
The extra t/th context of 8.2.38 is for reduplicated dadh from dhā.
Voicing covers oral stops and ṣ after the preceding stages. Final s
(8.2.66), visarga and nasal rules are outside this fragment.
-/

def aspirate : Char → Char
  | 'b' => 'B'
  | 'g' => 'G'
  | 'q' => 'Q'
  | 'd' => 'D'
  | c => c

def startsDhv : Sounds → Bool
  | 'D' :: 'v' :: _ => true
  | _ => false

def shift (a : Reading) (x : Joint) : Joint :=
  let dadh := a.root == some "DA" && x.lead == ['d', 'a'] && x.last == 'D'
  if a.root.isSome && jhas x.last && (x.lead.filter vowel).length == 1 &&
      (a.padaEnd || x.right.head? == some 's' || startsDhv x.right ||
       (dadh && dental x.right)) then
    { x with lead := x.lead.map aspirate }
  else x

def voiced (c : Char) : Char :=
  if "kKgG".toList.contains c then 'g'
  else if "cCjJ".toList.contains c then 'j'
  else if "wWqQz".toList.contains c then 'q'
  else if "tTdD".toList.contains c then 'd'
  else if "pPbB".toList.contains c then 'b'
  else c

def wordVoice (a : Reading) (x : Joint) : Joint :=
  if a.padaEnd then { x with last := voiced x.last } else x

def dentalDh (a : Reading) (x : Joint) : Joint :=
  if jhas x.last && dental x.right && a.root != some "DA" then
    { x with right := 'D' :: x.right.tail }
  else x

def beforeS (x : Joint) : Joint :=
  if (x.last == 'z' || x.last == 'Q') && x.right.head? == some 's' then
    { x with last := 'k' }
  else x

/-- Preserve the junction through the pipeline, then concatenate once. -/
def forms (a : Reading) (x : Joint) : List Sounds :=
  (finals a x).map fun c =>
    let y := shift a { x with last := c }
    let z := dentalDh a (wordVoice a y)
    (nasalize a (beforeS z)).sounds

/-! ## Verification

In the following tests an arbitrary list after a fixed onset checks that
the operation leaves the rest of the ending intact. The tests using
`finals` inspect the candidate stage before final voicing.
-/

theorem noContact (a : Reading) (x : Joint) (hin : a.padaEnd = false)
    (hnext : nextJhal x.right = false) : finals a x = [x.last] := by
  simp [finals, hin, hnext]

-- coverage: 8.2.30 | palatalToVelar | Ordinary c before t or at a pada end, j before t, and blocking by a vowel.
theorem palatalToVelar (p r : Sounds) :
    forms (verb "pac") ⟨p, 'c', 't' :: r⟩ = [p ++ 'k' :: 't' :: r] ∧
    finals { padaEnd := true } ⟨p, 'c', r⟩ = ['k'] ∧
    finals (verb "Buj") ⟨p, 'j', 't' :: r⟩ = ['g'] ∧
    forms (verb "pac") ⟨p, 'c', 'a' :: r⟩ = [p ++ 'c' :: 'a' :: r] :=
  ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 8.2.31 | ordinaryH | The h of lih yields ḍh before t or at a pada end, with no change before a vowel.
theorem ordinaryH (p r : Sounds) :
    finals (verb "lih") ⟨p, 'h', 't' :: r⟩ = ['Q'] ∧
    finals { verb "lih" with padaEnd := true } ⟨p, 'h', r⟩ = ['Q'] ∧
    finals (verb "lih") ⟨p, 'h', 'a' :: r⟩ = ['h'] ∧
    forms (verb "lih") ⟨['l','e'], 'h', 't' :: r⟩ = [['l','e','Q','D'] ++ r] :=
  ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 8.2.32 | dInitialH | For duh and dah select gh from the lexical initial, excluding a d merely in the preceding material.
theorem dInitialH (r : Sounds) :
    forms (verb "duh") ⟨['d','o'], 'h', 't' :: r⟩ = [['d','o','G','D'] ++ r] ∧
    finals (verb "dah") ⟨['d','a'], 'h', 't' :: r⟩ = ['G'] ∧
    finals { padaEnd := true } ⟨"dAmali".toList, 'h', r⟩ = ['Q'] :=
  ⟨rfl, rfl, rfl⟩

/-- All four optional roots, including d-initial druh, give two candidate
derivations. For an arbitrary root the test below also excludes any
additional branching before t. -/
theorem branchCount (r : String) (p rest : Sounds) :
    (forms (verb r) ⟨p, 'h', 't' :: rest⟩).length =
      if optionalH r then 2 else 1 := by
  rw [forms, List.length_map]
  change (hFinal (verb r) ('t' :: rest)).length = _
  simp only [verb, hFinal]
  repeat' first | rfl | split

-- coverage: 8.2.33 | optionalRoots | Four h-final roots before t, including precedence over the d-initial rule and two voiced pada outputs of druh.
theorem optionalRoots (p r : Sounds) :
    ["druh", "muh", "snuh", "snih"].map
      (fun k => finals (verb k) ⟨p, 'h', 't' :: r⟩) = List.replicate 4 ['G','Q'] ∧
    forms { verb "druh" with padaEnd := true } ⟨['d','r','u'], 'h', []⟩ =
      ["Drug".toList, "Druq".toList] ∧
    finals (verb "druh") ⟨p, 'h', 'i' :: r⟩ = ['h'] :=
  ⟨rfl, rfl, rfl⟩

-- coverage: 8.2.34 | nahDental | Dental dh for nah, feeding following t to dh or final voicing, and a vowel control.
theorem nahDental (r : Sounds) :
    forms (verb "nah") ⟨['n','a'], 'h', 't' :: r⟩ = [['n','a','D','D'] ++ r] ∧
    forms { verb "nah" with padaEnd := true } ⟨['n','a'], 'h', []⟩ = ["nad".toList] ∧
    finals (verb "nah") ⟨['n','a'], 'h', 'a' :: r⟩ = ['h'] :=
  ⟨rfl, rfl, rfl⟩

-- coverage: 8.2.35 | ahBeforeTha | In āh plus tha the first th avoids 8.2.40, while h remains before a.
theorem ahBeforeTha (r : Sounds) :
    forms (verb "Ah") ⟨['A'], 'h', 'T' :: r⟩ = [['A','T','T'] ++ r] ∧
    forms (verb "Ah") ⟨['A'], 'h', 'a' :: r⟩ = [['A','h','a'] ++ r] :=
  ⟨rfl, rfl⟩

-- coverage: 8.2.36 | retroflexCandidates | Seven named roots at a pada end and the ch and ś classes before t, with regular j and vowel controls.
theorem retroflexCandidates (p r : Sounds) :
    [("vraSc",'c'), ("Brasj",'j'), ("sfj",'j'), ("mfj",'j'),
     ("yaj",'j'), ("rAj",'j'), ("BrAj",'j')].map
      (fun k => finals { verb k.1 with padaEnd := true } ⟨p, k.2, []⟩) =
        List.replicate 7 ['z'] ∧
    finals (verb "praC") ⟨p, 'C', 't' :: r⟩ = ['z'] ∧
    finals (verb "viS") ⟨p, 'S', 't' :: r⟩ = ['z'] ∧
    finals (verb "yuj") ⟨p, 'j', 't' :: r⟩ = ['g'] ∧
    finals (verb "rAj") ⟨p, 'j', 'i' :: r⟩ = ['j'] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 8.2.37 | aspirationContexts | In single-vowel portions test s, dhv and pada end against bare dh, a second vowel, and a non-jhaṣ final.
theorem aspirationContexts (r : Sounds) :
    forms (verb "buD") ⟨['b','o'], 'D', 's' :: r⟩ = [['B','o','D','s'] ++ r] ∧
    forms (verb "duh") ⟨['d','u'], 'h', 'D' :: 'v' :: r⟩ =
      [['D','u','G','D','v'] ++ r] ∧
    forms { verb "duh" with padaEnd := true } ⟨['d','u'], 'h', []⟩ = ["Dug".toList] ∧
    (shift (verb "daD") ⟨['d','a'], 'D', 'D' :: 'i' :: r⟩).lead = ['d','a'] ∧
    (shift (verb "dAmalih") ⟨"dAmali".toList, 'Q', 's' :: r⟩).lead = "dAmali".toList ∧
    (shift (verb "dA") ⟨['d'], 'A', 's' :: r⟩).lead = ['d'] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 8.2.38 | dadhAspiration | Reduplicated dadh from dhā takes initial aspiration before t, th, s and dhv, unlike ordinary budh before t.
theorem dadhAspiration (r : Sounds) :
    forms (verb "DA") ⟨['d','a'], 'D', 't' :: r⟩ = [['D','a','D','t'] ++ r] ∧
    forms (verb "DA") ⟨['d','a'], 'D', 'T' :: r⟩ = [['D','a','D','T'] ++ r] ∧
    forms (verb "DA") ⟨['d','a'], 'D', 's' :: r⟩ = [['D','a','D','s'] ++ r] ∧
    forms (verb "DA") ⟨['d','a'], 'D', 'D' :: 'v' :: r⟩ =
      [['D','a','D','D','v'] ++ r] ∧
    forms (verb "buD") ⟨['b','o'], 'D', 't' :: r⟩ = [['b','o','D','D'] ++ r] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 8.2.39 | wordFinalVoice | Verify oral stop and ṣ voicing, vāc to vāg before a, and the absence of word-final voicing internally.
theorem wordFinalVoice (p r : Sounds) (c : Char) :
    "kKgGcCjJwWqQztTdDpPbB".toList.map voiced = "ggggjjjjqqqqqddddbbbb".toList ∧
    forms { padaEnd := true } ⟨['v','A'], 'c', 'a' :: r⟩ = [['v','A','g','a'] ++ r] ∧
    wordVoice {} ⟨p, c, 't' :: r⟩ = ⟨p, c, 't' :: r⟩ :=
  ⟨rfl, rfl, rfl⟩

-- coverage: 8.2.40 | dentalAfterAspirate | For every jhaṣ-final junction t and th yield dh except in the dhā reading.
theorem dentalAfterAspirate (p r : Sounds) (c : Char) (hc : jhas c = true)
    (a : Reading) (ha : a.root ≠ some "DA") :
    dentalDh a ⟨p, c, 't' :: r⟩ = ⟨p, c, 'D' :: r⟩ ∧
    dentalDh a ⟨p, c, 'T' :: r⟩ = ⟨p, c, 'D' :: r⟩ ∧
    dentalDh (verb "DA") ⟨p, c, 't' :: r⟩ = ⟨p, c, 't' :: r⟩ := by
  simp [dentalDh, dental, hc, ha, verb]

-- coverage: 8.2.41 | kBeforeS | Both ṣ and ḍh yield k before s, with a t control and the fed lih derivation.
theorem kBeforeS (p r : Sounds) :
    beforeS ⟨p, 'z', 's' :: r⟩ = ⟨p, 'k', 's' :: r⟩ ∧
    beforeS ⟨p, 'Q', 's' :: r⟩ = ⟨p, 'k', 's' :: r⟩ ∧
    beforeS ⟨p, 'z', 't' :: r⟩ = ⟨p, 'z', 't' :: r⟩ ∧
    forms (verb "lih") ⟨['l','e'], 'h', 's' :: r⟩ = [['l','e','k','s'] ++ r] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem nonParticipial (a : Reading) (x : Joint) (h : a.ending = .other) :
    nasalize a x = x := by
  have hne : (a.ending != .other) = false := by rw [h]; rfl
  unfold nasalize takesN
  cases a.root <;> simp [hne]

theorem interveningIt (a : Reading) (p r : Sounds) (c : Char) :
    nasalize a ⟨p, c, 'i' :: 't' :: r⟩ = ⟨p, c, 'i' :: 't' :: r⟩ := by
  unfold nasalize takesN
  cases a.root <;> simp

-- coverage: 8.2.42 | adjacentRD | Adjacent niṣṭhā dt becomes nn and rt becomes rn, preserving all later d and distinguishing vocalic ṛ.
theorem adjacentRD (root : String) (p r : Sounds) :
    nasalize (participle root) ⟨p, 'd', 't' :: r⟩ = ⟨p, 'n', 'n' :: r⟩ ∧
    nasalize (participle root .ktavatu) ⟨p, 'r', 't' :: r⟩ = ⟨p, 'r', 'n' :: r⟩ ∧
    forms (participle "Bid" .ktavatu) ⟨['B','i'], 'd', "tavadByAm".toList⟩ =
      ["BinnavadByAm".toList] ∧
    forms (participle "kf") ⟨['k'], 'f', 't' :: r⟩ = [['k','f','t'] ++ r] ∧
    forms (verb "kf") ⟨['k','a'], 'r', 't' :: r⟩ = [['k','a','r','t'] ++ r] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
-- coverage: 8.2.43 | clusterAndGlide | Niṣṭhā n for drā and mlā, controlling for single onset, missing glide, and missing final ā.
theorem clusterAndGlide (r : Sounds) :
    (nasalize (participle "drA") ⟨['d','r'], 'A', 't' :: r⟩).right = 'n' :: r ∧
    (nasalize (participle "mlA") ⟨['m','l'], 'A', 't' :: r⟩).right = 'n' :: r ∧
    (nasalize (participle "yA") ⟨['y'], 'A', 't' :: r⟩).right = 't' :: r ∧
    (nasalize (participle "snA") ⟨['s','n'], 'A', 't' :: r⟩).right = 't' :: r ∧
    (nasalize (participle "plu") ⟨['p','l'], 'u', 't' :: r⟩).right = 't' :: r :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 8.2.44 | lvadiSample | For lū, dhū and the jī allomorph of jyā, with pū in its purification sense as a control.
theorem lvadiSample (r : Sounds) :
    (nasalize (participle "lU") ⟨['l'], 'U', 't' :: r⟩).right = 'n' :: r ∧
    (nasalize (participle "DU" .ktavatu) ⟨['D'], 'U', 't' :: r⟩).right = 'n' :: r ∧
    (nasalize (participle "jyA") ⟨['j'], 'I', 't' :: r⟩).right = 'n' :: r ∧
    (nasalize (participle "pU") ⟨['p'], 'U', 't' :: r⟩).right = 't' :: r :=
  ⟨rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 600000 in
/-- bhuj undergoes j → g before t, followed by t → n. In the prepared
vṛc of o-marked vraśc, the prospective n blocks ṣ, while velarization
still sees t. The output vṛkna precedes the later change n → ṇ. -/
-- coverage: 8.2.45 | oMarkerInteraction | An o marker in bhuj and vraśc licenses n while preserving the original environment of 8.2.30.
theorem oMarkerInteraction (r : Sounds) :
    forms { participle "Buj" with markers := ['o'] } ⟨['B','u'], 'j', 't' :: r⟩ =
      [['B','u','g','n'] ++ r] ∧
    forms (participle "Buj") ⟨['B','u'], 'j', 't' :: r⟩ =
      [['B','u','g','t'] ++ r] ∧
    forms { participle "vraSc" with markers := ['o'] } ⟨['v','f'], 'c', 't' :: r⟩ =
      [['v','f','k','n'] ++ r] ∧
    forms { verb "vraSc" with markers := ['o'] } ⟨['v','r','a'], 'c', 't' :: r⟩ =
      [['v','r','a','z','t'] ++ r] :=
  ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 8.2.46 | lengthInKsi | Given the earlier length choice for kṣi, only the long variant yields niṣṭhā n.
theorem lengthInKsi (r : Sounds) :
    forms (participle "kzi") ⟨['k','z'], 'I', 't' :: r⟩ = [['k','z','I','n'] ++ r] ∧
    forms (participle "kzi") ⟨['k','z'], 'i', 't' :: r⟩ = [['k','z','i','t'] ++ r] :=
  ⟨rfl, rfl⟩

-- coverage: 8.2.47 | touchReading | For prepared śī from śyai the tactile-quality reading retains t while the solidification reading takes n.
theorem touchReading (cold : Bool) (r : Sounds) :
    forms { participle "SyE" with tactile := cold } ⟨['S'], 'I', 't' :: r⟩ =
      [['S','I', if cold then 't' else 'n'] ++ r] := by
  cases cold <;> rfl

/-- The input ac is supplied after loss of the nasal of añc. Its c
becomes k before the original t in either reading. -/
-- coverage: 8.2.48 | sourceReading | For prepared ac from añc the presence of an apādāna argument blocks n, without blocking c to k.
theorem sourceReading (sourceArg : Bool) (r : Sounds) :
    forms { participle "aYc" with hasSource := sourceArg } ⟨['a'], 'c', 't' :: r⟩ =
      [['a','k', if sourceArg then 't' else 'n'] ++ r] := by
  cases sourceArg <;> rfl

end Panini.Batch.B187
