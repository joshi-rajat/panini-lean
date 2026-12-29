import Std

/-!
# Changes at a compound boundary, Aṣṭādhyāyī 6.3.59–78

The inputs are parsed stems in SLP1 (A, I, U for ā, ī, ū, f for ṛ, S for ś,
z for ṣ, N for ṅ, R for ṇ, M for anusvāra). One character represents one
sound, including aspirates and diphthongs. Assume nonempty, correctly
segmented inputs. The semantic reading, affix class and register come from
the analysis. Functions return the possible first members or preserve both
sides as a pair when the second member itself can change. Results precede
general sandhi, accent, case inflection and the tripādī. These are local
operations, not a combined priority model for the whole chapter.

Readings, positive examples and contrasts follow the Kāśikāvṛtti on each
of these sūtras, particularly its separate tests of both guards in 59,
the order of 66–67, the exception to optionality in 72 and the position
of nuṭ in 74.

* https://sa.wikisource.org/wiki/काशिका/षष्ठोऽध्यायः/तृतीयः_पादः
* Nyāsa and Bālamanoramā on the accusative analogy and lexical exceptions
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.68.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.69.htm
* Nyāsa on the position and realization of the augment on eka
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.3.76.htm
-/

namespace Panini.Batch.B147

def vowel (c : Char) : Bool := "aAiIuUfFxXeEoO".toList.contains c

def isIk (c : Char) : Bool := "iIuUfFxX".toList.contains c

def isIc (c : Char) : Bool := isIk c || "eEoO".toList.contains c

def lastSound (x : String) : Char := x.toList.getLast?.getD ' '

def beforeLast (x : String) : String := String.mk x.toList.dropLast

def shortSound : Char → Char
  | 'A' => 'a'
  | 'I' | 'e' | 'E' => 'i'
  | 'U' | 'o' | 'O' => 'u'
  | 'F' => 'f'
  | c => c

def shorten (x : String) : String :=
  beforeLast x ++ String.singleton (shortSound (lastSound x))

theorem shorten_final (xs : List Char) (c : Char) :
    shorten (String.mk (xs ++ [c])) = String.mk (xs ++ [shortSound c]) := by
  change String.mk ((xs ++ [c]).dropLast ++ [shortSound ((xs ++ [c]).getLast?.getD ' ')]) = _
  rw [List.dropLast_concat, List.getLast?_concat]
  rfl

/-! ### Optional uda in the continuation of 6.3.57

Here udaka is fixed as first member. Exclude names and the contexts of
6.3.58. The consonant-onset test is on the unjoined second member.
-/

def singleOnset (y : String) : Bool :=
  match y.toList with
  | c :: v :: _ => "kKgGNcCjJYwWqQRtTdDnpPbBmyrlvSzsh".toList.contains c && vowel v
  | _ => false

def waterWords : List String :=
  ["manTa", "odana", "saktu", "bindu", "vajra", "BAra", "hAra", "vIvaDa", "gAha"]

def water (y : String) (toFill : Bool) : List String :=
  if y ∈ waterWords ∨ (singleOnset y = true ∧ toFill = true) then ["uda", "udaka"]
  else ["udaka"]

-- coverage: 6.3.59 | water_onset | For unlisted second members, both a single initial consonant and the sense of something to be filled are necessary and sufficient for optional uda.
theorem water_onset (y : String) (f : Bool) (h : y ∉ waterWords) :
    "udaka" ∈ water y f ∧
    ("uda" ∈ water y f ↔ singleOnset y = true ∧ f = true) := by
  unfold water
  split <;> simp_all

-- coverage: 6.3.60 | water_list | The nine listed second members permit both forms of udaka independently of the filling sense.
theorem water_list (y : String) (f : Bool) (h : y ∈ waterWords) :
    water y f = ["uda", "udaka"] := by simp [water, h]

example : water "kumBa" true = ["uda", "udaka"] ∧
    water "pAtra" true = ["uda", "udaka"] ∧ water "sTAla" true = ["udaka"] ∧
    water "parvata" false = ["udaka"] ∧ water "odana" false = ["uda", "udaka"] := by
  decide

/-! ### Final-vowel shortening

Gālava's optional rule is restricted to ordinary stems without the special
bhrū formations. The origin of an ī and the iyaṅ/uvaṅ class are independent
of the sound test. The Kāśikā's kārīṣagandhī exclusion is represented
explicitly. A following compound member is assumed in this function.
-/

inductive Origin where
  | plain | ngi | glideClass | indeclinable
  deriving DecidableEq, Repr

def galava (x : String) (o : Origin) : List String :=
  if o = .plain ∧ isIk (lastSound x) = true ∧ x ≠ "kArIzaganDI" ∧ shorten x ≠ x
  then [shorten x, x] else [x]

-- coverage: 6.3.61 | galava_choice | Productive optional shortening of a changing ik ending in ordinary compounds with the stated lexical and morphological exclusions.
theorem galava_choice (x : String) (o : Origin) :
    x ∈ galava x o ∧
    (∃ t ∈ galava x o, t ≠ x) ↔
    o = .plain ∧ isIk (lastSound x) = true ∧ x ≠ "kArIzaganDI" ∧ shorten x ≠ x := by
  unfold galava
  split <;> simp_all

example : galava "grAmaRI" .plain = ["grAmaRi", "grAmaRI"] ∧
    galava "brahmabanDU" .plain = ["brahmabanDu", "brahmabanDU"] ∧
    galava "gArgI" .ngi = ["gArgI"] ∧ galava "SrI" .glideClass = ["SrI"] ∧
    galava "mAlA" .plain = ["mAlA"] := by decide

inductive Following where
  | member | taddhita | other
  deriving DecidableEq, Repr

def eka (x : String) (following : Following) : String :=
  if x = "ekA" ∧ following ≠ .other then shorten x else x

-- coverage: 6.3.62 | eka_short | Feminine ekā shortens to eka before another member and before a taddhita suffix.
theorem eka_short (f : Following) :
    eka "ekA" f = "eka" ↔ f = .member ∨ f = .taddhita := by
  cases f <;> decide

/-! For bahulam we model a closed sample of usages. Absence from the sample
is not a prediction about unattested words. The stem is given without the
feminine ending so both shortened and unshortened forms are constructed.
The tva examples are the Vedic ones cited at 64.
-/

inductive FemEnding where
  | ngi | ap
  deriving DecidableEq, Repr

def feminine (stem : String) (e : FemEnding) : String :=
  stem ++ (match e with | .ngi => "I" | .ap => "A")

inductive Register where
  | ordinary | designation | vedic
  deriving DecidableEq, Repr

def observedShort : Register → List (String × String)
  | .designation => [("revatI", "putra"), ("rohiRI", "putra"), ("BaraRI", "putra"),
                      ("SilA", "vaha"), ("SilA", "prasTa")]
  | .vedic => [("kumArI", "dA"), ("ajA", "kzIra"), ("UrRA", "mfd")]
  | .ordinary => []

def bahula (stem : String) (e : FemEnding) (r : Register) (y : String) : List String :=
  let x := feminine stem e
  if y = "tva" ∧ r = .vedic ∧ x ∈ ["ajA", "rohiRI"] then [shorten x, x]
  else if (x, y) ∈ observedShort r then [shorten x]
  else [x]

-- coverage: 6.3.63 | bahula_contrasts | A closed sample of shortening and retention for both feminine endings in names and Vedic usage.
theorem bahula_contrasts :
    bahula "revat" .ngi .designation "putra" = ["revati"] ∧
    bahula "nAnd" .ngi .designation "kara" = ["nAndI"] ∧
    bahula "Sil" .ap .designation "prasTa" = ["Sila"] ∧
    bahula "lomak" .ap .designation "gfha" = ["lomakA"] ∧
    bahula "kumAr" .ngi .vedic "dA" = ["kumAri"] ∧
    bahula "jagat" .ngi .vedic "Candas" = ["jagatI"] ∧
    bahula "UrR" .ap .vedic "mfd" = ["UrRa"] ∧
    bahula "UrR" .ap .vedic "sUtra" = ["UrRA"] := by decide

-- coverage: 6.3.64 | tva_alternants | For ajā and rohiṇī before tva both lengths are attested in the modeled Vedic register.
theorem tva_alternants (r : Register) :
    (bahula "aj" .ap r "tva" = ["aja", "ajA"] ∧
     bahula "rohiR" .ngi r "tva" = ["rohiRi", "rohiRI"]) ↔ r = .vedic := by
  cases r <;> decide

/-- An extra left component can precede the paired stem. Keep its
pre-sandhi spelling, including before iṣṭakā and iṣīkā. -/
def paired (pre x y : String) : String :=
  if (x, y) ∈ [("izwakA", "cita"), ("izIkA", "tUla"), ("mAlA", "BArin")]
  then pre ++ shorten x else pre ++ x

-- coverage: 6.3.65 | ordered_pairs | Each of the three matched lexeme pairs shortens the first stem even with an earlier component, while a crossed pair does not.
theorem ordered_pairs (pre : String) :
    paired pre "izwakA" "cita" = pre ++ "izwaka" ∧
    paired pre "izIkA" "tUla" = pre ++ "izIka" ∧
    paired pre "mAlA" "BArin" = pre ++ "mAla" ∧
    paired pre "mAlA" "cita" = pre ++ "mAlA" := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### Augments before khit and in specified compounds

The arguments are after ordinary sup deletion. A non-neuter single-vowel
ic stem receives the analogue of accusative singular am (68) in place of
the regular chain. That branch handles the five paradigms exemplified in
the Kāśikā. An empty list there signals a paradigm outside this fragment.
We supply yama and dara already in their short forms. Before a final s
or t, mum is placed immediately after the last vowel (1.1.47). The later
loss of s or t and nasal assimilation are outside the returned forms.
-/

def vowelCount (x : String) : Nat := (x.toList.filter vowel).length

def amForms (x : String) : List String :=
  let base := beforeLast x
  if x = "go" then [base ++ "Am"]
  else if x = "strI" then [x ++ "m", base ++ "iyam"]
  else if x = "nf" then [base ++ "aram"]
  else if x = "SrI" then [base ++ "iyam"]
  else if x = "BrU" then [base ++ "uvam"]
  else []

def khit (x y : String) (avyaya : Bool) : List String :=
  if avyaya then [x]
  else if vowel (lastSound x) then
    if vowelCount x = 1 ∧ isIc (lastSound x) = true then amForms x
    else [shorten x ++ "m"]
  else if x ∈ ["arus", "dvizat"] then [beforeLast x ++ "m" ++ String.singleton (lastSound x)]
  else if (x, y) ∈ [("vAc", "yama"), ("pur", "dara")] then [x ++ "am"]
  else [x]

-- coverage: 6.3.66 | khit_order | Non-indeclinable vowel-final stems with several vowels undergo shortening before mum in the regular khit branch.
theorem khit_order (x y : String) (hv : vowel (lastSound x) = true)
    (hm : 1 < vowelCount x) :
    khit x y false = [shorten x ++ "m"] ∧ khit x y true = [x] := by
  have hn : vowelCount x ≠ 1 := Nat.ne_of_gt hm
  simp [khit, hv, hn]

example : khit "kAlI" "manya" false = ["kAlim"] ∧
    shorten ("kAlI" ++ "m") ≠ "kAlim" ∧
    khit "divA" "manya" true = ["divA"] := by decide

-- coverage: 6.3.67 | mum_placement | Mum follows the last vowel of arus and dviṣat, follows a shortened vowel, and is absent on an unlisted consonant stem.
theorem mum_placement :
    khit "arus" "tuda" false = ["arums"] ∧ khit "dvizat" "tapa" false = ["dvizamt"] ∧
    khit "hariRI" "manya" false = ["hariRim"] ∧
    khit "vidvas" "manya" false = ["vidvas"] := by decide

-- coverage: 6.3.68 | am_over_mum | Monosyllabic ic selects accusative-like am in five non-neuter paradigms, in contrast with polysyllabic lekhābhrū.
theorem am_over_mum :
    khit "go" "manya" false = ["gAm"] ∧
    khit "strI" "manya" false = ["strIm", "striyam"] ∧
    khit "nf" "manya" false = ["naram"] ∧
    khit "SrI" "manya" false = ["Sriyam"] ∧
    khit "BrU" "manya" false = ["Bruvam"] ∧
    khit "leKABrU" "manya" false = ["leKABrum"] ∧
    khit "tvac" "manya" false = ["tvac"] := by decide

-- coverage: 6.3.69 | lexical_am | Special am on vāc before yama and pur before dara, excluded for the two crossed pairs.
theorem lexical_am :
    khit "vAc" "yama" false = ["vAcam"] ∧ khit "pur" "dara" false = ["puram"] ∧
    khit "vAc" "dara" false = ["vAc"] ∧ khit "pur" "yama" false = ["pur"] := by
  decide

/-- The kṛt cases here are split into khit and other kṛt. The ña
condition of 71 concerns the affix on the entire compound. We return
only the change to the first member before derivatives undergo vṛddhi. -/
inductive RightClass where
  | khit | otherKrt | other
  deriving DecidableEq, Repr

def nasalForms (x y : String) (k : RightClass) (nya : Bool := false)
    (avyaya : Bool := false) : List String :=
  if k = .khit then khit x y avyaya
  else if x = "rAtri" ∧ k = .otherKrt then [x ++ "m", x]
  else if (x ∈ ["satya", "agada"] ∧ y = "kAra") ∨
          (x ∈ ["Syena", "tila"] ∧ y = "pAta" ∧ nya = true)
       then [x ++ "m"]
  else [x]

-- coverage: 6.3.70 | kara_mum | With kāra as a non-khit kṛt member, exactly satya and agada receive compulsory mum in this fragment.
theorem kara_mum (x : String) :
    nasalForms x "kAra" .otherKrt = [x ++ "m"] ↔ x = "satya" ∨ x = "agada" := by
  by_cases hr : x = "rAtri"
  · subst x
    decide
  have hne : x ≠ x ++ "m" := by
    intro h
    have hlen := congrArg String.length h
    rw [String.length_append] at hlen
    change x.length = x.length + 1 at hlen
    omega
  by_cases hs : x = "satya" ∨ x = "agada" <;> simp [nasalForms, hr, hs, hne]

-- coverage: 6.3.71 | pata_nya | In śyena and tila compounds the pāta member and the external ña suffix are jointly required for mum.
theorem pata_nya (y : String) (n : Bool) :
    (nasalForms "Syena" y .otherKrt n = ["Syenam"] ∧
     nasalForms "tila" y .otherKrt n = ["tilam"]) ↔ y = "pAta" ∧ n = true := by
  by_cases h : y = "pAta" <;> cases n <;> simp [nasalForms, h]

-- coverage: 6.3.72 | ratri_priority | Rātri receives optional mum with other kṛt forms, compulsory mum with khit and no mum with a non-kṛt member.
theorem ratri_priority (y : String) :
    nasalForms "rAtri" y .otherKrt = ["rAtrim", "rAtri"] ∧
    nasalForms "rAtri" y .khit = ["rAtrim"] ∧
    nasalForms "rAtri" y .other = ["rAtri"] := by
  exact ⟨rfl, rfl, rfl⟩

/-! ### Nañ and saha

Ordinary negation starts with na after removal of its grammatical marker.
We represent nuṭ at the start of the second member, so that even when a
surface form begins with an-, the first member ends in a. Only the
lexicalized readings of the second members in retainedWords participate
in 75. Their internal derivations (including puṃsaka and kṣatra) are
assumed. Vowel coalescence in nāsatya and nāka is left for sandhi.
-/

def ordinaryNanj (y : String) : String × String :=
  let reduced := String.mk "na".toList.tail
  let next := if vowel (y.toList.headD ' ') then "n" ++ y else y
  (reduced, next)

def retainedWords : List String :=
  ["BrAw", "pAt", "vedas", "asatya", "muci", "kula", "Ka", "puMsaka",
   "kzatra", "kra", "aka"]

inductive Reading where
  | ordinary | lexical | inanimate
  deriving DecidableEq, Repr

def negative (y : String) (r : Reading) : List (String × String) :=
  if r = .lexical ∧ y ∈ retainedWords then [("na", y)]
  else if r = .inanimate ∧ y = "ga" then [("na", y), ordinaryNanj y]
  else [ordinaryNanj y]

-- coverage: 6.3.73 | nanj_deletion | Ordinary compound negation always deletes the original n and preserves a as the entire first member.
theorem nanj_deletion (y : String) :
    (negative y .ordinary).map Prod.fst = ["a"] := by rfl

-- coverage: 6.3.74 | nut_at_second | For any nonempty ordinary second member, nuṭ attaches at its beginning exactly in the vowel-initial branch.
theorem nut_at_second (c : Char) (tail : List Char) :
    let y := String.mk (c :: tail)
    negative y .ordinary =
      if vowel c then [("a", "n" ++ y)] else [("a", y)] := by
  dsimp only
  change [("a", if vowel c then "n" ++ String.mk (c :: tail) else String.mk (c :: tail))] = _
  split <;> rfl

example : negative "brAhmaRa" .ordinary = [("a", "brAhmaRa")] ∧
    negative "aSva" .ordinary = [("a", "naSva")] ∧
    negative "aSva" .ordinary ≠ [("an", "aSva")] := by decide

-- coverage: 6.3.75 | lexical_retention | In the lexical reading exactly the eleven analyzed second members retain na unchanged, blocking ordinary deletion and nuṭ.
theorem lexical_retention (y : String) :
    negative y .lexical = [("na", y)] ↔ y ∈ retainedWords := by
  by_cases h : y ∈ retainedWords <;> simp [negative, h, ordinaryNanj]

example : negative "kula" .lexical = [("na", "kula")] ∧
    negative "kula" .ordinary = [("a", "kula")] ∧
    negative "aka" .lexical = [("na", "aka")] ∧
    negative "aka" .ordinary = [("a", "naka")] := by decide

/-- In the one-less-than construction, eka receives the augment on its
right. Represent its own final a coalesced with the augment's vowel,
before optional d → n at the next boundary. Only the two decades in the
Kāśikā examples are recognized. -/
def oneLess (x numeral : String) : Option (String × String × String) :=
  if x = "eka" ∧ numeral ∈ ["viMSati", "triMSat"] then
    some (beforeLast x ++ "Ad", "na", numeral)
  else none

-- coverage: 6.3.76 | eka_aduk | For eka preceding negated twenty or thirty, aduk yields ekād on the left with retained na, before optional nasalization.
theorem eka_aduk (x y : String) :
    oneLess x y = some ("ekAd", "na", y) ↔ x = "eka" ∧ (y = "viMSati" ∨ y = "triMSat") := by
  unfold oneLess
  split
  · next h =>
      obtain ⟨rfl, hy⟩ := h
      exact iff_of_true rfl ⟨rfl, by simpa using hy⟩
  · next h => simp_all

-- coverage: 6.3.77 | naga_choice | Nañ before ga may retain n for inanimate referents, while the ordinary animate example has only the reduced form.
theorem naga_choice :
    negative "ga" .inanimate = [("na", "ga"), ("a", "ga")] ∧
    negative "ga" .ordinary = [("a", "ga")] ∧
    negative "kula" .inanimate = [("a", "kula")] := by decide

/-- Isolate the naming condition of 78. Other environments for saha
in the following rules and the accent of sa are outside this model. -/
def nameBoundary (x y : String) (r : Register) : String × String :=
  (if x = "saha" ∧ r = .designation then "sa" else x, y)

-- coverage: 6.3.78 | saha_in_names | With later saha rules excluded, saha changes to sa in a designation and leaves the second member intact.
theorem saha_in_names (y : String) (r : Register) :
    nameBoundary "saha" y r = ("sa", y) ↔ r = .designation := by
  cases r <;> simp [nameBoundary]

example : nameBoundary "saha" "palASa" .designation = ("sa", "palASa") ∧
    nameBoundary "saha" "yuDvan" .ordinary = ("saha", "yuDvan") ∧
    nameBoundary "sama" "palASa" .designation = ("sama", "palASa") := by decide

end Panini.Batch.B147
