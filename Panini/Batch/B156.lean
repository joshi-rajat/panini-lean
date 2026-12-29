import Std

/-!
## Aṣṭādhyāyī 6.4.100–119, local changes to an aṅga and its following affix

Sources: Kāśikāvṛtti ad 6.4.100–119, especially śṛṇudhi (102), śaknu-type
clusters (106–107), kuru (110), the three imperatives of hā (117), and edhi
(119). See https://sa.wikisource.org/wiki/काशिकावृत्तिः/षष्टोध्यायः and
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.119.htm
For the interaction of 101 and 119 see also
https://ashtadhyayi.github.io/sutra-details/?sutra=6.4.101 .

Inputs are segmented, accentless SLP1 (A ā, I ī, f ṛ, F ṝ, R ṇ, S ś, D dh,
B bh, G gh). A caller supplies grammatical inputs, including earlier changes
like the guṇa in kar + u and the effective markers of the following affix.
There is no attempt to license arbitrary combinations, infer reduplication,
generate other grades, or perform subsequent sandhi. Results are intermediate
strings. Both edits see the original boundary, a local treatment of 6.4.22.
The Vedic switch concerns 100, 102 and 103. Other possible Vedic variants
(e.g. optional retention of hi under the vārttika on 106) are outside scope.
-/

namespace Panini.Batch.B156

inductive Mark where
  | kit | ngit | plain
  deriving BEq, Repr

/-- A nonempty ending. Bare hi is distinguished from iṭ-augmented ihi
and from replacements such as tāt by its complete segmental form. -/
structure Ending where
  initial : Char
  rest : String
  mark : Mark
  sarva : Bool
  deriving Repr

def Ending.text (e : Ending) := String.mk [e.initial] ++ e.rest
def Ending.marked (e : Ending) := e.mark != .plain
def Ending.weak (e : Ending) := e.sarva && e.marked
def Ending.isHi (e : Ending) := e.sarva && e.initial == 'h' && e.rest == "i"

theorem ngitMarked (c : Char) (t : String) (s : Bool) :
    Ending.marked ⟨c,t,.ngit,s⟩ = true := by rfl

def hi : Ending := ⟨'h', "i", .ngit, true⟩
def tas : Ending := ⟨'t', "as", .ngit, true⟩
def ti : Ending := ⟨'t', "i", .plain, true⟩
def anti : Ending := ⟨'a', "nti", .ngit, true⟩

def jhal (c : Char) := "kKgGcCjJwWqQtTdDpPbBSzsh".toList.contains c
def hal (c : Char) := jhal c || "NYRnmyrlv".toList.contains c

def lastIn (s : String) (p : Char → Bool) : Bool :=
  match s.toList.reverse with
  | c :: _ => p c
  | [] => false

/-- Inspect both sounds immediately preceding the affix-final u. -/
def cluster (s : String) : Bool :=
  match s.toList.reverse with
  | x :: y :: _ => hal x && hal y
  | _ => false

def dropLast (s : String) : String := String.mk s.toList.dropLast

inductive Stem where
  | root (copy body : String)
  | uAffix (beforeU : String)       -- tan + u, su + n-u, śak + n-u, kar + u
  | snam (left right : String)     -- infixed na, e.g. bhi + na + d
  | sna (base : String)            -- base + nā
  | cin (base : String)            -- base + i
  deriving Repr

def Stem.text : Stem → String
  | .root a r => a ++ r
  | .uAffix b => b ++ "u"
  | .snam l r => l ++ "na" ++ r
  | .sna b => b ++ "nA"
  | .cin b => b ++ "i"

def Stem.hu : Stem → Bool
  | .root _ r => r == "hu"
  | _ => false

/-- 101–103, 105–106. The named Vedic śṛṇu outranks regular u-final luk. -/
def hiEdit (s : Stem) (m : Mark) (vedic : Bool) : String :=
  if vedic && (m == .plain || ["Sru", "SfRu", "pF", "kf", "vf"].contains s.text)
  then "Di"
  else match s with
  | .uAffix b => if cluster b then "hi" else ""
  | _ =>
    if lastIn s.text (· == 'a') then ""
    else if s.hu || lastIn s.text jhal then "Di"
    else "hi"

/-- In the ciṇ branch the only following tiṅ modeled is ta. The operation
is local to this slot, leaving any further derivational material alone. -/
def suffix (s : Stem) (e : Ending) (vedic : Bool) : String :=
  if e.isHi then hiEdit s e.mark vedic
  else match s with
  | .cin _ => if e.sarva && e.text == "ta" then "" else e.text
  | _ => e.text

/-- Lists encode all choices in a fixed order. 107 removes only the u.
The pre-u segment of śnu survives either choice. The kar branch combines
108–110, including the original weak context even when hi undergoes luk. -/
def uForms (b : String) (e : Ending) : List String :=
  let core := if b == "kar" && e.weak then "kur" else b
  let mv := e.initial == 'm' || e.initial == 'v'
  if e.marked && b == "kar" && (mv || e.initial == 'y') then [core]
  else if e.marked && mv && !cluster b then [core, core ++ "u"]
  else [core ++ "u"]

/-- 112–113, 116–119 in a weak environment. In the reduplicated input
`a` is the entire copy and `b` the root with its last ā already split off.
For śnā the same function receives an empty copy and a stem ending in n.
The ghu examples here are dā and dhā, and jahā is specifically hā 'leave'. -/
def weakLongA (a b : String) (e : Ending) : List String :=
  let base := a ++ b
  if b == "d" || b == "D" then
    if e.isHi then [b ++ "e"] else [base]
  else if !hal e.initial then [base]
  else if a == "ja" && b == "h" then
    if e.initial == 'y' then [base]
    else if e.isHi then [base ++ "A", base ++ "i", base ++ "I"]
    else [base ++ "i", base ++ "I"]
  else [base ++ "I"]

/-- A copy is already available for abhyasta stems. The local Vedic
upadhā rule of 100 is isolated from the earlier 6.4.98. For as in 119,
the s remaining after 111 is itself replaced by e. -/
def rootForms (a r : String) (e : Ending) (vedic : Bool) : List String :=
  let base := a ++ r
  if vedic && e.marked && (r == "Gas" || r == "Bas") then
    [a ++ (String.mk (r.toList.take 1) ++ "s")]
  else if !e.weak then [base]
  else if r == "as" then
    let reduced := a ++ "s"
    if e.isHi then [dropLast reduced ++ "e"] else [reduced]
  else if r == "daridrA" && hal e.initial then [dropLast base ++ "i"]
  else if r == "BI" && hal e.initial then [dropLast base ++ "i", base]
  else if a != "" && lastIn r (· == 'A') then weakLongA a (dropLast r) e
  else [base]

def stems (s : Stem) (e : Ending) (vedic : Bool) : List String :=
  match s with
  | .root a r => rootForms a r e vedic
  | .uAffix b => uForms b e
  | .snam l r => [l ++ (if e.weak then "n" else "na") ++ r]
  | .sna b => if e.weak then weakLongA "" (b ++ "n") e else [s.text]
  | .cin _ => [s.text]

def derive (s : Stem) (e : Ending) (vedic : Bool := false) : List String :=
  (stems s e vedic).map fun b => b ++ suffix s e vedic

-- coverage: 6.4.100 | vedicUpadha | Vedic ghas before kit and bhas before ngit lose medial a with any nonempty onset.
theorem vedicUpadha (a : String) (c : Char) (t : String) :
    stems (.root a "Gas") ⟨c,t,.kit,false⟩ true = [a ++ "Gs"] ∧
    stems (.root a "Bas") ⟨c,t,.ngit,true⟩ true = [a ++ "Bs"] := by
  constructor <;> rfl

theorem bhasControl :
    derive (.root "ba" "Bas") ti true = ["baBasti"] ∧
    derive (.root "ba" "Bas") ⟨'a',"ti",.ngit,true⟩ true = ["baBsati"] := by decide

-- coverage: 6.4.105 | ordinaryRootHi | For a root with optional copy, ordinary imperative hi is lost exactly after short a.
/-- Exact conditions for both edits on ordinary root inputs. -/
theorem ordinaryRootHi (a r : String) :
    (suffix (.root a r) hi false = "" ↔ lastIn (a ++ r) (· == 'a') = true) ∧
    (suffix (.root a r) hi false = "Di" ↔
      lastIn (a ++ r) (· == 'a') = false ∧ (r == "hu" || lastIn (a ++ r) jhal) = true) := by
  let result := if lastIn (a ++ r) (· == 'a') then "" else
    if r == "hu" || lastIn (a ++ r) jhal then "Di" else "hi"
  have eq : suffix (.root a r) hi false = result := rfl
  rw [eq]
  unfold result
  cases lastIn (a ++ r) (· == 'a') <;>
    cases (r == "hu" || lastIn (a ++ r) jhal) <;> decide

-- coverage: 6.4.101 | huAndJhal | Bare hi after hu or a jhal final, with i-augmentation and changed ending as controls.
theorem huAndJhal :
    derive (.root "ju" "hu") hi = ["juhuDi"] ∧
    derive (.snam "Bi" "d") hi = ["BindDi"] ∧
    derive (.root "" "rud") ⟨'i',"hi",.ngit,true⟩ = ["rudihi"] ∧
    derive (.root "ju" "hu") ⟨'t',"Am",.ngit,true⟩ = ["juhutAm"] := by decide

-- coverage: 6.4.102 | vedicHi | The five named Vedic inputs receive dhi, with ordinary shRNu as a deletion control.
theorem vedicHi :
    [Stem.root "" "Sru", .uAffix "SfR", .root "" "pF", .root "" "kf", .root "" "vf"].map
      (fun s => suffix s hi true) = List.replicate 5 "Di" ∧
    derive (.uAffix "SfR") hi true = ["SfRuDi"] ∧
    derive (.uAffix "SfR") hi = ["SfRu"] := by decide

-- coverage: 6.4.103 | vedicPit | Vedic pit hi, represented without ngit, triggers dhi independently of the root.
theorem vedicPit (a r : String) :
    suffix (.root a r) {hi with mark := .plain} true = "Di" := by rfl

theorem vedicPitControl :
    derive (.root "yu" "yo") {hi with mark := .plain} true = ["yuyoDi"] ∧
    suffix (.root "" "prIRI") hi true = "hi" := by decide

-- coverage: 6.4.104 | cinLuk | Erasing the immediately following ta retains the cin vowel and any further material.
theorem cinLuk (b outer : String) :
    (derive (.cin b) ⟨'t',"a",.ngit,true⟩).map (· ++ outer) = [(b ++ "i") ++ outer] := by
  simp [derive, stems, Stem.text, suffix, Ending.isHi, Ending.text]

theorem shortALuk :
    derive (.root "" "paca") hi = ["paca"] ∧
    derive (.root "" "paWa") hi = ["paWa"] ∧
    derive (.sna "lu") hi = ["lunIhi"] ∧
    derive (.root "" "yu") hi = ["yuhi"] := by decide

-- coverage: 6.4.106 | nonclusterHi | For every modeled affixal u the ordinary hi disappears exactly outside a preceding cluster.
theorem nonclusterHi (b : String) :
    suffix (.uAffix b) hi false = "" ↔ cluster b = false := by
  change (if cluster b then "hi" else "") = "" ↔ cluster b = false
  cases cluster b <;> decide

theorem clusterControl :
    derive (.uAffix "sun") hi = ["sunu"] ∧
    derive (.uAffix "prApn") hi = ["prApnuhi"] ∧
    derive (.uAffix "Sakn") ⟨'m',"as",.ngit,true⟩ = ["Saknumas"] := by decide

-- coverage: 6.4.107 | optionalU | Both retention and loss of affixal u before ngit m or v outside clusters and the kar exception.
theorem optionalU (b t : String) (hk : b ≠ "kar") (hc : cluster b = false) :
    uForms b ⟨'m',t,.ngit,true⟩ = [b, b ++ "u"] ∧
    uForms b ⟨'v',t,.ngit,true⟩ = [b, b ++ "u"] := by
  simp [uForms, ngitMarked, hk, hc]

theorem snuRetainsN :
    derive (.uAffix "sun") ⟨'v',"as",.ngit,true⟩ = ["sunvas","sunuvas"] ∧
    derive (.uAffix "tan") ⟨'m',"as",.ngit,true⟩ = ["tanmas","tanumas"] := by decide

-- coverage: 6.4.108 | obligatoryKar | Only the u-less branch of kar plus u survives for weak m and v endings.
theorem obligatoryKar (t : String) :
    derive (.uAffix "kar") ⟨'m',t,.ngit,true⟩ = ["kur" ++ ("m" ++ t)] ∧
    derive (.uAffix "kar") ⟨'v',t,.ngit,true⟩ = ["kur" ++ ("v" ++ t)] := by
  constructor <;> rfl

-- coverage: 6.4.109 | yAfterKar | Weak y extends the obligatory u loss to kar but not tan.
theorem yAfterKar (t : String) :
    derive (.uAffix "kar") ⟨'y',t,.ngit,true⟩ = ["kur" ++ ("y" ++ t)] ∧
    derive (.uAffix "tan") ⟨'y',t,.ngit,true⟩ = ["tanu" ++ ("y" ++ t)] := by
  constructor <;> rfl

-- coverage: 6.4.110 | kuruGrade | Inner a of kar plus u becomes u in a weak sarvadhatuka context even when hi disappears.
theorem kuruGrade :
    derive (.uAffix "kar") hi = ["kuru"] ∧
    derive (.uAffix "kar") tas = ["kurutas"] ∧
    uForms "kar" ti = ["karu"] ∧
    uForms "kar" {tas with sarva := false} = ["karu"] := by decide

-- coverage: 6.4.111 | snamAndAs | Weak endings delete the a of infixed na and of as with strong controls.
theorem snamAndAs (l r : String) :
    stems (.snam l r) tas false = [l ++ "n" ++ r] ∧
    stems (.snam l r) ti false = [l ++ "na" ++ r] ∧
    derive (.root "" "as") anti = ["santi"] ∧
    derive (.root "" "as") ti = ["asti"] := by
  refine ⟨rfl,rfl,?_⟩
  decide

-- coverage: 6.4.112 | longAVowel | Weak a-initial affixes remove final A in shna and reduplicated mi-ma.
theorem longAVowel (b t : String) :
    stems (.sna b) ⟨'a',t,.ngit,true⟩ false = [b ++ "n"] ∧
    stems (.root "mi" "mA") ⟨'a',t,.ngit,true⟩ false = ["mim"] := by
  constructor
  · simp [stems, weakLongA, Ending.weak, ngitMarked, Ending.isHi, hal, jhal]
  · rfl

-- coverage: 6.4.113 | longIException | Weak consonant onsets give long i to shna and mi-ma while a ghu stem lacks this replacement.
theorem longIException :
    derive (.sna "lu") tas = ["lunItas"] ∧
    derive (.root "mi" "mA") ⟨'t',"e",.ngit,true⟩ = ["mimIte"] ∧
    stems (.root "da" "dA") tas false = ["dad"] ∧
    derive (.sna "lu") ti = ["lunAti"] := by decide

-- coverage: 6.4.114 | daridraShort | Short i replaces the final A of daridra with weak t but not strong t.
theorem daridraShort :
    derive (.root "" "daridrA") tas = ["daridritas"] ∧
    derive (.root "" "daridrA") ti = ["daridrAti"] := by decide

-- coverage: 6.4.115 | bhiChoices | Reduplicated bhi permits short and long i before weak t, with an onset control.
theorem bhiChoices :
    derive (.root "bi" "BI") tas = ["biBitas","biBItas"] ∧
    stems (.root "bi" "BI") anti false = ["biBI"] := by decide

-- coverage: 6.4.116 | haChoices | The reduplicated ha of jahati admits short i alongside regular long i before weak t.
theorem haChoices :
    derive (.root "ja" "hA") tas = ["jahitas","jahItas"] ∧
    derive (.root "ja" "hA") ti = ["jahAti"] ∧
    derive (.root "ja" "hA") ⟨'a',"ti",.ngit,true⟩ = ["jahati"] := by decide

-- coverage: 6.4.117 | haImperative | Exactly three outcomes at the imperative hi boundary of jaha.
theorem haImperative :
    derive (.root "ja" "hA") hi = ["jahAhi","jahihi","jahIhi"] := by decide

-- coverage: 6.4.118 | haBeforeY | For ngit sarvadhatuka y the jaha alternatives collapse to vowel deletion.
theorem haBeforeY (t : String) :
    derive (.root "ja" "hA") ⟨'y',t,.ngit,true⟩ = ["jah" ++ ("y" ++ t)] := by rfl

/-- The operation removes all of the copy irrespective of its length. -/
theorem ghuCopyLoss (a : String) (h : a ≠ "") :
    stems (.root a "dA") hi false = ["de"] ∧
    stems (.root a "DA") hi false = ["De"] := by
  have h' : (a != "") = true := by simp [h]
  simp only [stems, rootForms, h']
  constructor <;> rfl

-- coverage: 6.4.119 | givePlaceBe | Reduplicant loss and e in da and dha imperatives, with as combining 101, 111 and 119.
theorem givePlaceBe :
    derive (.root "da" "dA") hi = ["dehi"] ∧
    derive (.root "da" "DA") hi = ["Dehi"] ∧
    derive (.root "" "as") hi = ["eDi"] := by decide

end Panini.Batch.B156
