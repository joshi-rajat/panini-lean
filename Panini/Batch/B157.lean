import Std

/-!
# Local stem alternations, Aṣṭādhyāyī 6.4.120–139

Text keyed to the ashtadhyayi-com/data edition (1ad4bfdf). Examples, exclusions
and readings follow the Kāśikāvṛtti and Nyāsa at Sanskrit Documents, e.g.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.120.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.125.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.128.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.133.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.135.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.139.htm

Strings are SLP1, one character per sound. In particular S = ś, z = ṣ, R = ṇ,
F = ṝ, T = th, D = dh, B = bh, G = gh, Y = ñ. Lists are alternatives at the
indicated derivational stage. No claim about final sandhi, accent, derivation
of the suffixes or licensing of a root with a particular ending.
-/

namespace Panini.Batch.B157

def consonant (c : Char) : Bool :=
  "kKgGNcCjJYwWqQRtTdDnpPbBmyrlvSzsh".toList.contains c

/-!
## Perfects

The input is a segmented monosyllabic root, its already formed abhyāsa
and, for rādh, a semantic distinction. For the ṝ cases we model the stage
with guṇa ar as in the Nyāsa on 6.4.122,124. The source vowel records
provenance. This does not infer where guṇa is independently licensed.
Only initial substitutions visible in the abhyāsa are tested.
-/

structure Root where
  left : String
  vowel : Char
  right : String
  copy : String

def Root.name (r : Root) := r.left ++ String.singleton r.vowel ++ r.right

def Root.graded (r : Root) := r.vowel == 'F'

def Root.nucleus (r : Root) := if r.graded then 'a' else r.vowel

def Root.tail (r : Root) := if r.graded then "r" ++ r.right else r.right

def singleHal (s : String) : Bool :=
  match s.toList with
  | [c] => consonant c
  | _ => false

def regular (r : Root) : Bool :=
  singleHal r.left && singleHal r.tail && r.nucleus == 'a' &&
    r.copy.toList.head? == r.left.toList.head?

def excluded (r : Root) : Bool :=
  r.name == "Sas" || r.name == "dad" || r.left.toList.head? == some 'v' || r.graded

inductive Ending where
  | atus | us | middle | thal (withIt : Bool) | a | kvasu
  deriving DecidableEq

def Ending.text : Ending → String
  | .atus => "atus"
  | .us => "us"
  | .middle => "e"
  | .thal true => "iTa"
  | .thal false => "Ta"
  | .a => "a"
  | .kvasu => "vas"

def Ending.kit : Ending → Bool
  | .atus | .us | .middle | .kvasu => true
  | _ => false

inductive Mode where
  | preserve | replace | either
  deriving DecidableEq

def phanGroup := ["PaR", "rAj", "BrAj", "BrAS", "BlAS", "syam", "svan"]

/-- Named exceptions license even cluster, changed-initial and graded cases.
The outer gate applies to every exception as well as the general rule. -/
def mode (r : Root) (e : Ending) (injury : Bool) : Mode :=
  if !(e.kit || e == .thal true) then .preserve
  else if ["jF", "Bram", "tras"].contains r.name || phanGroup.contains r.name
    then .either
  else if ["tF", "Pal", "Baj", "trap"].contains r.name ||
      (r.name == "rAD" && injury) then .replace
  else if regular r && !excluded r then .replace
  else .preserve

def copied (r : Root) :=
  r.copy ++ r.left ++ String.singleton r.nucleus ++ r.tail

def contracted (r : Root) := r.left ++ "e" ++ r.tail

def perfectStems (r : Root) (e : Ending) (injury : Bool) : List String :=
  match mode r e injury with
  | .preserve => [copied r]
  | .replace => [contracted r]
  | .either => [contracted r, copied r]

def perfect (r : Root) (e : Ending) (injury : Bool := false) : List String :=
  (perfectStems r e injury).map (· ++ e.text)

/-- The two operations stay paired even in an optional derivation. -/
theorem paired (r : Root) (e : Ending) (h : Bool) (s : String)
    (hs : s ∈ perfectStems r e h) : s = contracted r ∨ s = copied r := by
  unfold perfectStems at hs
  cases hm : mode r e h <;> simp [hm] at hs <;> simp [hs]

theorem outsidePerfectGate (r : Root) (h : Bool) (e : Ending)
    (hk : e.kit = false) (ht : e ≠ .thal true) :
    perfectStems r e h = [copied r] := by
  simp [perfectStems, mode, hk, ht]

def pac : Root := ⟨"p", 'a', "c", "pa"⟩

-- coverage: 6.4.120 | perfectShape | Short a in pac contrasts with clusters, long vowel, changed initial and strong ending.
theorem perfectShape :
    perfect pac .atus = ["pecatus"] ∧
    perfect pac .a = ["papaca"] ∧
    perfect ⟨"Sr", 'a', "m", "Sa"⟩ .us = ["SaSramus"] ∧
    perfect ⟨"r", 'A', "s", "ra"⟩ .middle = ["rarAse"] ∧
    perfect ⟨"k", 'a', "R", "ca"⟩ .us = ["cakaRus"] := by decide

-- coverage: 6.4.121 | setThal | The iṭ branch of thal contracts pac, while unaugmented thal and clustered takṣ retain the copy.
theorem setThal :
    perfect pac (.thal true) = ["peciTa"] ∧
    perfectStems pac (.thal false) false = ["papac"] ∧
    perfect ⟨"t", 'a', "kz", "ta"⟩ (.thal true) = ["tatakziTa"] := by decide

-- coverage: 6.4.122 | fourExtensions | The four named verbs bypass the guṇa, changed-initial or cluster restrictions.
theorem fourExtensions :
    perfect ⟨"t", 'F', "", "ta"⟩ .atus = ["teratus"] ∧
    perfect ⟨"P", 'a', "l", "pa"⟩ .us = ["Pelus"] ∧
    perfect ⟨"B", 'a', "j", "ba"⟩ (.thal true) = ["BejiTa"] ∧
    perfect ⟨"tr", 'a', "p", "ta"⟩ .middle = ["trepe"] := by decide

-- coverage: 6.4.123 | radhMeaning | With injury sense rādh contracts its long ā under the shared perfect gate.
theorem radhMeaning :
    let r : Root := ⟨"r", 'A', "D", "ra"⟩
    ("apa" ++ ·) <$> perfect r .atus true = ["apareDatus"] ∧
    perfect r .atus false = ["rarADatus"] ∧
    perfect r (.thal true) true = ["reDiTa"] := by decide

-- coverage: 6.4.124 | optionalThree | The two coupled outcomes for jṝ, bhram and tras in selected endings.
theorem optionalThree :
    perfect ⟨"j", 'F', "", "ja"⟩ .atus = ["jeratus", "jajaratus"] ∧
    perfect ⟨"Br", 'a', "m", "ba"⟩ .us = ["Bremus", "baBramus"] ∧
    perfect ⟨"tr", 'a', "s", "ta"⟩ (.thal true) = ["tresiTa", "tatrasiTa"] := by decide

-- coverage: 6.4.125 | sevenAndBoundary | All seven roots from phaṇ receive paired alternatives, while dhvan stays reduplicated.
theorem sevenAndBoundary :
    perfect ⟨"P", 'a', "R", "pa"⟩ .us = ["PeRus", "paPaRus"] ∧
    perfect ⟨"r", 'A', "j", "ra"⟩ .us = ["rejus", "rarAjus"] ∧
    perfect ⟨"Br", 'A', "j", "ba"⟩ .middle = ["Breje", "baBrAje"] ∧
    perfect ⟨"Br", 'A', "S", "ba"⟩ .middle = ["BreSe", "baBrASe"] ∧
    perfect ⟨"Bl", 'A', "S", "ba"⟩ .middle = ["BleSe", "baBlASe"] ∧
    perfect ⟨"sy", 'a', "m", "sa"⟩ .us = ["syemus", "sasyamus"] ∧
    perfect ⟨"sv", 'a', "n", "sa"⟩ .us = ["svenus", "sasvanus"] ∧
    perfect ⟨"Dv", 'a', "n", "da"⟩ .us = ["daDvanus"] := by decide

-- coverage: 6.4.126 | prohibitions | Otherwise eligible śas, dad, vam and the guṇa ar of śṝ keep both copy and a.
theorem prohibitions :
    let roots : List Root := [⟨"S", 'a', "s", "Sa"⟩, ⟨"d", 'a', "d", "da"⟩,
      ⟨"v", 'a', "m", "va"⟩, ⟨"S", 'F', "", "Sa"⟩]
    roots.all regular = true ∧
    List.zipWith (fun r e => perfectStems r e false) roots [.us, .middle, .atus, .us] =
      [["SaSas"], ["dadad"], ["vavam"], ["SaSar"]] := by decide

/-!
## Nominal aṅgas

Only a small selection of svādi suffixes is represented. The first two
are non-neuter, śī is neuter dual and śi neuter plural. The bha test uses
1.1.42–43 and 1.4.18. Aṇ is the only taddhita here. Recognized compound
members and affixes are supplied with their morphological boundaries.
Results are stems before addition of endings, num, vṛddhi of the initial
vowel in derivatives, nasal assimilation, ṣatva or tripādī changes.
-/

inductive Suffix where
  | suNom | au | sas | ta | ni | shiDual | shiPlural | bhyam | suLoc | anDeriv
  deriving DecidableEq

def Suffix.initial : Suffix → Char
  | .suNom | .suLoc => 's'
  | .au => 'O'
  | .sas | .anDeriv => 'a'
  | .ta => 'A'
  | .ni | .shiPlural => 'i'
  | .shiDual => 'I'
  | .bhyam => 'B'

def Suffix.strong : Suffix → Bool
  | .suNom | .au | .shiPlural => true
  | _ => false

def Suffix.bha (e : Suffix) : Bool :=
  !e.strong && ("aAiIuUfFxXeEoOy".toList.contains e.initial)

/-- The argument of an is the stem without final an. In anc, the Boolean
indicates a nasal still present. The other constructors keep affixal vas
and the final members pād and vāh separate from homophones. -/
inductive Base where
  | an (front : String)
  | pad (front : String)
  | vas (front : String)
  | vah (front : String)
  | anc (front : String) (nasal : Bool)
  | other (text : String)
  deriving DecidableEq

def Base.spelling : Base → String
  | .an p => p ++ "an"
  | .pad p => p ++ "pAd"
  | .vas p => p ++ "vas"
  | .vah p => p ++ "vAh"
  | .anc p nasal => p ++ (if nasal then "aYc" else "ac")
  | .other s => s

/-- Replacement of final n by t precedes the bha section. For arvan
we distinguish the bare stem from the negative compound anarvan by
the actual initial segment. For maghavan we retain both attested paths. -/
def prior (e : Suffix) (b : Base) : List Base :=
  match b with
  | .an p =>
    let changed := Base.other (p ++ "at")
    if p == "arv" && e != .suNom then [changed]
    else if p == "maGav" then [changed, b]
    else [b]
  | _ => [b]

-- coverage: 6.4.127 | arvanConditions | Final t for bare arvan outside nominative su, distinguishing locative su and the negative compound.
theorem arvanConditions :
    (∀ e, e ≠ Suffix.suNom → prior e (.an "arv") = [.other "arvat"]) ∧
    prior .suNom (.an "arv") = [.an "arv"] ∧
    prior .suLoc (.an "arv") = [.other "arvat"] ∧
    (∀ e, prior e (.an "anarv") = [.an "anarv"]) := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · intro e he
    cases e <;> first | rfl | contradiction
  · intro e
    rfl

/-- The final cluster of the part immediately preceding an matters.
E.g. the m of sāman is not preceded by a consonant. -/
def protectedCluster (p : String) : Bool :=
  match p.toList.reverse with
  | last :: penult :: _ => (last == 'v' || last == 'm') && consonant penult
  | _ => false

/-- Aṇ normally preserves an (6.4.167). The han example is
restricted to bhrūṇahan. Dhṛtarājan is also taken lexically. -/
def specialAn (p : String) : Bool :=
  p.toList.reverse.head? == some 'z' || p == "BrURah" || p == "DftarAj"

/-- We include the ordinary contraction following v → u (6.1.108).
Only the local combinations a + u, u + u and a + ūṭ are needed for
the selected examples (6.1.87, 6.1.101, 6.1.89). -/
def vocalize (front rest : String) (longU : Bool) : String :=
  match front.toList.reverse with
  | 'a' :: cs => String.mk cs.reverse ++ (if longU then "O" else "o") ++ rest
  | 'u' :: cs => String.mk cs.reverse ++ "U" ++ rest
  | _ => front ++ (if longU then "U" else "u") ++ rest

def anForms (e : Suffix) (p : String) : List String :=
  let keep := p ++ "an"
  let dropA := p ++ "n"
  if e == .anDeriv then
    if specialAn p then [dropA] else [keep]
  else if ["Sv", "yuv", "maGav"].contains p then
    [vocalize (p.dropRight 1) "n" false]
  else if protectedCluster p then [keep]
  else if e == .ni || e == .shiDual then [dropA, keep]
  else [dropA]

/-- A single scope test for all the operations of 6.4.130–139.
For añc, the input to deletion has independently lost ñ. Any lengthening
of the first member is outside this operation. -/
def bhaStage (e : Suffix) (b : Base) : List String :=
  if !e.bha then [b.spelling] else
  match b with
  | .an p => anForms e p
  | .pad p => [p ++ "pad"]
  | .vas p => [vocalize p "s" false]
  | .vah p => [vocalize p "h" true]
  | .anc p false => [p ++ (if p == "ud" then "Ic" else "c")]
  | _ => [b.spelling]

def nominal (e : Suffix) (b : Base) := (prior e b).flatMap (bhaStage e)

-- coverage: 6.4.128 | maghavanBranches | The t and n paths survive in the nominative, with only the n path vocalizing before instrumental ṭā.
theorem maghavanBranches :
    nominal .suNom (.an "maGav") = ["maGavat", "maGavan"] ∧
    nominal .ta (.an "maGav") = ["maGavat", "maGon"] := by decide

-- coverage: 6.4.129 | scopeBoundary | Every represented non-bha context disables all 6.4.130–139 edits without undoing 6.4.127–128.
theorem scopeBoundary (e : Suffix) (h : e.bha = false) (b : Base) :
    nominal e b = (prior e b).map Base.spelling := by
  unfold nominal
  induction prior e b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, ih]
    simp [bhaStage, h]

-- coverage: 6.4.130 | finalFoot | Compound-final pād shortens to pad preserving any preceding member before ṭā but not au.
theorem finalFoot (p : String) :
    nominal .ta (.pad p) = [p ++ "pad"] ∧ nominal .au (.pad p) = [p ++ "pAd"] :=
  ⟨rfl, rfl⟩

-- coverage: 6.4.131 | participle | Vasu in vidvas and kvasu on contracted pac undergo v to u before a weak vowel ending, before ṣatva.
theorem participle :
    nominal .sas (.vas "vid") = ["vidus"] ∧
    nominal .bhyam (.vas "vid") = ["vidvas"] ∧
    ((perfectStems pac .kvasu false).flatMap (fun s => nominal .ta (.vas s))) =
      ["pecus"] := by decide

-- coverage: 6.4.132 | longVocalization | Vāh gives ūh with local vṛddhi after a, contrasted with ordinary u and a non-bha ending.
theorem longVocalization :
    vocalize "" "h" true = "Uh" ∧
    nominal .ta (.vah "prazWa") = ["prazWOh"] ∧
    nominal .sas (.vah "ditya") = ["dityOh"] ∧
    nominal .au (.vah "ditya") = ["dityavAh"] := by decide

-- coverage: 6.4.133 | namedNasals | Śvan, yuvan and maghavan vocalize only on the n path before non-taddhita bha endings.
theorem namedNasals :
    let bs : List Base := [.an "Sv", .an "yuv", .an "maGav", .other "maGavat"]
    bs.flatMap (bhaStage .ta) = ["Sun", "yUn", "maGon", "maGavat"] ∧
    bs.flatMap (bhaStage .anDeriv) = ["Svan", "yuvan", "maGavan", "maGavat"] := by decide

-- coverage: 6.4.134 | finalAn | Ordinary final an loses just its a before a weak instrumental ending, subject to lexical and cluster exceptions.
theorem finalAn (p : String) (hn : ["Sv", "yuv", "maGav"].contains p = false)
    (hc : protectedCluster p = false) : bhaStage .ta (.an p) = [p ++ "n"] := by
  change anForms .ta p = _
  unfold anForms
  rw [hn, hc]
  rfl

-- coverage: 6.4.135 | derivationalAn | Before aṇ the ṣ, han and dhṛtarājan cases lose a while sāman preserves it.
theorem derivationalAn :
    [Base.an "ukz", .an "takz", .an "BrURah", .an "DftarAj", .an "sAm"].flatMap
      (nominal .anDeriv) = ["ukzn", "takzn", "BrURahn", "DftarAjn", "sAman"] := by decide

-- coverage: 6.4.136 | optionalAn | Locative ṅi and neuter dual śī allow both bases, unlike strong plural śi.
theorem optionalAn :
    nominal .ni (.an "rAj") = ["rAjn", "rAjan"] ∧
    nominal .shiDual (.an "sAm") = ["sAmn", "sAman"] ∧
    nominal .shiPlural (.an "sAm") = ["sAman"] := by decide

-- coverage: 6.4.137 | clusterContrast | Clusters ending in v or m block both ordinary and optional loss, unlike a single m or kṣ.
theorem clusterContrast :
    nominal .ta (.an "parv") = ["parvan"] ∧
    nominal .ni (.an "karm") = ["karman"] ∧
    nominal .ta (.an "sAm") = ["sAmn"] ∧
    nominal .ta (.an "takz") = ["takzn"] := by decide

-- coverage: 6.4.138 | acLoss | After independent nasal loss añc loses a in a bha context except after ud.
theorem acLoss (p : String) (hp : p ≠ "ud") (e : Suffix) (h : e.bha = true) :
    bhaStage e (.anc p false) = [p ++ "c"] ∧
    bhaStage e (.anc p true) = [p ++ "aYc"] := by
  simp [bhaStage, Base.spelling, hp, h]

-- coverage: 6.4.139 | udException | Ud triggers ī instead of deletion only on the nasal-less bha branch.
theorem udException :
    nominal .ta (.anc "ud" false) = ["udIc"] ∧
    nominal .ta (.anc "ud" true) = ["udaYc"] ∧
    nominal .bhyam (.anc "ud" false) = ["udac"] := by decide

end Panini.Batch.B157
