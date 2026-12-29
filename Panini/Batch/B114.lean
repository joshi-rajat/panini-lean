import Std

/-!
# Pāṇini 5.3.100–119 · similarity, svārtha and tadrāja

Rule text follows the pinned ashtadhyayi-com/data sūtrapāṭha
(1ad4bfdf66bf73763e4be689d37382e46288bfe4). For the readings, gaṇa
examples and counterexamples see Jayāditya and Vāmana's Kāśikā ad loc.,
with the Nyāsa and Bālamanoramā, at Sanskrit Documents.

* [5.3.100](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.100.htm)
  and [5.3.101](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.101.htm)
  distinguish kan-lup from the wider scope of iva beginning with vasti.
* [5.3.104](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.104.htm),
  [5.3.106](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.106.htm)
  and [5.3.109](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.3.109.htm)
  motivate the bhavya sense, the two levels of comparison and the ṭhac/ṭhak pair.
* [5.3.112](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.112.htm)
  through [5.3.119](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.119.htm),
  especially [5.3.114](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.3.114.htm)
  and [5.3.118](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.118.htm),
  support the scope changes in the second half.

Inputs are analyzed, unaccented IAST stems. Only listed examples from larger
gaṇas are included. A result lists the licensed operations in this fragment.
An empty list says nothing about other rules or the possibility of paraphrase.
The rendering layer models just the stem changes needed for the examples,
before gender and number inflection. No general sandhi, accent, plural luk,
default kan or global resolution of exceptions is claimed.
-/

namespace Panini.Batch.B114

/-- The alternatives preserve their indicatory letters. In ASCII names
N = ṇ, Ny = ñ, Dh = ḍh, Th = ṭh, T = ṭ, I = ī, A = ā. -/
inductive Affix where
  | kanLup | DhaNy | Dha | yat | cha | aN | Thak | Thac | Ikak | thAl
  | nya | nyaT | TeNyaN | aNy | yaNy
  deriving DecidableEq, Repr

/-- Record which rule introduced this occurrence of an affix, even for lup. -/
structure Grant where
  rule : Nat
  affix : Affix
  deriving DecidableEq, Repr

def Grant.tadraja (g : Grant) : Bool :=
  decide (112 ≤ g.rule ∧ g.rule ≤ 118)

private def strengthenFirst : List Char → List Char
  | [] => []
  | 'a' :: 'i' :: cs => 'a' :: 'i' :: cs
  | 'a' :: 'u' :: cs => 'a' :: 'u' :: cs
  | c :: cs =>
    match c with
    | 'a' | 'ā' => 'ā' :: cs
    | 'i' | 'ī' | 'e' => 'a' :: 'i' :: cs
    | 'u' | 'ū' | 'o' => 'a' :: 'u' :: cs
    | 'ṛ' => 'ā' :: 'r' :: cs
    | _ => c :: strengthenFirst cs

private def joiningBase (s : List Char) : List Char :=
  match s.reverse with
  | 'a' :: cs | 'ā' :: cs | 'i' :: cs | 'ī' :: cs => cs.reverse
  | 'u' :: cs => cs.reverse ++ ['a', 'v']
  | _ => s

private def Affix.strengthens : Affix → Bool
  | .DhaNy | .aN | .Thak | .Ikak | .nya | .nyaT | .TeNyaN | .aNy | .yaNy => true
  | _ => false

private def Affix.exponent : Affix → String
  | .kanLup => ""
  | .DhaNy | .Dha => "eya"
  | .yat | .nya | .nyaT | .yaNy => "ya"
  | .cha => "īya"
  | .aN | .aNy => "a"
  | .Thak | .Thac => "ika"
  | .Ikak => "īka"
  | .thAl => "thā"
  | .TeNyaN => "eṇya"

/-- Small shared stem renderer. The u → av case is used for dru and parśu.
Vṛddhi is applied to the first vowel only. -/
def derive (x : String) (a : Affix) : String :=
  match a with
  | .kanLup => x
  | .thAl => x ++ a.exponent
  | _ =>
    let cs := if a.strengthens then strengthenFirst x.toList else x.toList
    String.mk (joiningBase cs) ++ a.exponent

def render (x : String) (gs : List Grant) : List String :=
  gs.map fun g => derive x g.affix

/-! ## 5.3.100–111

The outer comparison may be absent. A worthy person in 104 is the intended
bhavya referent of the tree comparison. In 106, the compound must itself
express an analogy, independently of the outer comparison.
-/

inductive Iva where
  | plain | replica | naming | worthy
  deriving DecidableEq

inductive Scope where
  | literal | memberOnly | whole
  deriving DecidableEq

inductive Basis where
  | lexical (stem : String)
  | compound (left right : String) (inner : Scope)

def Basis.text : Basis → String
  | .lexical x => x
  | .compound l r _ => l ++ r

/-- Kuśāgra and ekaśālā are taken as lexical inputs. Only the principal ḍha
reading of 102 is modeled. The alternative segmentation allowing ḍhañ
reported in the Kāśikā is outside this classifier. -/
def lexical (x : String) (sense : Iva) (vedic : Bool) : List Grant :=
  if x ∈ ["devapatha", "haṃsapatha", "jalapatha", "rājapatha"] then
    if sense = .replica ∨ sense = .naming then [⟨100, .kanLup⟩] else []
  else if x = "vasti" then [⟨101, .DhaNy⟩]
  else if x = "śilā" then [⟨102, .Dha⟩]
  else if x ∈ ["śākhā", "mukha", "jaghana", "śṛṅga", "megha", "caraṇa", "skandha", "agra"]
    then [⟨103, .yat⟩]
  else if x = "dru" ∧ sense = .worthy then [⟨104, .yat⟩]
  else if x = "kuśāgra" then [⟨105, .cha⟩]
  else if x ∈ ["śarkarā", "kapālikā", "puṇḍarīka", "śatapatra", "sikatā"] then [⟨107, .aN⟩]
  else if x ∈ ["aṅguli", "bharuja", "maṇḍala", "śikhara", "kuliśa"] then [⟨108, .Thak⟩]
  else if x = "ekaśālā" then [⟨109, .Thac⟩, ⟨109, .Thak⟩]
  else if x ∈ ["karka", "lohita"] then [⟨110, .Ikak⟩]
  else if x ∈ ["pratna", "pūrva", "viśva", "ima"] ∧ vedic = true then [⟨111, .thAl⟩]
  else []

def likeness (b : Basis) (outer : Option Iva) (vedic : Bool) : List Grant :=
  match outer, b with
  | none, _ => []
  | some k, .lexical x => lexical x k vedic
  | some _, .compound _ _ .whole => [⟨106, .cha⟩]
  | some _, .compound _ _ _ => []

def compared (b : Basis) (outer : Option Iva) (vedic : Bool := false) : List String :=
  render b.text (likeness b outer vedic)

theorem no_outer_comparison (b : Basis) (v : Bool) : compared b none v = [] := by
  cases b <;> rfl

-- coverage: 5.3.100 | devapatha_lup | Replica or naming comparison on sampled path stems elides kan and preserves the input.
theorem devapatha_lup (k : Iva) (v : Bool) :
    lexical "devapatha" k v =
      (if k = .replica ∨ k = .naming then [⟨100, .kanLup⟩] else []) ∧
    compared (.lexical "haṃsapatha") (some .replica) v = ["haṃsapatha"] := by
  cases k <;> cases v <;> decide

-- coverage: 5.3.101 | vasti_eya | Vasti takes ḍhañ across the sampled similarity senses, including replicas.
theorem vasti_eya (k : Iva) :
    lexical "vasti" k false = [⟨101, .DhaNy⟩] ∧
    compared (.lexical "vasti") (some k) = ["vāsteya"] := by
  cases k <;> decide

-- coverage: 5.3.102 | sila_without_strengthening | The principal ḍha reading generates śileya with no initial vṛddhi.
theorem sila_without_strengthening (k : Iva) :
    lexical "śilā" k false = [⟨102, .Dha⟩] ∧
    compared (.lexical "śilā") (some k) = ["śileya"] ∧
    derive "śilā" .DhaNy ≠ derive "śilā" .Dha := by
  cases k <;> decide

-- coverage: 5.3.103 | sakha_yat | Three śākhādi comparisons use yat with final vowel loss.
theorem sakha_yat :
    ["śākhā", "mukha", "jaghana"].map (fun x => compared (.lexical x) (some .plain)) =
      [["śākhya"], ["mukhya"], ["jaghanya"]] := by decide

-- coverage: 5.3.104 | dru_bhavya | The special dru comparison gives dravya only for the bhavya reading.
theorem dru_bhavya (k : Iva) :
    compared (.lexical "dru") (some k) = (if k = .worthy then ["dravya"] else []) := by
  cases k <;> decide

-- coverage: 5.3.105 | kusagra_cha | Lexical kuśāgra gives kuśāgrīya without a prior compound-wide analogy.
theorem kusagra_cha (k : Iva) :
    lexical "kuśāgra" k false = [⟨105, .cha⟩] ∧
    compared (.lexical "kuśāgra") (some k) = ["kuśāgrīya"] := by
  cases k <;> decide

-- coverage: 5.3.106 | nested_comparison | Both an outer comparison and an inner whole-compound analogy are necessary for cha.
theorem nested_comparison (x y : String) (s : Scope) (k : Option Iva) (v : Bool) :
    likeness (.compound x y s) k v = [⟨106, .cha⟩] ↔ k ≠ none ∧ s = .whole := by
  cases k <;> cases s <;> simp [likeness]

theorem crow_and_palm :
    compared (.compound "kāka" "tāla" .whole) (some .plain) = ["kākatālīya"] ∧
    compared (.compound "kāka" "tāla" .memberOnly) (some .plain) = [] := by decide

-- coverage: 5.3.107 | sarkara_an | Two śarkarādi members exhibit aṇ with initial vṛddhi.
theorem sarkara_an :
    lexical "śarkarā" .plain false = [⟨107, .aN⟩] ∧
    compared (.lexical "śarkarā") (some .plain) = ["śārkara"] ∧
    compared (.lexical "kapālikā") (some .plain) = ["kāpālika"] := by decide

-- coverage: 5.3.108 | anguli_thak | Aṅguli and bharuja yield strengthened -ika stems with ṭhak.
theorem anguli_thak :
    lexical "aṅguli" .plain false = [⟨108, .Thak⟩] ∧
    compared (.lexical "aṅguli") (some .plain) = ["āṅgulika"] ∧
    compared (.lexical "bharuja") (some .plain) = ["bhārujika"] := by decide

-- coverage: 5.3.109 | ekasala_alternatives | Ṭhac and the preceding ṭhak give two distinct ekaśālā derivatives.
theorem ekasala_alternatives :
    lexical "ekaśālā" .plain false = [⟨109, .Thac⟩, ⟨109, .Thak⟩] ∧
    compared (.lexical "ekaśālā") (some .plain) = ["ekaśālika", "aikaśālika"] ∧
    derive "ekaśālā" .Thac ≠ derive "ekaśālā" .Thak := by decide

-- coverage: 5.3.110 | karka_lohita | Īkak produces kārkīka and lauhitīka with different initial vowel changes.
theorem karka_lohita :
    compared (.lexical "karka") (some .plain) = ["kārkīka"] ∧
    compared (.lexical "lohita") (some .plain) = ["lauhitīka"] ∧
    lexical "karkalohita" .plain false = [] := by decide

-- coverage: 5.3.111 | vedic_thal | All four stems take thāl in Vedic similarity contexts and are blocked here outside Vedic.
theorem vedic_thal (v : Bool) :
    ["pratna", "pūrva", "viśva", "ima"].map (fun x => compared (.lexical x) (some .plain) v) =
      (if v then [["pratnathā"], ["pūrvathā"], ["viśvathā"], ["imathā"]]
       else [[], [], [], []]) := by
  cases v <;> decide

/-! ## 5.3.112–118

The inputs distinguish the sense of a collective name from the name itself.
For 112 we compare the analyzed first member of the name with the leader's
name. The two strings supplied for the compound are already in combining form.
For 113 a cphañ derivative is given as a completed stem. For 118 the prior
aṇ operation is computed from the original stem, with its purpose retained.
The Kāśikā takes the brāhmaṇa exclusion in 114 by denotation and the rājanya
exclusion by the word itself. The saṅgha and livelihood conditions extend
through 117. The special names in 115–117 precede the regional fallback.

For the six Trigarta names we use the readings in the
[teaching commentary to 5.3.116](https://ashtadhyayi.com/sutraani/5/3/116)
with brahmagupta and jānaki. Other transmitted spellings are omitted.
-/

inductive AnSense where
  | gotra | time | deity
  deriving DecidableEq

inductive History where
  | bare (x : String)
  | cphaNy (derived : String)
  | aN (original : String) (sense : AnSense)

structure SocialFacts where
  collective : Bool
  livesByArms : Bool
  inVahika : Bool
  brahmana : Bool

inductive Subject where
  | puga (first rest leader : String)
  | vrata (x : String)
  | prior (h : History)
  | people (x : String) (s : SocialFacts)

def Subject.stem : Subject → String
  | .puga first rest _ => first ++ rest
  | .vrata x | .people x _ | .prior (.bare x) | .prior (.cphaNy x) => x
  | .prior (.aN x _) => derive x .aN

def trigartaSix : List String :=
  ["kauṇḍoparatha", "dāṇḍaki", "krauṣṭaki", "jālamāni", "brahmagupta", "jānaki"]

def armed (x : String) (s : SocialFacts) : List Grant :=
  if s.collective && s.livesByArms then
    if x = "vṛka" then [⟨115, .TeNyaN⟩]
    else if x ∈ ["dāmani", "aulapi"] ∨ x ∈ trigartaSix then [⟨116, .cha⟩]
    else if x ∈ ["parśu", "asura"] then [⟨117, .aN⟩]
    else if x ∈ ["yaudheya", "śaukreya"] then [⟨117, .aNy⟩]
    else if s.inVahika = true ∧ s.brahmana = false ∧ x ≠ "rājanya" then [⟨114, .nyaT⟩]
    else []
  else []

def abhijitSeries : List String :=
  ["abhijit", "vidabhṛt", "śālāvat", "śikhāvat", "śamīvat", "ūrṇāvat", "śrumat"]

def own (subj : Subject) (feminine : Bool) : List Grant :=
  match subj with
  | .puga first _ leader => if first = leader then [] else [⟨112, .nya⟩]
  | .vrata _ | .prior (.cphaNy _) => if feminine then [] else [⟨113, .nya⟩]
  | .people x s => armed x s
  | .prior (.aN x .gotra) => if x ∈ abhijitSeries then [⟨118, .yaNy⟩] else []
  | .prior _ => []

def ownStems (subj : Subject) (feminine : Bool := false) : List String :=
  render subj.stem (own subj feminine)

-- coverage: 5.3.112 | puga_leader | Ñya on a pūga name depends on the first member differing from the leader's name.
theorem puga_leader (first rest leader : String) (f : Bool) :
    own (.puga first rest leader) f = [⟨112, .nya⟩] ↔ first ≠ leader := by
  by_cases h : first = leader <;> simp [own, h]

theorem puga_examples :
    ownStems (.puga "lohita" "dhvaja" "devadatta") = ["lauhitadhvajya"] ∧
    ownStems (.puga "devadatta" "ka" "devadatta") = [] := by decide

-- coverage: 5.3.113 | vrata_and_cphany | Both a vrāta and a cphañ derivative license ñya exactly outside feminine use.
theorem vrata_and_cphany (x y : String) (f : Bool) :
    (own (.vrata x) f = [⟨113, .nya⟩] ↔ f = false) ∧
    (own (.prior (.cphaNy y)) f = [⟨113, .nya⟩] ↔ f = false) ∧
    own (.prior (.bare y)) f = [] := by
  cases f <;> simp [own]

theorem vrata_examples :
    ownStems (.vrata "kapotapāka") = ["kāpotapākya"] ∧
    ownStems (.prior (.cphaNy "kauñjāyana")) = ["kauñjāyanya"] ∧
    ownStems (.prior (.cphaNy "kauñjāyana")) true = [] := by decide

/-- Even the named exceptions in 115–117 require a collective living by arms. -/
theorem armed_requires_both (x : String) (s : SocialFacts) (h : armed x s ≠ []) :
    s.collective = true ∧ s.livesByArms = true := by
  unfold armed at h
  split at h
  · next hs => exact Bool.and_eq_true_iff.mp hs
  · contradiction

-- coverage: 5.3.114 | ksudraka_guards | The four social conditions for kṣudraka are independent of the preceding gender restriction.
theorem ksudraka_guards (s : SocialFacts) (f : Bool) :
    own (.people "kṣudraka" s) f = [⟨114, .nyaT⟩] ↔
      s.collective = true ∧ s.livesByArms = true ∧ s.inVahika = true ∧ s.brahmana = false := by
  change armed "kṣudraka" s = _ ↔ _
  cases s with
  | mk c a v b => cases c <;> cases a <;> cases v <;> cases b <;> decide

private def localGroup : SocialFacts := ⟨true, true, true, false⟩
private def distantGroup : SocialFacts := ⟨true, true, false, false⟩

theorem rajanya_excluded :
    armed "rājanya" localGroup = [] ∧
    ownStems (.people "kṣudraka" localGroup) = ["kṣaudrakya"] ∧
    own (.people "mālava" localGroup) true = [⟨114, .nyaT⟩] := by decide

-- coverage: 5.3.115 | vrka_distinction | The armed collective vṛka gets ṭeṇyaṇ even outside Vāhīka, unlike the animal reading.
theorem vrka_distinction :
    armed "vṛka" localGroup = [⟨115, .TeNyaN⟩] ∧
    ownStems (.people "vṛka" distantGroup) = ["vārkeṇya"] ∧
    armed "vṛka" ⟨false, false, false, false⟩ = [] := by decide

-- coverage: 5.3.116 | damani_and_six | Two dāmanyādi names and six Trigarta names yield -īya for armed collectives.
theorem damani_and_six :
    (["dāmani", "aulapi"] ++ trigartaSix).map (fun x => ownStems (.people x distantGroup)) =
      [["dāmanīya"], ["aulapīya"], ["kauṇḍoparathīya"], ["dāṇḍakīya"],
       ["krauṣṭakīya"], ["jālamānīya"], ["brahmaguptīya"], ["jānakīya"]] ∧
    armed "dāmani" ⟨true, false, true, false⟩ = [] := by decide

-- coverage: 5.3.117 | parsu_yaudheya | The ordered pair of sampled gaṇas takes aṇ and añ respectively, with distinct markers.
theorem parsu_yaudheya :
    ["parśu", "asura", "yaudheya", "śaukreya"].map (fun x => armed x distantGroup) =
      [[⟨117, .aN⟩], [⟨117, .aN⟩], [⟨117, .aNy⟩], [⟨117, .aNy⟩]] ∧
    ownStems (.people "parśu" distantGroup) = ["pārśava"] ∧
    ownStems (.people "yaudheya" distantGroup) = ["yaudheya"] ∧
    armed "parśu" ⟨false, true, true, false⟩ = [] := by decide

-- coverage: 5.3.118 | gotra_an_only | Yañ follows aṇ with gotra meaning on the seven named bases, excluding time and deity readings.
theorem gotra_an_only (x : String) (r : AnSense) (f : Bool) :
    own (.prior (.aN x r)) f = [⟨118, .yaNy⟩] ↔ x ∈ abhijitSeries ∧ r = .gotra := by
  by_cases h : x ∈ abhijitSeries <;> cases r <;> simp [own, h]

theorem abhijit_two_stages :
    derive "abhijit" .aN = "ābhijita" ∧
    abhijitSeries.map (fun x => ownStems (.prior (.aN x .gotra))) =
      [["ābhijitya"], ["vaidabhṛtya"], ["śālāvatya"], ["śaikhāvatya"],
       ["śāmīvatya"], ["aurṇāvatya"], ["śraumatya"]] ∧
    ownStems (.prior (.aN "abhijit" .time)) = [] ∧
    ownStems (.prior (.aN "abhijit" .deity)) = [] := by decide

/-! ## 5.3.119

The designation depends on the affix's origin. In particular, cha and aṇ
occur on both sides of the boundary.
-/

private theorem all_branches {p : Prop} [Decidable p] {xs ys : List Grant}
    {test : Grant → Bool} (hx : xs.all test = true) (hy : ys.all test = true) :
    (if p then xs else ys).all test = true := by
  split <;> assumption

private theorem likeness_outside (b : Basis) (o : Option Iva) (v : Bool) :
    (likeness b o v).all (fun g => !g.tadraja) = true := by
  cases o with
  | none => cases b <;> rfl
  | some k =>
    cases b with
    | compound l r s => cases s <;> rfl
    | lexical x =>
      simp only [likeness]
      unfold lexical
      repeat' refine all_branches ?_ ?_
      all_goals rfl

private theorem own_inside (s : Subject) (f : Bool) :
    (own s f).all Grant.tadraja = true := by
  cases s with
  | puga | vrata => simp only [own]; split <;> rfl
  | prior h =>
    cases h with
    | bare => rfl
    | cphaNy => simp only [own]; split <;> rfl
    | aN x r =>
      cases r <;> simp only [own]
      all_goals first | rfl | (split <;> rfl)
  | people x s =>
    simp only [own]
    unfold armed
    repeat' refine all_branches ?_ ?_
    all_goals rfl

-- coverage: 5.3.119 | tadraja_partition | Every licensed own-sense affix in this model has the designation and every likeness operation lacks it.
theorem tadraja_partition :
    (∀ b o v g, g ∈ likeness b o v → g.tadraja = false) ∧
    (∀ s f g, g ∈ own s f → g.tadraja = true) := by
  constructor
  · intro b o v g h
    simpa using (List.all_eq_true.mp (likeness_outside b o v)) g h
  · intro s f g h
    exact (List.all_eq_true.mp (own_inside s f)) g h

theorem cha_provenance :
    (lexical "kuśāgra" .plain false).map Grant.affix =
      (armed "dāmani" localGroup).map Grant.affix ∧
    (lexical "kuśāgra" .plain false).map Grant.tadraja = [false] ∧
    (armed "dāmani" localGroup).map Grant.tadraja = [true] := by decide

end Panini.Batch.B114
