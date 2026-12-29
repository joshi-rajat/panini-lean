import Std

/-!
# Local derivations for 4.1.131–150

The input is a segmented nominal base and an intended reading. Assume the
taddhita construction has been chosen. Ordinary requests are for apatya,
with the appropriate yuvan reading already supplied for descent from a
gotra. The Kāśikā reading of sapatna at 4.1.145 is a separate request.
The outputs retain the affix identity alongside a derived uninflected
IAST stem. Order within a list is for testing only. An empty list means
that the fragment supplies no derivation.

References
* Pāṇini, 4.1.131–150, in the pinned ashtadhyayi-com text
  https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
* Kāśikāvṛtti and Nyāsa ad loc., including the contrastive examples
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.131.htm
  through https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.150.htm
* Vaiyākaraṇa-siddhānta-kaumudī 1137–1174, especially the different
  readings of 4.1.145 and 4.1.150 and forms with and without vṛddhi
  https://www.premabase.com/siddhanta-kaumudi/p27/textbook/index.html
* For -srīya spelling see Kāśikā and Vasu at
  https://ashtadhyayi.com/sutraani/4/1/132

Only the examples and classes specified below are modelled. The semantic
features are inputs, never inferred from spelling. Lexical lists are
samples. The renderer combines the effects relevant here of 7.1.2,
7.2.117–118, 7.3.50, 6.4.147–148 and 6.1.77. It abstracts from intermediate
steps, including the adjustments leading to gārg- at 4.1.147. There is
no accent, optional -strīya spelling, inflection, external sandhi or
resolution of competition with rules outside the stated alternatives.
-/

namespace Panini.Batch.B070

/-- ASCII names use nj for ñ, n for ṇ, dh for ḍh and th for ṭh.
For example, dhanj is ḍhañ while dhak is ḍhak. -/
inductive Affix where
  | dhrak | dhak | chan | dhanj | yat | gha | kha | dhakanj | anj | khanj
  | cha | vyat | vyan | thak | na | phinj
  | an | inj | phak
  deriving DecidableEq, Repr

/-- Realized after marker removal and local substitutions. -/
def Affix.sound : Affix → String
  | .dhrak => "era"
  | .dhak | .dhanj => "eya"
  | .chan | .cha => "īya"
  | .yat => "ya"
  | .gha => "iya"
  | .kha | .khanj => "īna"
  | .dhakanj => "eyaka"
  | .anj | .na | .an => "a"
  | .vyat | .vyan => "vya"
  | .thak => "ika"
  | .phinj => "āyani"
  | .inj => "i"
  | .phak => "āyana"

/-- Within this inventory, the affixes marked with ṇ, ñ or k
trigger initial vṛddhi. The t of vyat and the n of vyan do not. -/
def Affix.raises : Affix → Bool
  | .yat | .gha | .kha | .cha | .vyat | .vyan => false
  | _ => true

/-- Only the first syllable nucleus is changed. Initial ai and au
already represent vṛddhi diphthongs in the IAST inputs. -/
def raiseFirst : List Char → List Char
  | [] => []
  | 'a' :: 'i' :: cs => 'a' :: 'i' :: cs
  | 'a' :: 'u' :: cs => 'a' :: 'u' :: cs
  | 'a' :: cs | 'ā' :: cs => 'ā' :: cs
  | 'i' :: cs | 'ī' :: cs | 'e' :: cs => 'a' :: 'i' :: cs
  | 'u' :: cs | 'ū' :: cs | 'o' :: cs => 'a' :: 'u' :: cs
  | 'ṛ' :: cs => 'ā' :: 'r' :: cs
  | c :: cs => c :: raiseFirst cs

def isAunt (w : String) : Bool :=
  w == "pitṛṣvasṛ" || w == "mātṛṣvasṛ"

/-- 4.1.133–134 operate before the remaining boundary changes.
In particular they do not delete ṛ in the chaṇ branch. -/
def auntLopa (w : String) (a : Affix) : String :=
  if isAunt w && a == .dhak then String.mk w.toList.dropLast else w

/-- The boundary operation is used only on licensed pairs below.
With vyat or vyan the final ṛ of bhrātṛ survives intact. -/
def boundary (w : String) (a : Affix) : String :=
  match w.toList.getLast? with
  | some 'a' | some 'ā' | some 'i' | some 'ī' => String.mk w.toList.dropLast
  | some 'u' | some 'ū' => if a = .dhanj then String.mk w.toList.dropLast else w
  | some 'ṛ' => if a = .cha ∨ a = .chan then String.mk w.toList.dropLast ++ "r" else w
  | _ => w

def render (w : String) (a : Affix) : String :=
  let stem := boundary (auntLopa w a) a
  let graded := if a.raises then String.mk (raiseFirst stem.toList) else stem
  graded ++ a.sound

/-- The distinction is structural. The preposed affix bahuc and the
first member of a compound can both contribute the string "bahu". -/
inductive Left where
  | bare | bahuc | member (text : String)
  deriving DecidableEq, Repr

def Left.text : Left → String
  | .bare => ""
  | .bahuc => "bahu"
  | .member s => s

def Left.hasPada : Left → Bool
  | .member _ => true
  | _ => false

/-- In member inputs the left text is already sandhied to the
right-hand member kula. No further phonology of the first member. -/
def kulaChoices (l : Left) : List Affix :=
  .kha :: (if !l.hasPada then [.yat, .dhakanj]
           else if l.text = "mahā" then [.anj, .khanj]
           else if l.text = "duṣ" then [.dhak]
           else [])

inductive Pairing where
  | both | inOrder
  deriving DecidableEq, Repr

/-- 4.1.150. The Kāśikā allows each of the two affixes after each
base. The ordered reading, reported in SK 1174, pairs them in sequence. -/
def pairChoices (w : String) (mode : Pairing) : List Affix :=
  let words := ["phāṇṭāhṛti", "mimata"]
  let endings : List Affix := [.na, .phinj]
  match mode with
  | .both => if w ∈ words then endings else []
  | .inOrder => (words.zip endings).filterMap fun (s, a) =>
      if s = w then some a else none

inductive Meaning where
  | descent | enemy | other
  deriving DecidableEq, Repr

structure Context where
  meaning : Meaning := .descent
  ksudra : Bool := false
  quadruped : Bool := false
  jati : Bool := false
  contempt : Bool := false
  sauvira : Bool := false
  pairing : Pairing := .both
  deriving DecidableEq, Repr

/-- Gotra and gender are independent. Kārikā and Aupagava are the
Kāśikā's controls for this distinction at 4.1.147. -/
structure Profile where
  feminine : Bool := false
  gotra : Bool := false
  earlier : Option Affix := none
  deriving DecidableEq, Repr

def profile : String → Profile
  | "gārgī" => { feminine := true, gotra := true }
  | "kārikā" => { feminine := true }
  | "aupagava" | "tārṇabindava" => { gotra := true, earlier := some .an }
  | "bhāgavitti" | "phāṇṭāhṛti" => { gotra := true, earlier := some .inj }
  | "ākaśāpeya" => { gotra := true, earlier := some .dhak }
  | "yāmundāyani" | "taikāyani" => { gotra := true, earlier := some .phinj }
  | _ => {}

/-- Initial vowel test for the sampled vṛddha stems. -/
def vrddha (w : String) : Bool :=
  match w.toList.dropWhile (fun c => !("aāiīuūṛeo".toList.contains c)) with
  | 'ā' :: _ | 'a' :: 'i' :: _ | 'a' :: 'u' :: _ => true
  | _ => false

/-- A few fallbacks needed to show what the exceptions do.
No luk analysis of aṇ after phiñ is attempted. -/
def ordinary (p : Profile) : List Affix :=
  if p.feminine then [.dhak]
  else match p.earlier with
    | some .inj => [.phak]
    | some .an | some .dhak => [.inj]
    | _ => []

/-- 4.1.147–150. The restriction to the three names in 148 and the
example Yāmundāyani in 149 avoids treating bahulam as unrestricted
optionality. The last rule is independent of contempt. -/
def lineage (w : String) (c : Context) : List Affix :=
  let p := profile w
  if w ∈ ["phāṇṭāhṛti", "mimata"] then
    if c.sauvira then pairChoices w c.pairing else [.phak]
  else if p.gotra && p.feminine && c.contempt then [.na, .thak]
  else if p.gotra && c.sauvira && c.contempt && vrddha w then
    if p.earlier = some .phinj ∧ w = "yāmundāyani" then [.cha, .thak]
    else if w ∈ ["bhāgavitti", "tārṇabindava", "ākaśāpeya"] then
      .thak :: ordinary p
    else ordinary p
  else ordinary p

/-- 4.1.135 is semantic, 136 extends the same affix by lexical
membership. Gṛṣṭi can meet either or both tests. -/
def takesDhanj (w : String) (quadruped : Bool) : Bool :=
  (quadruped && ["kamaṇḍalu", "jambu", "gṛṣṭi"].contains w) ||
    ["gṛṣṭi", "hṛṣṭi", "hali", "bali"].contains w

/-- Named examples only. Kṣudrā is the source's contextual designation.
Jāti follows the vārttika on 137 and its continuation under 138. -/
def simpleDescent (w : String) (c : Context) : List Affix :=
  if w ∈ ["kāṇā", "dāsī"] then
    if c.ksudra then [.dhrak, .dhak] else [.dhak]
  else if isAunt w then [.chan, .dhak]
  else if takesDhanj w c.quadruped then [.dhanj]
  else if w = "rājan" then if c.jati then [.yat] else [.an]
  else if w = "śvaśura" then [.yat]
  else if w = "kṣatra" then if c.jati then [.gha] else [.inj]
  else if w = "svasṛ" then [.cha]
  else if w = "bhrātṛ" then [.vyat, .cha]
  else if w ∈ ["revatī", "aśvapālī", "dvārapālī"] then [.thak]
  else lineage w c

/-- Only kula has preposed matter in this fragment. -/
def choices (w : String) (c : Context) (l : Left := .bare) : List Affix :=
  match c.meaning with
  | .descent =>
    if w = "kula" then kulaChoices l
    else if l = .bare then simpleDescent w c else []
  | .enemy => if w = "bhrātṛ" ∧ l = .bare then [.vyan] else []
  | .other => []

def forms (w : String) (c : Context := {}) (l : Left := .bare) :
    List (Affix × String) :=
  (choices w c l).map fun a => (a, render (l.text ++ w) a)

/-- Every reported form comes from a licensed choice, and every
choice produces a report retaining the original affix. -/
theorem forms_iff (w : String) (c : Context) (l : Left) (a : Affix) (s : String) :
    (a, s) ∈ forms w c l ↔ a ∈ choices w c l ∧ render (l.text ++ w) a = s := by
  simp only [forms, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨b, hb, rfl, hs⟩
    exact ⟨hb, hs⟩
  · rintro ⟨ha, hs⟩
    exact ⟨a, ha, rfl, hs⟩

theorem out_of_scope (w : String) (c : Context) (l : Left) :
    forms w {c with meaning := .other} l = [] := rfl

-- coverage: 4.1.131 | optionalDhrak | Kāṇā and dāsī retain ḍhak alongside optional ḍhrak in the marked sense.
theorem optionalDhrak :
    forms "kāṇā" {ksudra := true} = [(.dhrak, "kāṇera"), (.dhak, "kāṇeya")] ∧
    forms "dāsī" {ksudra := true} = [(.dhrak, "dāsera"), (.dhak, "dāseya")] ∧
    forms "dāsī" {} = [(.dhak, "dāseya")] := by decide

-- coverage: 4.1.132 | paternalAunt | Chaṇ on pitṛṣvasṛ gives initial vṛddhi and final ṛ to r before īya.
theorem paternalAunt :
    forms "pitṛṣvasṛ" = [(.chan, "paitṛṣvasrīya"), (.dhak, "paitṛṣvaseya")] := by
  decide

-- coverage: 4.1.133 | auntLopa_iff | Deletion changes exactly the two aunt stems before ḍhak, including the extension in 134.
theorem auntLopa_iff (w : String) (a : Affix) :
    auntLopa w a ≠ w ↔ (w = "pitṛṣvasṛ" ∨ w = "mātṛṣvasṛ") ∧ a = .dhak := by
  unfold auntLopa
  split
  next h =>
    simp [isAunt] at h
    obtain ⟨hw, ha⟩ := h
    rcases hw with rfl | rfl <;> subst a <;> decide
  next h =>
    simp [isAunt] at h
    simpa using h

-- coverage: 4.1.134 | maternalAunt | Mātṛṣvasṛ inherits both chaṇ and ḍhak with final deletion.
theorem maternalAunt :
    forms "mātṛṣvasṛ" = [(.chan, "mātṛṣvasrīya"), (.dhak, "mātṛṣvaseya")] ∧
    choices "mātṛṣvasṛ" {} = choices "pitṛṣvasṛ" {} := by decide

-- coverage: 4.1.135 | quadrupedReading | Kamaṇḍalu and jambu in the species reading undergo ḍhañ and final u loss.
theorem quadrupedReading :
    forms "kamaṇḍalu" {quadruped := true} = [(.dhanj, "kāmaṇḍaleya")] ∧
    forms "jambu" {quadruped := true} = [(.dhanj, "jāmbeya")] ∧
    forms "kamaṇḍalu" {} = [] := by decide

-- coverage: 4.1.136 | grstiOverlap | Gṛṣṭi takes ḍhañ even outside the quadruped sense, with no duplicate on overlap.
theorem grstiOverlap (q : Bool) :
    forms "gṛṣṭi" {quadruped := q} = [(.dhanj, "gārṣṭeya")] ∧
    forms "hṛṣṭi" {quadruped := q} = [(.dhanj, "hārṣṭeya")] := by
  cases q <;> decide

-- coverage: 4.1.137 | rajanAndInLaw | Jāti constrains rājan's yat versus aṇ, while śvaśura independently takes yat.
theorem rajanAndInLaw (j : Bool) :
    forms "rājan" {jati := j} = (if j then [(.yat, "rājanya")] else [(.an, "rājana")]) ∧
    forms "śvaśura" {jati := j} = [(.yat, "śvaśurya")] := by
  cases j <;> decide

-- coverage: 4.1.138 | ksatraContrast | Kṣatra gives gha in the jāti reading and the sampled iñ fallback otherwise.
theorem ksatraContrast :
    forms "kṣatra" {jati := true} = [(.gha, "kṣatriya")] ∧
    forms "kṣatra" {} = [(.inj, "kṣātri")] := by decide

-- coverage: 4.1.139 | kulaAlwaysKha | Bare, bahuc-prefixed and all segmented kula-final compounds retain the kha derivation.
theorem kulaAlwaysKha (l : Left) :
    (Affix.kha, l.text ++ "kulīna") ∈ forms "kula" {} l := by
  rw [forms_iff]
  constructor
  · simp [choices, kulaChoices]
  · simp [render, boundary, auntLopa, Affix.raises, Affix.sound, List.getLast?_append]
    apply String.ext
    change (l.text.data ++ ['k', 'u', 'l']) ++ ['ī', 'n', 'a'] =
      l.text.data ++ ['k', 'u', 'l', 'ī', 'n', 'a']
    rw [List.append_assoc]
    rfl

-- coverage: 4.1.140 | noFirstMember | Yat and ḍhakañ are both available exactly without a compound first member.
theorem noFirstMember (l : Left) :
    (.yat ∈ kulaChoices l ↔ l.hasPada = false) ∧
    (.dhakanj ∈ kulaChoices l ↔ l.hasPada = false) := by
  cases l with
  | bare | bahuc => decide
  | member s =>
    simp [kulaChoices, Left.hasPada, Left.text]
    split <;> simp

theorem bahucContrast :
    forms "kula" = [(.kha, "kulīna"), (.yat, "kulya"), (.dhakanj, "kauleyaka")] ∧
    forms "kula" {} .bahuc =
      [(.kha, "bahukulīna"), (.yat, "bahukulya"), (.dhakanj, "bāhukuleyaka")] ∧
    forms "kula" {} (.member "bahu") = [(.kha, "bahukulīna")] ∧
    forms "kula" {} (.member "āḍhya") = [(.kha, "āḍhyakulīna")] := by decide

-- coverage: 4.1.141 | mahaOptions | In mahākula, añ and khañ raise the first vowel, retained kha does not.
theorem mahaOptions :
    forms "kula" {} (.member "mahā") =
      [(.kha, "mahākulīna"), (.anj, "māhākula"), (.khanj, "māhākulīna")] := by decide

-- coverage: 4.1.142 | dusOptions | Duṣkula offers ḍhak alongside kha, with distinct initial grades.
theorem dusOptions :
    forms "kula" {} (.member "duṣ") = [(.kha, "duṣkulīna"), (.dhak, "dauṣkuleya")] := by
  decide

-- coverage: 4.1.143 | bareSister | Svasṛ gives cha with ṛ to r and no initial vṛddhi, unlike the aunt stems.
theorem bareSister :
    forms "svasṛ" = [(.cha, "svasrīya")] ∧
    auntLopa "svasṛ" .dhak = "svasṛ" := by decide

-- coverage: 4.1.144 | brotherDescent | Bhrātṛ in the descent reading preserves ṛ before vyat and changes it before cha.
theorem brotherDescent :
    forms "bhrātṛ" = [(.vyat, "bhrātṛvya"), (.cha, "bhrātrīya")] := by decide

-- coverage: 4.1.145 | enemyContrast | Kāśikā's enemy reading selects vyan only on bare bhrātṛ, homophonous here with vyat.
theorem enemyContrast (w : String) (l : Left) :
    (forms w {meaning := .enemy} l = [(.vyan, "bhrātṛvya")] ↔
      w = "bhrātṛ" ∧ l = .bare) ∧
    render "bhrātṛ" .vyan = render "bhrātṛ" .vyat := by
  constructor
  · by_cases h : w = "bhrātṛ" ∧ l = .bare
    · rcases h with ⟨rfl, rfl⟩
      decide
    · simp [forms, choices, h]
  · decide

-- coverage: 4.1.146 | revatiGroup | Three ī-final revatyādi examples take ṭhak with vṛddhi and -ika.
theorem revatiGroup :
    forms "revatī" = [(.thak, "raivatika")] ∧
    forms "aśvapālī" = [(.thak, "āśvapālika")] ∧
    forms "dvārapālī" = [(.thak, "dvārapālika")] := by decide

-- coverage: 4.1.147 | gotraWoman | Gārgī shows ṇa and ṭhak only in contempt, with gender and gotra controls.
theorem gotraWoman :
    forms "gārgī" {contempt := true} = [(.na, "gārga"), (.thak, "gārgika")] ∧
    forms "gārgī" {} = [(.dhak, "gārgeya")] ∧
    forms "kārikā" {contempt := true} = [(.dhak, "kārikeya")] ∧
    forms "aupagava" {contempt := true} = [(.inj, "aupagavi")] := by decide

-- coverage: 4.1.148 | bhagavittiOptions | For Bhāgavitti both Sauvīra and contempt are needed to add ṭhak to phak.
theorem bhagavittiOptions (s k : Bool) :
    forms "bhāgavitti" {sauvira := s, contempt := k} =
      (if s && k then [(.thak, "bhāgavittika"), (.phak, "bhāgavittāyana")]
       else [(.phak, "bhāgavittāyana")]) := by
  cases s <;> cases k <;> decide

theorem otherVrddhaExamples :
    forms "tārṇabindava" {sauvira := true, contempt := true} =
      [(.thak, "tārṇabindavika"), (.inj, "tārṇabindavi")] ∧
    forms "ākaśāpeya" {sauvira := true, contempt := true} =
      [(.thak, "ākaśāpeyika"), (.inj, "ākaśāpeyi")] := by decide

-- coverage: 4.1.149 | yamundayaniOptions | On Yāmundāyani, both conditions are required for cha and ṭhak after phiñ.
theorem yamundayaniOptions (s k : Bool) :
    forms "yāmundāyani" {sauvira := s, contempt := k} =
      (if s && k then [(.cha, "yāmundāyanīya"), (.thak, "yāmundāyanika")]
       else []) := by
  cases s <;> cases k <;> decide

-- coverage: 4.1.150 | sauviraPair | Both pairings are computed on the two Sauvīra examples independently of contempt.
theorem sauviraPair (k : Bool) :
    forms "phāṇṭāhṛti" {sauvira := true, contempt := k} =
      [(.na, "phāṇṭāhṛta"), (.phinj, "phāṇṭāhṛtāyani")] ∧
    forms "mimata" {sauvira := true, contempt := k} =
      [(.na, "maimata"), (.phinj, "maimatāyani")] ∧
    forms "phāṇṭāhṛti" {sauvira := true, contempt := k, pairing := .inOrder} =
      [(.na, "phāṇṭāhṛta")] ∧
    forms "mimata" {sauvira := true, contempt := k, pairing := .inOrder} =
      [(.phinj, "maimatāyani")] ∧
    forms "phāṇṭāhṛti" {contempt := k} = [(.phak, "phāṇṭāhṛtāyana")] ∧
    forms "mimata" {contempt := k} = [(.phak, "maimatāyana")] := by
  cases k <;> decide

end Panini.Batch.B070
