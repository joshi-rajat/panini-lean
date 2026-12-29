import Std

/-!
# Local taddhita derivations across the boundary of 5.1 and 5.2

Inputs are analysed readings, cases and lower-case precomposed IAST
lexemes. The outputs record the technical suffix and the resulting
unaccented stem together. An empty list means this fragment offers
nothing. No inference about all other rules follows. We model neither
the option of keeping the paraphrase nor general Sanskrit phonology.

Sources
* Kāśikāvṛtti and Nyāsa at
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.136.htm
  and the successive pages 5.2.1 through 5.2.19 in the same edition, starting at
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.1.htm
* Siddhāntakaumudī 1802–1820, especially the worked stems, at
  https://www.premabase.com/siddhanta-kaumudi/p38/textbook/index.html
* Sūtra numbering from the pinned ashtadhyayi-com text at
  https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

The grade, final adjustments and ṇatva test below only cover the
spellings needed by the admitted bases. No general rules outside this
batch are claimed. In particular, scanning IAST characters works here
because no relevant aspirate must be skipped to reach an earlier
trigger for ṇatva.
-/

namespace Panini.Batch.B102

/-- khaNy and dhak stand for khañ and ḍhak respectively. -/
inductive Affix where
  | tva | tal | kha | khaNy | dhak | yat | cha
  deriving DecidableEq, Repr

inductive Case where
  | gen | inst | acc | loc | other
  deriving DecidableEq, Repr

abbrev Results := List (Affix × String)

/-- Strengthen just the first vowel, including a long vowel already
at the target grade. The inputs for this operation are restricted. -/
def strengthen : List Char → List Char
  | [] => []
  | 'a' :: xs | 'ā' :: xs => 'ā' :: xs
  | 'i' :: xs | 'ī' :: xs | 'e' :: xs => 'a' :: 'i' :: xs
  | 'u' :: xs | 'ū' :: xs | 'o' :: xs => 'a' :: 'u' :: xs
  | x :: xs => x :: strengthen xs

/-- Inspect the exposed boundary in reverse. Keep -an in adhvan for
the two offered suffixes, in contrast to carman and karman. -/
def boundary (base : String) (a : Affix) : List Char :=
  let xs := if a = .khaNy ∨ a = .dhak then strengthen base.toList else base.toList
  if base = "adhvan" then xs
  else match xs.reverse with
    | 'n' :: 'a' :: cs =>
      if a = .tva ∨ a = .tal then cs.reverse ++ ['a'] else cs.reverse
    | 's' :: 'a' :: cs => cs.reverse
    | 'a' :: cs | 'ā' :: cs | 'i' :: cs => cs.reverse
    | 'u' :: cs => cs.reverse ++ ['a', 'v']
    | _ => xs

/-- Starting to the left of suffixal ī, skip locally transparent
sounds. A blocker ends the search immediately. -/
def retroflex : List Char → Bool
  | [] => false
  | 'r' :: _ | 'ṣ' :: _ => true
  | c :: cs => "aāiīuūeoyvhkgṅpmbṃ".toList.contains c && retroflex cs

def attach (base : String) (a : Affix) : String :=
  let cs := boundary base a
  String.mk cs ++ match a with
    | .tva => "tva"
    | .tal => "tā"
    | .kha | .khaNy => if retroflex cs.reverse then "īṇa" else "īna"
    | .dhak => "eya"
    | .yat => "ya"
    | .cha => "īya"

def realize (base : String) (choices : List Affix) : Results :=
  choices.map fun a => (a, attach base a)

/-- The record of suffix choice survives all spelling changes. -/
theorem provenance (base stem : String) (choices : List Affix) (a : Affix) :
    (a, stem) ∈ realize base choices ↔ a ∈ choices ∧ attach base a = stem := by
  simp only [realize, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, h, rfl, e⟩
    exact ⟨h, e⟩
  · rintro ⟨h, e⟩
    exact ⟨a, h, rfl, e⟩

theorem suffixes (base : String) (choices : List Affix) :
    (realize base choices).map Prod.fst = choices := by
  simp [realize, Function.comp_def]

/-- The two senses are bhāva and karman. The homonymous class name
is included as a control following the Kāśikā. -/
inductive Abstract where
  | nature | function | other
  deriving DecidableEq

def brahman (c : Case) (priest : Bool) (s : Abstract) : Results :=
  if c = .gen ∧ s ≠ .other then
    realize "brahman" (if priest then [.tva] else [.tva, .tal])
  else []

-- coverage: 5.1.136 | priest_override | Priest brahman in the genitive has only tva in the two abstract senses, unlike the class name.
theorem priest_override (s : Abstract) (hs : s ≠ .other) :
    brahman .gen true s = [(.tva, "brahmatva")] ∧
    brahman .gen false s = [(.tva, "brahmatva"), (.tal, "brahmatā")] := by
  cases s <;> first | contradiction | decide

/-! ## Fields named for their crops

A finite lexical sample. In 5.2.4 we use bhaṅga and āṇavīna as
in the Kaumudī. The options below operate on one and the same
genitive relation throughout. -/

def rice : List String := ["vrīhi", "śāli"]
def obligatoryYat : List String := ["yava", "yavaka", "ṣaṣṭika"]
def optionalYat : List String := ["tila", "māṣa", "umā", "bhaṅga", "aṇu"]
def crops : List String :=
  ["mudga", "kulattha", "kodrava"] ++ rice ++ obligatoryYat ++ optionalYat

def fieldChoices (crop : String) : List Affix :=
  if crop ∈ rice then [.dhak]
  else if crop ∈ obligatoryYat then [.yat]
  else if crop ∈ optionalYat then [.yat, .khaNy]
  else [.khaNy]

inductive Site where
  | growingField | granary | otherField
  deriving DecidableEq

def field (crop : String) (c : Case := .gen) (site : Site := .growingField) : Results :=
  if c = .gen ∧ site = .growingField ∧ crop ∈ crops then
    realize crop (fieldChoices crop)
  else []

theorem field_domain (b : String) (c : Case) (s : Site) :
    field b c s ≠ [] ↔ c = .gen ∧ s = .growingField ∧ b ∈ crops := by
  unfold field
  split
  · rename_i h
    refine iff_of_true ?_ h
    unfold fieldChoices
    split <;> (try split) <;> (try split) <;> simp [realize]
  · rename_i h
    simp [h]

-- coverage: 5.2.1 | ordinary_field | Genitive field names with khañ, excluding grass, generic dhānya and a granary.
theorem ordinary_field :
    field "mudga" = [(.khaNy, "maudgīna")] ∧
    field "kulattha" = [(.khaNy, "kaulatthīna")] ∧
    field "kodrava" = [(.khaNy, "kaudravīṇa")] ∧
    field "tṛṇa" = [] ∧ field "dhānya" = [] ∧
    field "mudga" .gen .granary = [] := by decide

-- coverage: 5.2.2 | rice_exception | Both named rice stems take ḍhak with first-vowel grade in place of khañ.
theorem rice_exception :
    field "vrīhi" = [(.dhak, "vraiheya")] ∧
    field "śāli" = [(.dhak, "śāleya")] ∧
    field "śāli" .acc = [] := by decide

-- coverage: 5.2.3 | yat_exception | Yat excludes the default for the three specified crop names.
theorem yat_exception :
    field "yava" = [(.yat, "yavya")] ∧
    field "yavaka" = [(.yat, "yavakya")] ∧
    field "ṣaṣṭika" = [(.yat, "ṣaṣṭikya")] := by decide

-- coverage: 5.2.4 | two_fields | Optional yat retains the khañ alternative on all five named bases.
theorem two_fields :
    field "tila" = [(.yat, "tilya"), (.khaNy, "tailīna")] ∧
    field "māṣa" = [(.yat, "māṣya"), (.khaNy, "māṣīṇa")] ∧
    field "umā" = [(.yat, "umya"), (.khaNy, "aumīna")] ∧
    field "bhaṅga" = [(.yat, "bhaṅgya"), (.khaNy, "bhāṅgīna")] ∧
    field "aṇu" = [(.yat, "aṇavya"), (.khaNy, "āṇavīna")] := by decide

/-- The earlier exceptions never mask one of the five options, and
no other crop receives both suffixes from this fragment. -/
theorem two_fields_iff (b : String) (c : Case) (s : Site) :
    (field b c s).length = 2 ↔ c = .gen ∧ s = .growingField ∧ b ∈ optionalYat := by
  by_cases h : b ∈ optionalYat
  · have hb : b ∈ crops := by
      rw [crops, List.mem_append]
      exact Or.inr h
    have choices : fieldChoices b = [.yat, .khaNy] := by
      simp only [optionalYat, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;> decide
    unfold field
    split
    · rename_i hc
      exact iff_of_true (by rw [choices]; rfl) ⟨hc.1, hc.2.1, h⟩
    · rename_i hn
      exact iff_of_false (by decide) (fun e => hn ⟨e.1, e.2.1, hb⟩)
  · refine iff_of_false ?_ (fun e => h e.2.2)
    unfold field
    split
    · simp only [realize, List.length_map]
      unfold fieldChoices
      split <;> (try split) <;> simp [h]
    · decide

/-! ## Relations governing compounds in 5.2.5–11

Two strings record the analysed members, using an empty first member
for a simplex. The special shapes below are local to this operation.
The inputs for 5.2.6 distinguish sama from the preverb sam. For
5.2.9 we follow the short initial a of ayānaya in the Kāśikā.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.9.htm
-/

inductive Role where
  | bound | eats | toBeLed
  deriving DecidableEq, Repr

inductive Relation where
  | made (wholeProduct : Bool)
  | reflects | pervades | reaches | paired (role : Role)
  | experiences | willGo
  deriving DecidableEq, Repr

def governs : Relation → Case
  | .made _ => .inst
  | .reflects => .gen
  | _ => .acc

/-- Pair the two lists in order. No cross-product of their meanings. -/
def pairedBases : List ((String × String) × Role) :=
  [("anu", "pada"), ("sarva", "anna"), ("", "ayānaya")].zip
    [.bound, .eats, .toBeLed]

def accepts (x y : String) : Relation → Bool
  | .made whole => whole && x == "sarva" && y == "carman"
  | .reflects => (x == "yathā" || x == "sama") && y == "mukha"
  | .pervades => x == "sarva" && ["pathin", "aṅga", "karman", "patra", "pātra"].contains y
  | .reaches => x == "ā" && y == "prapada"
  | .paired r => decide (((x, y), r) ∈ pairedBases)
  | .experiences =>
    [("para", "avara"), ("para", "paratara"), ("putra", "pautra")].contains (x, y)
  | .willGo =>
    [("avāra", "pāra"), ("pāra", "avāra"), ("", "avāra"), ("", "pāra"),
     ("", "atyanta"), ("anu", "kāma")].contains (x, y)

/-- Includes the local exceptional shapes of 5.2.10, the pathin
compound form and the two joins with a + a after sarva. -/
def joined : String → String → String
  | "sama", "mukha" => "saṃmukha"
  | "sarva", "pathin" => "sarvapatha"
  | "sarva", "aṅga" => "sarvāṅga"
  | "sarva", "anna" => "sarvānna"
  | "para", "avara" => "parovara"
  | "para", "paratara" => "parampara"
  | "pāra", "avāra" => "pārāvāra"
  | x, y => x ++ y

def phrase (c : Case) (r : Relation) (x y : String) : Results :=
  if c = governs r ∧ accepts x y r then
    realize (joined x y) (if r = .made true then [.kha, .khaNy] else [.kha])
  else []

theorem phrase_domain (c : Case) (r : Relation) (x y : String) :
    phrase c r x y ≠ [] ↔ c = governs r ∧ accepts x y r = true := by
  unfold phrase
  split
  · rename_i h
    refine iff_of_true ?_ h
    split <;> simp [realize]
  · rename_i h
    simp [h]

-- coverage: 5.2.5 | leather_scope | Whole product made with leather takes two suffixes, distinguished by grade, with instrumental force.
theorem leather_scope :
    phrase .inst (.made true) "sarva" "carman" =
      [(.kha, "sarvacarmīṇa"), (.khaNy, "sārvacarmīṇa")] ∧
    phrase .inst (.made false) "sarva" "carman" = [] ∧
    phrase .gen (.made true) "sarva" "carman" = [] := by decide

-- coverage: 5.2.6 | mirror | Genitive image and whole-face readings yield kha, excluding the sam prefix reading.
theorem mirror :
    phrase .gen .reflects "yathā" "mukha" = [(.kha, "yathāmukhīna")] ∧
    phrase .gen .reflects "sama" "mukha" = [(.kha, "saṃmukhīna")] ∧
    phrase .gen .reflects "sam" "mukha" = [] ∧
    phrase .acc .reflects "sama" "mukha" = [] := by decide

-- coverage: 5.2.7 | pervasion_iff | All and only sarva plus the five specified finals in this two-member accusative analysis.
theorem pervasion_iff (c : Case) (x y : String) :
    phrase c .pervades x y ≠ [] ↔
      c = .acc ∧ x = "sarva" ∧ y ∈ ["pathin", "aṅga", "karman", "patra", "pātra"] := by
  rw [phrase_domain]
  simp only [governs, accepts, Bool.and_eq_true, beq_iff_eq, List.contains_iff]

theorem pervasion_forms :
    phrase .acc .pervades "sarva" "pathin" = [(.kha, "sarvapathīna")] ∧
    phrase .acc .pervades "sarva" "aṅga" = [(.kha, "sarvāṅgīṇa")] ∧
    phrase .acc .pervades "sarva" "karman" = [(.kha, "sarvakarmīṇa")] ∧
    phrase .acc .pervades "sarva" "patra" = [(.kha, "sarvapatrīṇa")] ∧
    phrase .acc .pervades "sarva" "pātra" = [(.kha, "sarvapātrīṇa")] := by decide

-- coverage: 5.2.8 | forefoot_limit | The ā limit plus prapada takes kha with accusative reaching, excluding anu and pervasion.
theorem forefoot_limit :
    phrase .acc .reaches "ā" "prapada" = [(.kha, "āprapadīna")] ∧
    phrase .acc .reaches "anu" "prapada" = [] ∧
    phrase .acc .pervades "ā" "prapada" = [] := by decide

-- coverage: 5.2.9 | aligned_roles | Ordered pairing of the three bases and readings prevents all cross-pairings.
theorem aligned_roles (c : Case) (r : Role) (x y : String) :
    phrase c (.paired r) x y ≠ [] ↔ c = .acc ∧
      (((x = "anu" ∧ y = "pada") ∧ r = .bound) ∨
       ((x = "sarva" ∧ y = "anna") ∧ r = .eats) ∨
       ((x = "" ∧ y = "ayānaya") ∧ r = .toBeLed)) := by
  rw [phrase_domain]
  simp [governs, accepts, pairedBases, List.zip, List.zipWith]

theorem paired_forms :
    phrase .acc (.paired .bound) "anu" "pada" = [(.kha, "anupadīna")] ∧
    phrase .acc (.paired .eats) "sarva" "anna" = [(.kha, "sarvānnīna")] ∧
    phrase .acc (.paired .toBeLed) "" "ayānaya" = [(.kha, "ayānayīna")] := by decide

-- coverage: 5.2.10 | experiencing | Two exceptional bases and the ordinary putra-pautra compound before kha in the experiencing sense.
theorem experiencing :
    phrase .acc .experiences "para" "avara" = [(.kha, "parovarīṇa")] ∧
    phrase .acc .experiences "para" "paratara" = [(.kha, "paramparīṇa")] ∧
    phrase .acc .experiences "putra" "pautra" = [(.kha, "putrapautrīṇa")] ∧
    phrase .acc .willGo "para" "avara" = [] := by decide

-- coverage: 5.2.11 | future_motion | Future motion with the two shore orders, individual shores, atyanta and anukāma.
theorem future_motion :
    phrase .acc .willGo "avāra" "pāra" = [(.kha, "avārapārīṇa")] ∧
    phrase .acc .willGo "pāra" "avāra" = [(.kha, "pārāvārīṇa")] ∧
    phrase .acc .willGo "" "avāra" = [(.kha, "avārīṇa")] ∧
    phrase .acc .willGo "" "pāra" = [(.kha, "pārīṇa")] ∧
    phrase .acc .willGo "" "atyanta" = [(.kha, "atyantīna")] ∧
    phrase .acc .willGo "anu" "kāma" = [(.kha, "anukāmīna")] ∧
    phrase .gen .willGo "anu" "kāma" = [] := by decide

/-! ## Birth and work

For 5.2.12 use the locative, delivery analysis of the Kaumudī, also
reported by the Kāśikā alongside an accusative gestation analysis.
The first member retains the nasal of its ending after loss of y,
and the second loses its ending. For 5.2.13 we continue vijāyate,
excluding the alternative extension to imminent events generally.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.12.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.13.htm
-/

inductive TimePhrase where
  | repeated (c : Case) (unit : String) (copies : Nat)
  | eitherDay (first second : String)
  deriving Repr

/-- Pre-feminine stem in the calving construction. -/
def calving (near : Bool) : TimePhrase → Results
  | .repeated c u n =>
    if c = .loc ∧ u = "samā" ∧ n = 2 then realize (u ++ "ṃ" ++ u) [.kha] else []
  | .eitherDay x y =>
    if near ∧ x = "adya" ∧ y = "śvas" then realize (x ++ y) [.kha] else []

/-- Only the -a to -ā feminine of these kha derivatives. -/
def feminine (rs : Results) : List String :=
  rs.map fun p => p.2.dropRight 1 ++ "ā"

-- coverage: 5.2.12 | repeated_year | The repeated locative year retains the first nasal and produces the feminine calving form.
theorem repeated_year (near : Bool) (n : Nat) :
    feminine (calving near (.repeated .loc "samā" n)) = ["samāṃsamīnā"] ↔ n = 2 := by
  by_cases h : n = 2
  · subst n
    exact iff_of_true (by cases near <;> decide) rfl
  · simp [calving, feminine, h]

-- coverage: 5.2.13 | imminent_delivery | Under vijāyate, today or tomorrow yields the feminine form only for imminent delivery.
theorem imminent_delivery (near : Bool) :
    feminine (calving near (.eitherDay "adya" "śvas")) = ["adyaśvīnā"] ↔ near = true := by
  cases near <;> decide

/-- Only the ā and anu compounds here need this shortening of go. -/
def withCow (p : String) : String := p ++ "gu"

/-- Compare two instants in the same work episode. The inputs describe
a hired worker and the animal entrusted to that person. -/
def hired (animal : String) (workEnd handback : Nat) : Results :=
  if animal = "go" ∧ workEnd = handback then realize (withCow "ā") [.kha] else []

-- coverage: 5.2.14 | hired_until_return | In the hired-work reading, āgavīna requires a cow and work ending at its return.
theorem hired_until_return (animal : String) (workEnd handback : Nat) :
    hired animal workEnd handback = [(.kha, "āgavīna")] ↔
    animal = "go" ∧ workEnd = handback := by
  unfold hired
  split
  · rename_i h
    exact iff_of_true (by decide) h
  · rename_i h
    simp [h]

/-! ## Sufficient motion

Use the accusative construal throughout this small series. The case
analysis of anugu varies, so this is only one reading of 5.2.15.
The Kāśikā explicitly continues the accusative and alaṃgāmī in 5.2.16.
The protection of adhvan is local to this pair of suffixes, as in
6.4.168–169. The added cha in 5.2.17 keeps both earlier options.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.16.htm
-/

def roadChoices : List Affix := [.yat, .kha]

def motion (c : Case) (enough : Bool) (p noun : String) : Results :=
  if c = .acc ∧ enough then
    match p, noun with
    | "anu", "go" => realize (withCow p) [.kha]
    | "", "adhvan" => realize noun roadChoices
    | "abhi", "amitra" => realize "abhyamitra" (.cha :: roadChoices)
    | _, _ => []
  else []

theorem insufficient (c : Case) (p noun : String) :
    motion c false p noun = [] := by simp [motion]

-- coverage: 5.2.15 | following_cow | The anu plus go compound with adequate following takes kha in the accusative reading.
theorem following_cow (enough : Bool) :
    motion .acc enough "anu" "go" = [(.kha, "anugavīna")] ↔ enough = true := by
  cases enough <;> decide

-- coverage: 5.2.16 | road_preserved | Accusative adhvan in sufficient motion keeps the full base for both yat and kha.
theorem road_preserved :
    motion .acc true "" "adhvan" = [(.yat, "adhvanya"), (.kha, "adhvanīna")] ∧
    motion .gen true "" "adhvan" = [] ∧ motion .acc false "" "adhvan" = [] := by decide

-- coverage: 5.2.17 | additional_cha | Facing the enemy adds cha to both inherited road suffixes, producing three stems.
theorem additional_cha :
    motion .acc true "abhi" "amitra" =
      [(.cha, "abhyamitrīya"), (.yat, "abhyamitrya"), (.kha, "abhyamitrīṇa")] ∧
    (motion .acc true "abhi" "amitra").map Prod.fst =
      .cha :: (motion .acc true "" "adhvan").map Prod.fst ∧
    motion .acc true "anu" "amitra" = [] := by decide

/-! ## Khañ returns

The time flags concern the same site and use. For the road measure,
days is the elapsed number of days of travel by the named agent.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.19.htm
-/

def former (useName : String) (past present : Bool) : Results :=
  if useName = "goṣṭha" ∧ past ∧ ¬present then realize useName [.khaNy] else []

-- coverage: 5.2.18 | former_pen | The former cow-pen reading produces gauṣṭhīna and excludes a continuing pen.
theorem former_pen (s : String) (past present : Bool) :
    former s past present = [(.khaNy, "gauṣṭhīna")] ↔
      s = "goṣṭha" ∧ past = true ∧ present ≠ true := by
  unfold former
  split
  · rename_i h
    refine iff_of_true ?_ h
    rw [h.1]
    decide
  · rename_i h
    exact iff_of_false (by simp) h

def roadMeasure (c : Case) (agent : String) (days : Nat) : Results :=
  if c = .gen ∧ agent = "aśva" ∧ days = 1 then realize agent [.khaNy] else []

-- coverage: 5.2.19 | horse_day | A genitive horse as agent and exactly one day give the khañ distance stem.
theorem horse_day (c : Case) (agent : String) (days : Nat) :
    roadMeasure c agent days = [(.khaNy, "āśvīna")] ↔
      c = .gen ∧ agent = "aśva" ∧ days = 1 := by
  unfold roadMeasure
  split
  · rename_i h
    refine iff_of_true ?_ h
    rw [h.2.1]
    decide
  · rename_i h
    simp [h]

end Panini.Batch.B102
