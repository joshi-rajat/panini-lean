import Panini.Certified.Possession
import Panini.Certified.CompoundGender

/-!
# Limits on inherited conditions

A heading such as 5.1.78 adds a restriction to later rules. The
restriction is a condition on meaning, not on the spelling kāla.
Here the position is a number within 5.1. We compute both where to
carry the condition and the result of applying that condition to a
base. The range agrees with the *adhikāra* annotations of the
[pinned text](https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt).
Compare the [Kāśikā on the fee](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.95.htm) and
[the two analyses in 96](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.96.htm).
Rule 95 takes the name of a sacrifice, even one which does not denote
time. The separate subdivision concerning gifts at a sacrifice in 96
likewise does not impose a time sense. The special forms at 97 are
beyond the heading. Each downstream affix and any further restriction
remains the responsibility of its own rule.
-/
namespace Panini.Certified.TemporalScope
open CompoundGender (Query check check_iff)

inductive Reading where
  | ordinary
  | sacrificeGift
  deriving DecidableEq

structure Context where
  number : Nat
  branch : Reading
  timeSense : Bool

inductive Directive where
  | needTime (conditionMet : Bool)
  | independent
  deriving DecidableEq

def temporal (x : Context) :=
  if x.number < 79 || 96 < x.number then []
  else if x.number == 95 || (x.number == 96 && x.branch == .sacrificeGift)
    then [Directive.independent]
  else [.needTime x.timeSense]

def Temporal (q : Query Context Directive) :=
  ((q.site.number ∈ List.range' 79 16 ∨
    (q.site.number = 96 ∧ q.site.branch = .ordinary)) ∧
    q.out = .needTime q.site.timeSense) ∨
  ((q.site.number = 95 ∨ (q.site.number = 96 ∧ q.site.branch = .sacrificeGift)) ∧
    q.out = .independent)

-- coverage: 5.1.78 | exactTime | Carry the time-sense requirement to 79–94 and the ordinary part of 96, bypassing the sacrifice-name provisions and ending before 97.
-- reading: 5.1.78 | exactTime | Nyāsa on the semantic heading, Kāśikā on 95 and the split at 96 with the closing boundary there. Computes both scope and application of that condition. | Position in 5.1, subdivision at 96, time denotation of the current base and proposed directive. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.78.htm
theorem exactTime : RuleExact "5.1.78" (check temporal) Temporal := by
  refine ⟨?_,⟨⟨⟨96,.ordinary,false⟩,.needTime false⟩,rfl⟩,
    ⟨⟨⟨95,.ordinary,true⟩,.needTime true⟩,rfl⟩⟩
  intro q
  have h : q.site.number ∈ List.range' 79 16 ↔ 79 ≤ q.site.number ∧ q.site.number ≤ 94 := by
    rw [List.mem_range'_1]
    omega
  rw [check_iff, Temporal,h]
  unfold temporal
  cases hb : q.site.branch <;>
    by_cases lo : q.site.number < 79 <;>
    by_cases hi : 96 < q.site.number <;>
    by_cases a : q.site.number = 95 <;>
    by_cases b : q.site.number = 96 <;>
    simp_all <;> first | omega | (have hn : q.site.number ≤ 94 := by omega; simp [hn])


/-! ## The word for a faculty

For 5.2.93 the word is conventional. A faculty such as sight can
be named even when the speaker does not commit to an etymology.
The result always records the accented last vowel, indexed from
one among vowels. There is also an explanatory reading for each of
the five named alternatives. Choosing any single one suffices.
Another proposed explanation cannot overturn the conventional
name and receives no endorsement as one of the five. Thus no
finite inventory of all possible etymologies is assumed.
-/
open Batch.B106 (Vibhakti)

structure Faculty where
  organOfSense : Bool
  supports : List (Vibhakti × String)

structure Name where
  stem : String
  high : Nat
  derivation : Option (Vibhakti × String)
  deriving DecidableEq

def prescribed : String := Batch.B106.replaceA "indra" "iya"

def faculty (x : Faculty) :=
  if x.organOfSense then
    (⟨prescribed,3,none⟩ : Name) ::
    (x.supports.filter Batch.B106.glossFits).map (fun reading => ⟨prescribed,3,some reading⟩)
  else []

def Named (q : Query Faculty Name) :=
  q.site.organOfSense = true ∧
    (q.out = ⟨"indriya",3,none⟩ ∨
    ∃ g ∈ q.site.supports,
      (g = (.gen,"liṅga") ∨ g = (.instr,"dṛṣṭa") ∨ g = (.instr,"sṛṣṭa") ∨
       g = (.instr,"juṣṭa") ∨ g = (.instr,"datta")) ∧
      q.out = ⟨"indriya",3,some g⟩)

theorem glosses (g : Vibhakti × String) : Batch.B106.glossFits g = true ↔
    g = (.gen,"liṅga") ∨ g = (.instr,"dṛṣṭa") ∨ g = (.instr,"sṛṣṭa") ∨
    g = (.instr,"juṣṭa") ∨ g = (.instr,"datta") := by
  rcases g with ⟨k,w⟩
  cases k <;> simp [Batch.B106.glossFits]

-- coverage: 5.2.93 | exactFaculty | Give indriya with final udātta as a conventional sense-organ name and pair the five independent explanations with their supporting cases.
-- reading: 5.2.93 | exactFaculty | Kāśikā and Nyāsa on rūḍhi and independent alternatives. The uncommitted name is always available for the organ, without judging other etymologies. | Organ sense, proposed case and gloss pairs for indra as the self, stem, vowel position and optional explicit explanation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.93.htm
theorem exactFaculty : RuleExact "5.2.93" (check faculty) Named := by
  let x : Faculty := ⟨true,[(.gen,"liṅga"),(.instr,"datta"),(.instr,"liṅga")]⟩
  refine ⟨?_,⟨⟨x,⟨"indriya",3,some (.instr,"datta")⟩⟩,by decide⟩,
    ⟨⟨x,⟨"indriya",3,some (.instr,"liṅga")⟩⟩,by decide⟩⟩
  intro q
  have hw : prescribed = "indriya" := by decide
  simp only [check_iff,faculty,Named,List.mem_ite_nil_right,List.mem_cons,
    List.mem_map,List.mem_filter,glosses,hw,and_assoc]
  exact and_congr_right fun _ => or_congr_right $
    exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => eq_comm

/-! ## Meanings of possessive suffixes

These are the additional affix choices introduced by 107 and 112.
Competing rules, e.g. vini for rajas, are independent. The readings
are senses, not lists of objects chosen from the examples. Thus a
hole in something other than wood or sweetness in something other
than jaggery does not require a new rule. Possession is understood
in the sense already formalized for 94. The added condition is that
the base actually denotes the quality, acquisition or relation in
question. Honey stored in a jar or dust in a village does not suffice.
-/
open Possession (Claim scope offer owner place)
open Batch.B107 (Operation)

inductive Feature where
  | alkaline | hollow | testicle | sweetTaste | menstrual
  | cultivation | pressing | assembly
  | storedSubstance | dust | other
  deriving DecidableEq

structure Quality where
  base : String
  reading : Feature

def ra (x : Quality) :=
  if (match x.reading with
    | .alkaline => x.base == "ūṣa"
    | .hollow => x.base == "suṣi"
    | .testicle => x.base == "muṣka"
    | .sweetTaste => x.base == "madhu"
    | _ => false)
  then [Operation.ra] else []

def Ra (x : Quality) (y : Operation) :=
  (x = ⟨"ūṣa",.alkaline⟩ ∨ x = ⟨"suṣi",.hollow⟩ ∨
   x = ⟨"muṣka",.testicle⟩ ∨ x = ⟨"madhu",.sweetTaste⟩) ∧ y = .ra

-- coverage: 5.2.107 | exactRa | Give ra to ūṣa, suṣi, muṣka and madhu in their characteristic possessive senses, excluding mere storage in a vessel.
-- reading: 5.2.107 | exactRa | Kāśikā's restriction by iti and Nyāsa on madhu as a particular taste. Pinned muṣka, without the independent supplement for kha and others. | Source and target cases, positive relation and its mode, lexical base, sense and proposed additional affix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.107.htm
theorem exactRa : RuleExact "5.2.107" (offer ra) (scope Ra) := by
  refine ⟨?_,⟨⟨owner,⟨"madhu",.sweetTaste⟩,.ra⟩,rfl⟩,
    ⟨⟨place,⟨"madhu",.storedSubstance⟩,.ra⟩,rfl⟩⟩
  rintro ⟨support,⟨w,feature⟩,result⟩
  cases feature <;> simp [scope,ra,Ra,List.mem_ite_nil_right]

def vala (x : Quality) :=
  if (match x.reading with
    | .menstrual => x.base == "rajas"
    | .cultivation => x.base == "kṛṣi"
    | .pressing => x.base == "āsuti"
    | .assembly => x.base == "pariṣad"
    | _ => false)
  then [Operation.valac] else []

def Valac (x : Quality) (y : Operation) :=
  (x = ⟨"rajas",.menstrual⟩ ∨ x = ⟨"kṛṣi",.cultivation⟩ ∨
   x = ⟨"āsuti",.pressing⟩ ∨ x = ⟨"pariṣad",.assembly⟩) ∧ y = .valac

-- coverage: 5.2.112 | exactValac | Select valac for the four bases rajas, kṛṣi, āsuti and pariṣad in the intended senses, excluding ordinary dust.
-- reading: 5.2.112 | exactValac | Kāśikā on the restriction by iti. Only the four named additions, before independent vowel lengthening and later supplements. | Source and target cases, count and contextual relation, lexeme, sense in this use and proposed additional affix. | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.2.112.htm
theorem exactValac : RuleExact "5.2.112" (offer vala) (scope Valac) := by
  refine ⟨?_,⟨⟨owner,⟨"kṛṣi",.cultivation⟩,.valac⟩,rfl⟩,
    ⟨⟨place,⟨"rajas",.dust⟩,.valac⟩,rfl⟩⟩
  rintro ⟨support,⟨w,feature⟩,result⟩
  cases feature <;> simp [scope,vala,Valac,List.mem_ite_nil_right]


/-! ## Groups of stems

[The Puṣpā text of the Kāśikā](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/)
supplies the spellings and the three-way division in 100.
The question concerns selection of the affix. Other provisions in the
gaṇa text, such as shortening the final vowel of śākī or changing
the last vowel of lakṣmī, belong to the realization of that affix.
The base is the canonical lexical entry before those operations.
Thus viṣvak denotes the lexical item whose constituents are still
viṣu and ac before glide formation. The distinction is an analysis
of the stem, not a request to parse a surface word.
-/
structure Group where
  lexeme : String
  fineLimbs : Bool := false
  disparaging : Bool := false
  diversity : Bool := false

def hair (w : String) : Bool :=
  ["loman","roman","valgu","babhru","hari","kapi","śuni","taru"].contains w

def skin (x : Group) :=
  ["pāman","vāman","heman","śleṣman","kadru","bali","śreṣṭha","palala","sāman",
    "śākī","palālī","dadrū","lakṣmī"].contains x.lexeme ||
    (x.lexeme == "aṅga" && x.fineLimbs) || (x.lexeme == "viṣvak" && x.diversity)

def feather (x : Group) :=
  ["piccha","uras","dhruvakā","kṣuvakā","varṇa","udaka","paṅka","prajñā"].contains x.lexeme ||
    (x.disparaging && ["jaṭā","ghaṭā","kalā"].contains x.lexeme)

def Hair (w : String) :=
  w = "loman" ∨ w = "roman" ∨ w = "valgu" ∨ w = "babhru" ∨
  w = "hari" ∨ w = "kapi" ∨ w = "śuni" ∨ w = "taru"

def Skin (x : Group) :=
  (x.lexeme = "pāman" ∨ x.lexeme = "vāman" ∨ x.lexeme = "heman" ∨
  x.lexeme = "śleṣman" ∨ x.lexeme = "kadru" ∨ x.lexeme = "bali" ∨ x.lexeme = "śreṣṭha" ∨
  x.lexeme = "palala" ∨ x.lexeme = "sāman" ∨ x.lexeme = "śākī" ∨ x.lexeme = "palālī" ∨
  x.lexeme = "dadrū" ∨ x.lexeme = "lakṣmī") ∨
  (x.lexeme = "aṅga" ∧ x.fineLimbs = true) ∨ (x.lexeme = "viṣvak" ∧ x.diversity = true)

def Feather (x : Group) :=
  (x.lexeme = "piccha" ∨ x.lexeme = "uras" ∨ x.lexeme = "dhruvakā" ∨
   x.lexeme = "kṣuvakā" ∨ x.lexeme = "varṇa" ∨ x.lexeme = "udaka" ∨
   x.lexeme = "paṅka" ∨ x.lexeme = "prajñā") ∨
  (x.disparaging = true ∧ (x.lexeme = "jaṭā" ∨ x.lexeme = "ghaṭā" ∨ x.lexeme = "kalā"))

def addChoice (b : Bool) (s : Operation) :=
  if b then [s,Operation.matup] else []

theorem addChoice_iff (b : Bool) (s r : Operation) :
    r ∈ addChoice b s ↔ b = true ∧ (r = s ∨ r = .matup) := by
  cases b <;> simp [addChoice]

def groups (x : Group) :=
  addChoice (hair x.lexeme) .sha ++ addChoice (skin x) .na ++ addChoice (feather x) .ilac

def GroupRule (x : Group) (r : Operation) :=
  (Hair x.lexeme ∧ (r = .sha ∨ r = .matup)) ∨
  (Skin x ∧ (r = .na ∨ r = .matup)) ∨
  (Feather x ∧ (r = .ilac ∨ r = .matup))

-- coverage: 5.2.100 | exactGroups | Pair the loman, pāman and piccha groups respectively with śa, na and ilac, keeping matup, including the restricted gaṇa entries.
-- reading: 5.2.100 | exactGroups | Puṣpā Kāśikā inventory, with Nyāsa on viṣvak for diversity. Selection of technical affixes before all separate stem changes. | Possessive relation, canonical lexeme, fine limbs, diversity and disparaging senses and proposed suffix. | https://sanskritvidya.com/hi/panini/5/2/100
theorem exactGroups : RuleExact "5.2.100" (offer groups) (scope GroupRule) := by
  refine ⟨?_,⟨⟨owner,{lexeme := "jaṭā",disparaging := true},.ilac⟩,rfl⟩,
    ⟨⟨owner,{lexeme := "jaṭā"},.ilac⟩,rfl⟩⟩
  intro q
  have a (w : String) : hair w = true ↔ Hair w := by simp [hair,Hair]
  have b (x : Group) : skin x = true ↔ Skin x := by simp [skin,Skin,or_assoc]
  have c (x : Group) : feather x = true ↔ Feather x := by simp [feather,Feather]
  simp only [scope,groups,GroupRule,Possession.offer_iff,List.mem_append,addChoice_iff,
    a,b,c,or_assoc]

/-- The exceptional third group uses the explicitly named ikan in
the Kāśikā's subdivision. It is kept distinct from ṭhan even when
the later surface ending coincides. The head entry is given as
śīrṣa after the internal substitution in the negative compound. -/
inductive Source where
  | simple (w : String)
  | negative (second : String)
  | otherCompound
  deriving DecidableEq

def head : Source → Bool
  | .negative w => w == "śīrṣa"
  | .simple w => ["vrīhi","māyā"].contains w
  | _ => false

def crest : Source → Bool
  | .simple w => ["śikhā","mekhalā","saṃjñā","balākā","mālā","vīṇā","vaḍavā","aṣṭakā",
      "patākā","karman","carman","haṃsā"].contains w
  | _ => false

def boat : Source → Bool
  | .simple w => ["yavakhada","kumārī","nau"].contains w
  | _ => false

def rice (x : Source) : List String :=
  (if head x || crest x then ["ini"] else []) ++
  (if head x then ["ṭhan"] else []) ++
  (if boat x then ["ikan"] else []) ++
  (if head x || crest x || boat x then ["matup"] else [])

def Head (x : Source) :=
  x = .simple "vrīhi" ∨ x = .simple "māyā" ∨ x = .negative "śīrṣa"

def Crest (x : Source) :=
  x = .simple "śikhā" ∨ x = .simple "mekhalā" ∨ x = .simple "saṃjñā" ∨ x = .simple "balākā" ∨
  x = .simple "mālā" ∨ x = .simple "vīṇā" ∨ x = .simple "vaḍavā" ∨ x = .simple "aṣṭakā" ∨
  x = .simple "patākā" ∨ x = .simple "karman" ∨ x = .simple "carman" ∨ x = .simple "haṃsā"

def Boat (x : Source) :=
  x = .simple "yavakhada" ∨ x = .simple "kumārī" ∨ x = .simple "nau"

def Rice (x : Source) (r : String) :=
  (Head x ∧ (r = "ini" ∨ r = "ṭhan" ∨ r = "matup")) ∨
  (Crest x ∧ (r = "ini" ∨ r = "matup")) ∨
  (Boat x ∧ (r = "ikan" ∨ r = "matup"))

-- coverage: 5.2.116 | exactRice | Assign ini and ṭhan to the residual vrīhi entries, only ini to the śikhā group and only ikan to the yavakhada group, retaining matup in each.
-- reading: 5.2.116 | exactRice | Kāśikā subdivisions including the negative compound in śīrṣa. Inventory checked at https://sanskritvidya.com/hi/panini/5/2/116. Independent vini and the additions of 117 are outside the question. | Positive supported possession or location, lexical identity and negative compound structure, proposed technical suffix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.116.htm
theorem exactRice : RuleExact "5.2.116" (offer rice) (scope Rice) := by
  refine ⟨?_,⟨⟨owner,.simple "nau","ikan"⟩,rfl⟩,⟨⟨owner,.simple "śikhā","ṭhan"⟩,rfl⟩⟩
  intro q
  have a (x : Source) : head x = true ↔ Head x := by cases x <;> simp [head,Head]
  have b (x : Source) : crest x = true ↔ Crest x := by cases x <;> simp [crest,Crest]
  have c (x : Source) : boat x = true ↔ Boat x := by cases x <;> simp [boat,Boat]
  simp only [scope,rice,Rice,Possession.offer_iff,List.mem_append,List.mem_ite_nil_right,
    List.mem_singleton,Bool.or_eq_true,a,b,c]
  simp only [and_or_left, or_and_right, or_assoc, or_left_comm, or_comm]


/-! ## Open analogical group

The Kāśikā explicitly defines the open part of arśa-ādi by using the
same expression for an attribute and a bearer named from it. The
input lexicon is an arbitrary set of independent sense records. A record
can name a quality, a class of bearers characterized by some quality,
or an unrelated thing. Match by both the lexical form and the identity
of the attribute. For example, the same word for a colour and a bearer
of a different quality is insufficient. The algorithm never consults
suffixes or derivation histories in that lexicon. This rule selects ac,
not the subsequent inflected form or a general test for polysemy.
-/
inductive Denotation where
  | attribute (id : Nat)
  | bearer (byAttribute : Nat)
  | unrelated (id : Nat)
  deriving DecidableEq

structure Usage where
  name : String
  sense : Denotation
  deriving DecidableEq

structure OpenGroup where
  word : String
  senses : List Usage
  deficientPart : Bool
  colour : Bool

def paired (x : OpenGroup) :=
  x.senses.any fun r =>
    r.name == x.word && match r.sense with
    | .attribute id => x.senses.contains ⟨r.name,.bearer id⟩
    | _ => false

def Paired (x : OpenGroup) :=
  ∃ id, (⟨x.word,.attribute id⟩ : Usage) ∈ x.senses ∧
        (⟨x.word,.bearer id⟩ : Usage) ∈ x.senses

theorem paired_iff (x : OpenGroup) : paired x = true ↔ Paired x := by
  simp only [paired,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨word,s⟩,hm,hname,h⟩
    change word = x.word at hname
    subst word
    cases s with
    | «attribute» n => exact ⟨n,hm,by simpa using h⟩
    | _ => contradiction
  · rintro ⟨id,ha,hb⟩
    exact ⟨⟨x.word,.attribute id⟩,ha,rfl,by simpa using hb⟩

def arshas (x : OpenGroup) :=
  if ["arśas","uras","tunda","catura","palita","jaṭā","ghaṭā","abhra","kardama",
    "āma","lavaṇa"].contains x.word || x.deficientPart || x.colour || paired x
  then ["ac"] else []

def Arshas (x : OpenGroup) (s : String) :=
  (x.word = "arśas" ∨ x.word = "uras" ∨ x.word = "tunda" ∨ x.word = "catura" ∨
   x.word = "palita" ∨ x.word = "jaṭā" ∨ x.word = "ghaṭā" ∨ x.word = "abhra" ∨
   x.word = "kardama" ∨ x.word = "āma" ∨ x.word = "lavaṇa" ∨
   x.deficientPart = true ∨ x.colour = true ∨ Paired x) ∧ s = "ac"

-- coverage: 5.2.127 | exactArshas | Select ac for the enumerated bases, deficient body parts and colours, and for a shared term for a property and a bearer named after that property.
-- reading: 5.2.127 | exactArshas | Kāśikā on the open class, Puṣpā spelling ghaṭā, Nyāsa including names of substances by colour. Looks up two senses of the same word with the same referential ground. | Possessive support, lexical citation form, body-part and colour senses, independently supplied dictionary with form and denotation records and proposed affix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
theorem exactArshas : RuleExact "5.2.127" (offer arshas) (scope Arshas) := by
  let ex (n : Nat) : OpenGroup :=
    ⟨"x",[⟨"x",.attribute 1⟩,⟨"x",.bearer n⟩],false,false⟩
  refine ⟨?_,⟨⟨owner,ex 1,"ac"⟩,rfl⟩,⟨⟨owner,ex 2,"ac"⟩,rfl⟩⟩
  intro q
  simp [scope,arshas,Arshas,paired_iff,List.mem_ite_nil_right,or_assoc]

end Panini.Certified.TemporalScope
