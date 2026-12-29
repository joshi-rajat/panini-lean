import Panini.Certified.FamilyNames
import Panini.Batch.B070

/-!
# Descent, age and territorial names

We use the [Puṣpā text of the Kāśikā](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/)
and the numbering of the project text. Additional sources are identified
at the relevant places. Each operation contributes a marked formation at
its own stage. General proposals are considered before displacement unless
an interaction is specified. Supplementary vārttikas are separate except
where stated. The genitive construction of 4.1.92 is checked again at each
ordinary descent step. The speaker has selected derivation under 4.1.82.
Earlier source selection, e.g. the choice of a gotra base to form a
yuvan name, is an upstream analysis. Cases where a different meaning
replaces descent have separate entry points.

A lexical key is a normalized lower-case IAST citation of an identified
entry in its proper sense. The analyst supplies morphological history
and grammatical features of the cited source, including its independently
segmented phonemes where relevant. No splitting of ai into two vowels is
permitted in that input. A list of phonemes also permits hiatus, which a
test on the printed name alone could miss. The output retains the source
occurrence, base after any locally instructed change, and the suffix with
its markers. An augment is displayed on the base with its own markers
removed. Ordinary grading, other sandhi, accent and inflection follow.
-/

namespace Panini.Certified.Lineage
open FamilyNames (Frame related Descent related_iff)
open Batch

inductive Sound where
  | vowel (value : String) | consonant (value : String) | other
  deriving DecidableEq

def nuclei (xs : List Sound) :=
  xs.filterMap fun x => match x with | .vowel v => some v | _ => none

def two (xs : List Sound) := (nuclei xs).length == 2

def Two (xs : List Sound) := ∃ a b, nuclei xs = [a,b]

theorem two_iff (xs : List Sound) : two xs = true ↔ Two xs := by
  unfold two Two
  cases nuclei xs with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b t => simp

def finalI (xs : List Sound) := xs.getLast? == some (.vowel "i")

def FinalI (xs : List Sound) := ∃ ys, xs = ys ++ [.vowel "i"]

theorem final_iff (xs : List Sound) : finalI xs = true ↔ FinalI xs := by
  simp [finalI,FinalI,List.getLast?_eq_some_iff]

inductive Clan where
  | kasyapa | vasistha | other
  deriving DecidableEq

inductive Kind where
  | ksatriya | otherKind | individual
  deriving DecidableEq

inductive Structure where
  | single | preposedAffix (key : String) (stem : String)
  | compound (left right : String)
  deriving DecidableEq

inductive Origin where
  | simple | feminine (marker : String) | patronymic (marker : String) | other (marker : String)
  deriving DecidableEq

/-- Origin records the outermost visible formative with its underlying
identity. In particular i from iñ is distinct from a stem vowel i.
The gotra and vṛddha analyses here apply to the source, apart from
the explicitly indicated clan of the new descendant. -/
structure Site where
  frame : Frame
  sounds : List Sound := []
  origin : Origin := .simple
  shape : Structure := .single
  clanOfChild : Clan := .other
  femaleSource : Bool := false
  quadruped : Bool := false
  missingLimb : Bool := false
  breach : Bool := false
  expressed : Kind := .individual
  gotra : Bool := false
  vrddha : Bool := false
  sauvira : Bool := false
  censure : Bool := false
  worker : Bool := false
  ksatriya : Bool := false

abbrev Form := String × String

structure Query where
  site : Site
  source : Nat
  form : Form

abbrev Plan := Site → List Form
abbrev Choices := Site → List String
abbrev Law := Site → Form → Prop
abbrev Condition := Site → String → Prop

def generate (p : Plan) (s : Site) :=
  if related s.frame then (p s).map (fun w => (s.frame.source,w)) else []

def run (p : Plan) (q : Query) := (generate p q.site).contains (q.source,q.form)

def Permits (law : Law) (q : Query) :=
  Descent q.site.frame ∧ q.source = q.site.frame.source ∧ law q.site q.form

private theorem planIff (p : Plan) (l : Law)
    (h : ∀ s f, f ∈ p s ↔ l s f) :
    ∀ q, run p q = true ↔ Permits l q := by
  rintro ⟨s,i,f⟩
  simp [run,generate,Permits,related_iff,h,eq_comm (a := s.frame.source),and_assoc]
  exact fun _ => and_comm

def attach (p : Choices) : Plan := fun s => (p s).map (s.frame.stem,·)
def offer (p : Choices) := run (attach p)
def Grant (c : Condition) := Permits (fun s f => f.1 = s.frame.stem ∧ c s f.2)

private theorem offerIff (p : Choices) (c : Condition)
    (h : ∀ s a, a ∈ p s ↔ c s a) :
    ∀ q, offer p q = true ↔ Grant c q := by
  apply planIff
  rintro s ⟨k,a⟩
  simp [attach,h,and_comm,eq_comm (a := s.frame.stem)]

def whenTrue (b : Bool) (xs : List String) := if b then xs else []

theorem available_iff (b : Bool) (xs : List String) (x : String) :
    x ∈ whenTrue b xs ↔ b = true ∧ x ∈ xs := by
  cases b <;> simp [whenTrue]

def fromKeys (keys affixes : List String) : Choices :=
  fun s => whenTrue (keys.contains s.frame.stem) affixes

private def site (k : String) : Site := { frame := { stem := k } }

private def test (s : Site) (a : String) : Query := ⟨s,1,(s.frame.stem,a)⟩

private def word (k a : String) := test (site k) a

private def altered (k b a : String) : Query := ⟨site k,1,(b,a)⟩

/-! ## The ḍhak prescriptions

The two-vowel provision counteracts the aṇ for names in 4.1.113.
The actual condition in 121 is two vowels plus a feminine formative.
Other uses already have ḍhak from 120. In 122 the feminine condition
ends, while the vowel count persists. Here the technical iñ exclusion
includes the source of a proper patronymic and any other iñ termination.
-/
def feminine : Origin → Bool
  | .feminine _ => true
  | _ => false

def fromWomen : Choices := fun s =>
  whenTrue (feminine s.origin && two s.sounds) ["ḍhak"]

def Women : Condition := fun s a =>
  (∃ t, s.origin = .feminine t) ∧ Two s.sounds ∧ a = "ḍhak"

private def datta : Site := {site "dattā" with
  origin := .feminine "ṭāp",
  sounds := [.consonant "d",.vowel "a",.consonant "t",.consonant "t",.vowel "ā"]}

-- coverage: 4.1.121 | exactWomen | Attach ḍhak to a two-vowel source with a feminine formative, including the counterexception to the rule on names.
-- reading: 4.1.121 | exactWomen | Kāśikā on the repeated feminine condition and the displacement of tānnāmika aṇ | Genitive source, outer formative, vowel segmentation and descent relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactWomen : RuleExact "4.1.121" (offer fromWomen) (Grant Women) := by
  refine ⟨offerIff _ _ ?_,⟨test datta "ḍhak",by decide⟩,
    ⟨test {datta with origin := .simple} "ḍhak",by decide⟩⟩
  intro s a
  cases h : s.origin <;> simp [fromWomen,Women,available_iff,h,feminine,two_iff]

def shortI : Choices := fun s =>
  whenTrue (two s.sounds && finalI s.sounds &&
    ![Origin.patronymic "iñ",.other "iñ"].contains s.origin) ["ḍhak"]

def ShortISpec : Condition := fun s a =>
  Two s.sounds ∧ FinalI s.sounds ∧ s.origin ≠ .patronymic "iñ" ∧
    s.origin ≠ .other "iñ" ∧ a = "ḍhak"

private def atri : Site := {site "atri" with
  sounds := [.vowel "a",.consonant "t",.consonant "r",.vowel "i"]}

-- coverage: 4.1.122 | exactShortI | The two-vowel test continues for short i, barring iñ and dropping the feminine requirement.
-- reading: 4.1.122 | exactShortI | Kāśikā on ca and the contrast of Atri with Dākṣi and Marīci | Source phonemes, final formative, case link and intended descent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactShortI : RuleExact "4.1.122" (offer shortI) (Grant ShortISpec) := by
  refine ⟨offerIff _ _ ?_,⟨test atri "ḍhak",by decide⟩,
    ⟨test {atri with
      frame.stem := "dākṣi", origin := .patronymic "iñ",
      sounds := [.consonant "d",.vowel "ā",.consonant "k",.consonant "ṣ",.vowel "i"]} "ḍhak",
     by decide⟩⟩
  intro s a
  simp [shortI,ShortISpec,available_iff,two_iff,final_iff,and_assoc]

/-- The listed unrestricted entries of the Puṣpā edition, together
with gaṅgā and pāṇḍava, the bases of its two further examples. An
open class is extended by a lexicon. The two clan-dependent entries
are always tested first, including in an extended lexicon. -/
def subhra : List String :=
  ["śubhra","viṣṭapura","brahmakṛta","śatadvāra","śatāvara","śalākā","śālācala",
   "śalākābhrū","lekhābhrū","vimātṛ","vidhavā","kiṃkasā","rohiṇī","rukmiṇī","diśā",
   "śālūka","ajabasti","śakandhi","godhā","kṛkalāsa","aṇīva","pravāhaṇa","bharata",
   "bhārama","mṛkaṇḍu","maghaṣṭu","makaṣṭu","karpūra","itara","anyatara","ālīḍha",
   "sudatta","sucakṣas","sunāman","kadru","tuda","akaśāpa","kumārikā","kiśorikā",
   "kuveṇikā","jihmāśin","paridhi","vāyudatta","kakala","khaṭvā","ambikā","aśokā",
   "śuddhapiṅgalā","khaḍonmattā","anudṛṣṭi","jaratin","balivardin","vigraja","bīja",
   "śvan","aśman","aśva","ajira","gaṅgā","pāṇḍava"]

def fromSubhra (extra : List String) : Choices := fun s =>
  let k := s.frame.stem
  whenTrue (if ["lakṣaṇa","śyāma"].contains k then s.clanOfChild == .vasistha
    else (subhra ++ extra).contains k) ["ḍhak"]

def SubhraSpec (extra : List String) : Condition := fun s a =>
  let k := s.frame.stem
  (((k = "lakṣaṇa" ∨ k = "śyāma") ∧ s.clanOfChild = .vasistha) ∨
    (k ≠ "lakṣaṇa" ∧ k ≠ "śyāma" ∧ (k ∈ subhra ∨ k ∈ extra))) ∧ a = "ḍhak"

structure Lexical where
  query : Query
  extra : List String

-- coverage: 4.1.123 | exactSubhra | The open śubhrādi class licenses ḍhak, with the Vāsiṣṭha condition on lakṣaṇa and śyāma.
-- reading: 4.1.123 | exactSubhra | Puṣpā Kāśikā list with gaṇasūtra 74 and ca indicating an ākṛtigaṇa | Source, independent additions to the lexicon, descent and clan of the descendant | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactSubhra : RuleExact "4.1.123"
    (fun x : Lexical => offer (fromSubhra x.extra) x.query)
    (fun x => Grant (SubhraSpec x.extra) x.query) := by
  refine ⟨?_,⟨⟨word "śubhra" "ḍhak",[]⟩,by decide⟩,
    ⟨⟨word "lakṣaṇa" "ḍhak",["lakṣaṇa"]⟩,by decide⟩⟩
  intro x
  apply offerIff
  intro s a
  by_cases h : s.frame.stem = "lakṣaṇa"
  · simp [fromSubhra,SubhraSpec,h,available_iff]
  by_cases g : s.frame.stem = "śyāma" <;>
    simp [fromSubhra,SubhraSpec,available_iff,h,g]

def kasyapa : Choices := fun s =>
  whenTrue (s.clanOfChild == .kasyapa && ["vikarṇa","kuṣītaka"].contains s.frame.stem) ["ḍhak"]

-- coverage: 4.1.124 | exactKasyapa | Vikarṇa and Kuṣītaka take ḍhak for a Kāśyapa descendant.
-- reading: 4.1.124 | exactKasyapa | Kāśikā attaches the restriction to the descendant | Lexical source, genitive analysis and lineage of the descendant | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactKasyapa : RuleExact "4.1.124" (offer kasyapa)
    (Grant (fun s a => (s.frame.stem = "vikarṇa" ∨ s.frame.stem = "kuṣītaka") ∧
      s.clanOfChild = .kasyapa ∧ a = "ḍhak")) := by
  refine ⟨offerIff _ _ ?_,⟨test {site "vikarṇa" with clanOfChild := .kasyapa} "ḍhak",by decide⟩,
    ⟨word "kuṣītaka" "ḍhak",by decide⟩⟩
  intro s a
  simp [kasyapa,available_iff,and_assoc,and_left_comm]

/-! Vuk is a final augment. Inaṅ replaces the final sound, leaving
in before ḍhak. All the replacements considered here operate on simple
IAST endings, never a single component of ai or au. The change of both
initial vowels for subhagā and durbhagā belongs to 7.3.19. -/
def update (keys : List String) (edit : String → String) (a : String) : Plan :=
  fun s =>
    let k := s.frame.stem
    if keys.contains k then [(edit k,a)] else []

theorem update_iff (ks : List String) (e : String → String) (a : String) (s : Site) (f : Form) :
    f ∈ update ks e a s ↔ s.frame.stem ∈ ks ∧ f = (e s.frame.stem,a) := by
  simp [update]

def brow := update ["bhrū"] (fun k => B069.prepare k .vuk) "ḍhak"

-- coverage: 4.1.125 | exactBrow | Add final vuk to bhrū in conjunction with ḍhak.
-- reading: 4.1.125 | exactBrow | Kāśikā bhrauveya, with the augment retained on the ungraded stem | Identified lexical base, descent analysis and proposed augmented stem and suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactBrow : RuleExact "4.1.125" (run brow)
    (Permits (fun s f => s.frame.stem = "bhrū" ∧ f = ("bhrūv","ḍhak"))) := by
  refine ⟨planIff _ _ ?_,⟨altered "bhrū" "bhrūv" "ḍhak",by decide⟩,
    ⟨word "bhrū" "ḍhak",by decide⟩⟩
  intro s f
  by_cases h : s.frame.stem = "bhrū" <;> simp [brow,update_iff,h] <;> rfl

def kalyani := ["kalyāṇī","subhagā","durbhagā","bandhakī","anudṛṣṭi","anusṛṣṭi",
  "jaratī","balīvardī","jyeṣṭhā","kaniṣṭhā","madhyamā","parastrī"]

def withIn (k : String) := B069.prepare k .inang

def InPlace (k b : String) :=
  b.toList = k.toList.dropLast ++ ['i','n']

theorem in_iff (k b : String) : b = withIn k ↔ InPlace k b := by
  change b = String.mk (k.toList.dropLast ++ ['i','n']) ↔ _
  cases b
  simp [InPlace]

-- coverage: 4.1.126 | exactKalyani | Replace the last sound by in and attach ḍhak on all twelve entries of kalyāṇyādi.
-- reading: 4.1.126 | exactKalyani | Puṣpā Kāśikā on the simultaneous inaṅ and suffix instruction, also on nonfeminine-suffix sources | Genitive descent and complete lexical citation, before independent vṛddhi | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactKalyani : RuleExact "4.1.126" (run (update kalyani withIn "ḍhak"))
    (Permits (fun s f => s.frame.stem ∈ kalyani ∧ InPlace s.frame.stem f.1 ∧ f.2 = "ḍhak")) := by
  refine ⟨planIff _ _ ?_,⟨altered "kalyāṇī" "kalyāṇin" "ḍhak",by decide⟩,
    ⟨word "parastrī" "ḍhak",by decide⟩⟩
  rintro s ⟨k,a⟩
  simp [update_iff,in_iff]

/-! At 127 the alternatives concern the one who goes from house to
house without a breach of conduct. A breach puts the use under 131.
The corresponding two suffixes of 131 are awarded separately there.
See also [Tattvabodhinī on 127](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.127.htm).
The features at 131 encode historical lexical distinctions in this
text. They are analyses of the words in use. -/
def kulata : Plan := fun s =>
  if s.breach then [] else
    update ["kulaṭā"] withIn "ḍhak" s ++ update ["kulaṭā"] id "ḍhak" s

def KulataSpec : Law := fun s f =>
  s.frame.stem = "kulaṭā" ∧ s.breach = false ∧ f.2 = "ḍhak" ∧
    (f.1 = "kulaṭā" ∨ f.1 = "kulaṭin")

-- coverage: 4.1.127 | exactKulata | The house-to-house reading of kulaṭā gives ḍhak with or without inaṅ.
-- reading: 4.1.127 | exactKulata | Kāśikā separating the breach-of-conduct reading governed by 131, following the first Tattvabodhinī account | Lexical identity, meaning of the source in context and genitive link | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.127.htm
theorem exactKulata : RuleExact "4.1.127" (run kulata) (Permits KulataSpec) := by
  refine ⟨planIff _ _ ?_,⟨altered "kulaṭā" "kulaṭin" "ḍhak",by decide⟩,
    ⟨test {site "kulaṭā" with breach := true} "ḍhak",by decide⟩⟩
  have hi : withIn "kulaṭā" = "kulaṭin" := by decide
  rintro s ⟨k,a⟩
  by_cases h : s.frame.stem = "kulaṭā" <;> cases b : s.breach <;>
    simp [kulata,KulataSpec,h,b,update_iff,hi,and_or_left,or_comm,and_comm]

-- coverage: 4.1.128 | exactSparrow | Caṭakā in descent takes airak.
-- reading: 4.1.128 | exactSparrow | Kāśikā on the feminine citation, before the distinct supplements for caṭaka and luk | Lexical source and related genitive in descent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactSparrow : RuleExact "4.1.128" (offer (fromKeys ["caṭakā"] ["airak"]))
    (Grant (fun s a => s.frame.stem = "caṭakā" ∧ a = "airak")) := by
  exact ⟨offerIff _ _ (by intros; simp [fromKeys,available_iff]),
    ⟨word "caṭakā" "airak",by decide⟩,⟨word "caṭaka" "airak",by decide⟩⟩

/-! The two additional godhā rules are cumulative. The independent
śubhrādi grant of 123 gives ḍhak. We represent the new grants
separately and prove the three outcomes together below. Kāśikā at 130
takes the attribution to the northern teachers as honorific. -/

-- coverage: 4.1.129 | exactGodha | Add ḍhrak to godhā in descent, independently of the śubhrādi proposal.
-- reading: 4.1.129 | exactGodha | Kāśikā's gaudhera, retaining gaudheya from 123 separately | Lexical source and grammatical relationship in the genitive | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactGodha : RuleExact "4.1.129" (offer (fromKeys ["godhā"] ["ḍhrak"]))
    (Grant (fun s a => s.frame.stem = "godhā" ∧ a = "ḍhrak")) := by
  exact ⟨offerIff _ _ (by intros; simp [fromKeys,available_iff]),
    ⟨word "godhā" "ḍhrak",by decide⟩,⟨word "godhā" "ḍhañ",by decide⟩⟩

-- coverage: 4.1.130 | exactArak | The northern teachers add ārak for godhā alongside the previous grants.
-- reading: 4.1.130 | exactArak | Kāśikā takes the attribution as honorific, with no geographic restriction on the user | Lexical source, genitive relation and candidate suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactArak : RuleExact "4.1.130" (offer (fromKeys ["godhā"] ["ārak"]))
    (Grant (fun s a => s.frame.stem = "godhā" ∧ a = "ārak")) := by
  exact ⟨offerIff _ _ (by intros; simp [fromKeys,available_iff]),
    ⟨word "godhā" "ārak",by decide⟩,⟨word "caṭakā" "ārak",by decide⟩⟩

theorem threeGodha (a : String) :
    (offer (fromSubhra []) (word "godhā" a) ||
     offer (fromKeys ["godhā"] ["ḍhrak"]) (word "godhā" a) ||
     offer (fromKeys ["godhā"] ["ārak"]) (word "godhā" a)) = true ↔
      a = "ḍhak" ∨ a = "ḍhrak" ∨ a = "ārak" := by
  change (([("godhā","ḍhak")].map (1,·)).contains (1,("godhā",a)) ||
    ([("godhā","ḍhrak")].map (1,·)).contains (1,("godhā",a)) ||
    ([("godhā","ārak")].map (1,·)).contains (1,("godhā",a))) = true ↔ _
  simp [or_assoc]

def ksudra : Choices := fun s =>
  whenTrue (s.femaleSource && (s.missingLimb || s.breach)) ["ḍhrak","ḍhak"]

-- coverage: 4.1.131 | exactKsudra | In the two specified feminine senses offer ḍhrak or ḍhak.
-- reading: 4.1.131 | exactKsudra | Kāśikā on physical impairment or breach of conduct, resuming ḍhrak after 130 | Feminine designation and sense of the source in its historical context, descent and case | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactKsudra : RuleExact "4.1.131" (offer ksudra)
    (Grant (fun s a => s.femaleSource = true ∧
      (s.missingLimb = true ∨ s.breach = true) ∧ (a = "ḍhak" ∨ a = "ḍhrak"))) := by
  refine ⟨offerIff _ _ ?_,
    ⟨test {site "kāṇā" with femaleSource := true, missingLimb := true} "ḍhrak",by decide⟩,
    ⟨test {site "kāṇā" with femaleSource := true, missingLimb := true} "ārak",by decide⟩⟩
  intro s a
  simp [ksudra,available_iff,and_assoc,or_comm]

/-! At 133 the ḍhak branch is itself inferred by Kāśikā from the
deletion instruction. We return just that operation here, alongside
the independent chaṇ of 132. At 134 both operations are carried over.
[Bālamanoramā on final ṛ](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.133.htm). -/

-- coverage: 4.1.132 | exactPaternal | Pitṛṣvasṛ licenses chaṇ in descent with the stem intact at this step.
-- reading: 4.1.132 | exactPaternal | Kāśikā on the paternal aunt, before the inferred ḍhak branch of 133 | Kinship lexeme and linked source in the genitive | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactPaternal : RuleExact "4.1.132" (offer (fromKeys ["pitṛṣvasṛ"] ["chaṇ"]))
    (Grant (fun s a => s.frame.stem = "pitṛṣvasṛ" ∧ a = "chaṇ")) := by
  exact ⟨offerIff _ _ (by intros; simp [fromKeys,available_iff]),
    ⟨word "pitṛṣvasṛ" "chaṇ",by decide⟩,⟨word "pitṛṣvasṛ" "cha",by decide⟩⟩

def aunt (k : String) := update [k] (fun w => B070.auntLopa w .dhak) "ḍhak"

-- coverage: 4.1.133 | exactAuntLoss | Delete the final ṛ of pitṛṣvasṛ together with the inferred ḍhak.
-- reading: 4.1.133 | exactAuntLoss | Kāśikā on the implied affix and Bālamanoramā on the final sound | Kinship lexeme, genitive relation and candidate stem with affix | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.133.htm
theorem exactAuntLoss : RuleExact "4.1.133" (run (aunt "pitṛṣvasṛ"))
    (Permits (fun s f => s.frame.stem = "pitṛṣvasṛ" ∧ f = ("pitṛṣvas","ḍhak"))) := by
  refine ⟨planIff _ _ ?_,⟨altered "pitṛṣvasṛ" "pitṛṣvas" "ḍhak",by decide⟩,
    ⟨word "pitṛṣvasṛ" "ḍhak",by decide⟩⟩
  intro s f
  have h : B070.auntLopa "pitṛṣvasṛ" .dhak = "pitṛṣvas" := by decide
  by_cases e : s.frame.stem = "pitṛṣvasṛ" <;> simp [aunt,update_iff,h,e]

def maternal : Plan := fun s =>
  update ["mātṛṣvasṛ"] id "chaṇ" s ++ aunt "mātṛṣvasṛ" s

-- coverage: 4.1.134 | exactMaternal | Carry chaṇ and ḍhak with final loss to the maternal aunt.
-- reading: 4.1.134 | exactMaternal | Kāśikā on carrying both prior operations by ca | Kinship source, genitive descent and candidate marked form | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactMaternal : RuleExact "4.1.134" (run maternal)
    (Permits (fun s f => s.frame.stem = "mātṛṣvasṛ" ∧
      (f = ("mātṛṣvas","ḍhak") ∨ f = ("mātṛṣvasṛ","chaṇ")))) := by
  refine ⟨planIff _ _ ?_,⟨word "mātṛṣvasṛ" "chaṇ",by decide⟩,
    ⟨altered "mātṛṣvasṛ" "mātṛṣvas" "chaṇ",by decide⟩⟩
  intro s f
  have h : B070.auntLopa "mātṛṣvasṛ" .dhak = "mātṛṣvas" := by decide
  by_cases e : s.frame.stem = "mātṛṣvasṛ" <;>
    simp [maternal,aunt,update_iff,h,e,or_comm]

/-! ## Other kinship and social readings -/

-- coverage: 4.1.135 | exactQuadruped | A genitive denoting a quadruped in descent licenses ḍhañ.
-- reading: 4.1.135 | exactQuadruped | Kāśikā on denotation, independent of the grammatical gender of the source | Genitive relation and quadruped sense in context | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactQuadruped : RuleExact "4.1.135"
    (offer (fun s => whenTrue s.quadruped ["ḍhañ"]))
    (Grant (fun s a => s.quadruped = true ∧ a = "ḍhañ")) := by
  exact ⟨offerIff _ _ (by intros; simp [available_iff]),
    ⟨test {site "kamaṇḍalu" with quadruped := true} "ḍhañ",by decide⟩,
    ⟨word "kamaṇḍalu" "ḍhañ",by decide⟩⟩

def grsti := ["gṛṣṭi","hṛṣṭi","hali","bali","viśri","kudri","ajabasti","mitrayu"]

def Grsti : Condition := fun s a =>
  let k := s.frame.stem
  (k = "gṛṣṭi" ∨ k = "hṛṣṭi" ∨ k = "hali" ∨ k = "bali" ∨ k = "viśri" ∨
    k = "kudri" ∨ k = "ajabasti" ∨ k = "mitrayu") ∧ a = "ḍhañ"

-- coverage: 4.1.136 | exactGrsti | All eight lexical sources receive ḍhañ, including non-quadruped meanings.
-- reading: 4.1.136 | exactGrsti | Puṣpā Kāśikā explicitly explaining the extra grant on gṛṣṭi | Lexical key and genitive relation in descent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactGrsti : RuleExact "4.1.136" (offer (fromKeys grsti ["ḍhañ"])) (Grant Grsti) := by
  exact ⟨offerIff _ _ (by intros; simp [fromKeys,grsti,Grsti,available_iff]),
    ⟨word "gṛṣṭi" "ḍhañ",by decide⟩,⟨word "gṛṣṭi" "ḍhak",by decide⟩⟩

def king : Choices := fun s =>
  whenTrue (s.frame.stem == "śvaśura" ||
    (s.frame.stem == "rājan" && s.expressed == .ksatriya)) ["yat"]

-- coverage: 4.1.137 | exactKing | Award yat after śvaśura and also rājan when the new word designates the kṣatriya class.
-- reading: 4.1.137 | exactKing | Kāśikā including the jāti qualification specifically for rājan | Intended class or individual designation, genitive and descent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactKing : RuleExact "4.1.137" (offer king)
    (Grant (fun s a => (s.frame.stem = "śvaśura" ∨
      (s.frame.stem = "rājan" ∧ s.expressed = .ksatriya)) ∧ a = "yat")) := by
  exact ⟨offerIff _ _ (by intros; simp [king,available_iff]),
    ⟨word "śvaśura" "yat",by decide⟩,⟨word "rājan" "yat",by decide⟩⟩

/-- The class meant is specifically kṣatriya. In the
[Bālamanoramā](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.138.htm)
the contrasting formation kṣātri includes a child of kṣatra and
a mother of another class. -/
def ksatra : Choices := fun s =>
  whenTrue (s.frame.stem == "kṣatra" && s.expressed == .ksatriya) ["gha"]

-- coverage: 4.1.138 | exactKsatra | Kṣatra takes gha for the kṣatriya class designation.
-- reading: 4.1.138 | exactKsatra | Kāśikā and Bālamanoramā contrasting kṣatriya with kṣātri in other descent | Genitive source, intended class reference and candidate suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactKsatra : RuleExact "4.1.138"
    (offer ksatra)
    (Grant (fun s a => s.frame.stem = "kṣatra" ∧
      s.expressed = .ksatriya ∧ a = "gha")) := by
  refine ⟨offerIff _ _ ?_,
    ⟨test {site "kṣatra" with expressed := .ksatriya} "gha",by decide⟩,
    ⟨word "kṣatra" "gha",by decide⟩⟩
  intro s a
  simp [ksatra,available_iff,and_assoc]

example : offer ksatra (test {site "kṣatra" with expressed := .otherKind} "gha") = false := by decide

/-!
In 139 and 140 the analysis supplies the immediate compound cut, with
kula as the last member when applicable. A preposed affix such as
bahuc precedes the nominal without constituting a separate pada in a
compound. Keys at 141–142 denote the full compounds in their cited
analyses. -/
def head (s : Site) :=
  match s.shape with
  | .single => s.frame.stem
  | .preposedAffix _ k | .compound _ k => k

def withoutMember (s : Site) :=
  match s.shape with
  | .compound _ _ => false
  | _ => true

def SimpleKula (s : Site) :=
  (s.shape = .single ∧ s.frame.stem = "kula") ∨ ∃ a, s.shape = .preposedAffix a "kula"

def EndsKula (s : Site) := SimpleKula s ∨ ∃ k, s.shape = .compound k "kula"

def kula : Choices := fun s => whenTrue (head s == "kula") ["kha"]

private def affluent := {site "āḍhyakula" with shape := .compound "āḍhya" "kula"}
private def much := {site "bahukula" with shape := .preposedAffix "bahuc" "kula"}

-- coverage: 4.1.139 | exactKula | Kha applies both to independent kula and to sources with that terminal member.
-- reading: 4.1.139 | exactKula | Kāśikā derives terminal inclusion from the contrast with 140 | Segmented nominal structure and genitive descent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactKula : RuleExact "4.1.139" (offer kula)
    (Grant (fun s a => EndsKula s ∧ a = "kha")) := by
  refine ⟨offerIff _ _ ?_,⟨test affluent "kha",by decide⟩,⟨word "kamala" "kha",by decide⟩⟩
  intro s a
  cases h : s.shape <;> simp [kula,available_iff,head,EndsKula,SimpleKula,h]

def familyChoices : Choices := fun s =>
  whenTrue (head s == "kula" && withoutMember s) ["yat","ḍhakañ","kha"]

-- coverage: 4.1.140 | exactUncompounded | Without a first compound member, kula licenses yat and ḍhakañ alongside kha.
-- reading: 4.1.140 | exactUncompounded | Kāśikā expressly allows preposed bahuc and the restored alternative kha | Morphological cut, compound versus affix and genitive relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactUncompounded : RuleExact "4.1.140" (offer familyChoices)
    (Grant (fun s a => SimpleKula s ∧ (a = "kha" ∨ a = "yat" ∨ a = "ḍhakañ"))) := by
  refine ⟨offerIff _ _ ?_,⟨test much "ḍhakañ",by decide⟩,
    ⟨test {much with shape := .compound "bahu" "kula"} "ḍhakañ",by decide⟩⟩
  intro s a
  cases h : s.shape <;> simp [familyChoices,available_iff,head,withoutMember,SimpleKula,
    h,or_comm,or_left_comm,or_assoc]

-- coverage: 4.1.141 | exactGreat | Mahākula gives añ, khañ and the inherited alternative kha.
-- reading: 4.1.141 | exactGreat | Kāśikā continues anyatarasyām while changing the source to the complete compound | Lexical compound, case and descent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactGreat : RuleExact "4.1.141" (offer (fromKeys ["mahākula"] ["añ","khañ","kha"]))
    (Grant (fun s a => s.frame.stem = "mahākula" ∧ (a = "kha" ∨ a = "añ" ∨ a = "khañ"))) := by
  exact ⟨offerIff _ _ (by intros; simp [fromKeys,available_iff,or_comm,or_left_comm,or_assoc]),
    ⟨word "mahākula" "khañ",by decide⟩,⟨word "mahākula" "yat",by decide⟩⟩

-- coverage: 4.1.142 | exactDuskula | Duṣkula supplies ḍhak or kha.
-- reading: 4.1.142 | exactDuskula | Kāśikā continuing the option of 140 for the new lexical source | Lexical compound, case and descent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactDuskula : RuleExact "4.1.142" (offer (fromKeys ["duṣkula"] ["ḍhak","kha"]))
    (Grant (fun s a => s.frame.stem = "duṣkula" ∧ (a = "kha" ∨ a = "ḍhak"))) := by
  exact ⟨offerIff _ _ (by intros; simp [fromKeys,available_iff,or_comm]),
    ⟨word "duṣkula" "kha",by decide⟩,⟨word "duṣkula" "khañ",by decide⟩⟩

-- coverage: 4.1.143 | exactSister | Attach cha after svasṛ in descent.
-- reading: 4.1.143 | exactSister | Kāśikā on the sister term, in contrast to the aunt terms in 132–134 | Kinship lexeme, genitive and descendant relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactSister : RuleExact "4.1.143" (offer (fromKeys ["svasṛ"] ["cha"]))
    (Grant (fun s a => s.frame.stem = "svasṛ" ∧ a = "cha")) := by
  exact ⟨offerIff _ _ (by intros; simp [fromKeys,available_iff]),
    ⟨word "svasṛ" "cha",by decide⟩,⟨word "svasṛ" "chaṇ",by decide⟩⟩

-- coverage: 4.1.144 | exactBrother | Offer vyat or cha from bhrātṛ for a descendant.
-- reading: 4.1.144 | exactBrother | Kāśikā on ca carrying cha and preserving t for the accent distinction from vyan | Kinship source, case, intended relation and marked suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactBrother : RuleExact "4.1.144" (offer (fromKeys ["bhrātṛ"] ["vyat","cha"]))
    (Grant (fun s a => s.frame.stem = "bhrātṛ" ∧ (a = "cha" ∨ a = "vyat"))) := by
  exact ⟨offerIff _ _ (by intros; simp [fromKeys,available_iff,or_comm]),
    ⟨word "bhrātṛ" "vyat",by decide⟩,⟨word "bhrātṛ" "vyan",by decide⟩⟩

/-- At 145 and 161 the intended denotation of the derivative replaces
the usual paraphrase with the genitive of an ancestor. -/
inductive Reading where
  | enemy | className | descendant | other
  deriving DecidableEq

structure Independent where
  stem : String
  meaning : Reading
  result : Form

def enemy (x : Independent) :=
  (x.stem,x.meaning) == ("bhrātṛ",Reading.enemy) && x.result == (x.stem,"vyan")

-- coverage: 4.1.145 | exactEnemy | Vyan on bhrātṛ derives an enemy designation without a descent requirement.
-- reading: 4.1.145 | exactEnemy | Kāśikā on sapatna as enemy and the termination of the descent meaning for this formation | Source lexeme and denotation of the complete derivative | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactEnemy : RuleExact "4.1.145" enemy
    (fun x => x.meaning = .enemy ∧ x.stem = "bhrātṛ" ∧
      x.result.1 = "bhrātṛ" ∧ x.result.2 = "vyan") := by
  refine ⟨?_,⟨⟨"bhrātṛ",.enemy,("bhrātṛ","vyan")⟩,by decide⟩,
    ⟨⟨"bhrātṛ",.descendant,("bhrātṛ","vyan")⟩,by decide⟩⟩
  rintro ⟨k,r,b,a⟩
  by_cases h : k = "bhrātṛ" <;> simp [enemy,h]

def revati := ["revatī","aśvapālī","maṇipālī","dvārapālī","vṛkavañcin","vṛkagrāha",
  "karṇagrāha","daṇḍagrāha","kukkuṭākṣa"]

-- coverage: 4.1.146 | exactRevati | Attach ṭhak from the nine revatyādi entries.
-- reading: 4.1.146 | exactRevati | Puṣpā Kāśikā enumeration in the restored descent sense | Exact member, genitive dependency and intended relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactRevati : RuleExact "4.1.146" (offer (fromKeys revati ["ṭhak"]))
    (Grant (fun s a => s.frame.stem ∈ revati ∧ a = "ṭhak")) := by
  exact ⟨offerIff _ _ (by intros; simp [fromKeys,available_iff]),
    ⟨word "aśvapālī" "ṭhak",by decide⟩,⟨word "aśvapālī" "ḍhak",by decide⟩⟩

/-!
The gotra feature supplied here belongs to the ancestor expression.
An occurrence of disparagement is supplied as an independent intended
meaning. The Kāśikā illustrates 147 by naming the mother in the absence
of an identified father. At 149 the vṛddha restriction is explicit,
and pheḥ here refers to phiñ alone. We leave the varying practice in
148 outside this account. The independent formula at 150 requires
Sauvīra context but no disparagement. -/
def maternalCensure : Choices := fun s =>
  whenTrue (s.gotra && s.femaleSource && s.censure) ["ṇa","ṭhak"]

-- coverage: 4.1.147 | exactCensure | For offspring named disparagingly from a woman designated by gotra, offer ṇa or ṭhak.
-- reading: 4.1.147 | exactCensure | Kāśikā on gotra in the technical sense, without the Sauvīra condition of 148 | Analyzed gotra source and sex, dependent genitive, descent and intended disparagement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactCensure : RuleExact "4.1.147" (offer maternalCensure)
    (Grant (fun s a => s.femaleSource = true ∧ s.gotra = true ∧
      s.censure = true ∧ (a = "ṭhak" ∨ a = "ṇa"))) := by
  refine ⟨offerIff _ _ ?_,
    ⟨test {site "gārgī" with gotra := true, femaleSource := true, censure := true} "ṇa",by decide⟩,
    ⟨test {site "gārgī" with gotra := true, femaleSource := true} "ṇa",by decide⟩⟩
  intro s a
  simp [maternalCensure,available_iff,and_assoc,and_left_comm,or_comm]

/-- [Nyāsa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.149.htm)
reads the verse in the Kāśikā as a closed enumeration by continued
bahulam. The three keys are the actual phiñ patronymic stems from
Yamunda, Suyāman and Vṛṣa respectively. The last has the special
y of 154. -/
def phi : Choices := fun s =>
  whenTrue (s.sauvira && s.censure && s.gotra && s.vrddha &&
    s.origin == .patronymic "phiñ" &&
    ["yāmundāyani","sauyāmāyani","vārṣyāyaṇi"].contains s.frame.stem) ["cha","ṭhak"]

private def yamunda : Site :=
  {site "yāmundāyani" with
   origin := .patronymic "phiñ", gotra := true,
   vrddha := true, sauvira := true, censure := true}

-- coverage: 4.1.149 | exactPhi | In disparaging Sauvīra descent allow cha and ṭhak on exactly the three enumerated vṛddha gotra stems in phiñ.
-- reading: 4.1.149 | exactPhi | Kāśikā with the closed enumeration under bahulam in Nyāsa and pheḥ restricted to phiñ | Lexical key, gotra status, marked history, source community, censure and descent | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.149.htm
theorem exactPhi : RuleExact "4.1.149" (offer phi)
    (Grant (fun s a => s.origin = .patronymic "phiñ" ∧ s.gotra = true ∧
      s.vrddha = true ∧ s.sauvira = true ∧ s.censure = true ∧
      (s.frame.stem = "yāmundāyani" ∨ s.frame.stem = "sauyāmāyani" ∨
       s.frame.stem = "vārṣyāyaṇi") ∧ (a = "ṭhak" ∨ a = "cha"))) := by
  refine ⟨offerIff _ _ ?_,⟨test yamunda "cha",by decide⟩,
    ⟨test {yamunda with origin := .patronymic "phin"} "cha",by decide⟩⟩
  intro s a
  simp [phi,available_iff,and_assoc,and_left_comm,and_comm,or_comm]

private def phiTest (k a : String) :=
  test {yamunda with frame := {stem := k}} a

example :
    offer phi (phiTest "sauyāmāyani" "ṭhak") ∧
    offer phi (phiTest "vārṣyāyaṇi" "cha") ∧
    ¬ offer phi (phiTest "taikāyani" "cha") ∧
    ¬ offer phi (test {yamunda with censure := false} "ṭhak") := by decide

def twoSources : Choices := fun s =>
  whenTrue (s.sauvira && ["phāṇṭāhṛti","mimata"].contains s.frame.stem) ["ṇa","phiñ"]

-- coverage: 4.1.150 | exactTwoSources | For either named Sauvīra source grant ṇa and phiñ without censure as a condition.
-- reading: 4.1.150 | exactTwoSources | Kāśikā explicitly rejects a one-to-one pairing of these two stems and suffixes | Lexical key, Sauvīra designation and genitive descent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactTwoSources : RuleExact "4.1.150" (offer twoSources)
    (Grant (fun s a => (s.frame.stem = "phāṇṭāhṛti" ∨ s.frame.stem = "mimata") ∧
      s.sauvira = true ∧ (a = "phiñ" ∨ a = "ṇa"))) := by
  refine ⟨offerIff _ _ ?_,⟨test {site "mimata" with sauvira := true} "ṇa",by decide⟩,
    ⟨word "mimata" "phiñ",by decide⟩⟩
  intro s a
  simp [twoSources,available_iff,and_assoc,and_left_comm,and_comm,or_comm]

/-! ## Occupational terms and phiñ

At 152 use the stem as it stands before the retroflexion of s in
sena. The lexical key lakṣaṇa is tested as a whole. Worker denotes
an artisan such as a weaver in this use. The northern teachers give
an additional reading, without excluding the earlier ṇya. In the
comparison in 153 we also include the specific override from the
Śivādi entry takṣan. The later phiñ exception of 157 has its own
test. See [Nyāsa and Bālamanoramā on 152](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.152.htm)
and [153](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.153.htm).
-/

def terminal (s : Site) (k : String) :=
  match s.shape with
  | .single => s.frame.stem = k
  | .compound _ t | .preposedAffix _ t => t = k

theorem terminal_iff (s : Site) (k : String) : head s = k ↔ terminal s k := by
  cases h : s.shape <;> simp [head,terminal,h]

def profession (s : Site) :=
  head s == "sena" || s.frame.stem == "lakṣaṇa" || s.worker

def Profession (s : Site) := terminal s "sena" ∨ s.frame.stem = "lakṣaṇa" ∨ s.worker = true

theorem profession_iff (s : Site) : profession s = true ↔ Profession s := by
  simp [profession,Profession,terminal_iff,or_assoc]

private def craftsman (k : String) := {site k with worker := true}

-- coverage: 4.1.152 | exactProfession | Grant ṇya to sena-final stems, lakṣaṇa and words denoting artisans.
-- reading: 4.1.152 | exactProfession | Kāśikā with Nyāsa on terminal matching, a whole citation and a semantic class respectively | Genitive support, pre-retroflexion stem and structure, occupational sense and descent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactProfession : RuleExact "4.1.152"
    (offer (fun s => whenTrue (profession s) ["ṇya"]))
    (Grant (fun s a => Profession s ∧ a = "ṇya")) := by
  exact ⟨offerIff _ _ (by intros; simp [available_iff,profession_iff]),
    ⟨test (craftsman "rathakāra") "ṇya",by decide⟩,⟨word "kuru" "ṇya",by decide⟩⟩

def crafts : Choices := fun s =>
  whenTrue (profession s) ["ṇya", if s.frame.stem == "takṣan" then "aṇ" else "iñ"]

def CraftSpec : Condition := fun s a =>
  Profession s ∧ (a = "ṇya" ∨ (a = "iñ" ∧ s.frame.stem ≠ "takṣan") ∨
    (a = "aṇ" ∧ s.frame.stem = "takṣan"))

-- coverage: 4.1.153 | exactCrafts | Add iñ to ṇya on the 152 sources, replacing just the iñ branch by aṇ on takṣan.
-- reading: 4.1.153 | exactCrafts | Kāśikā's treatment of takṣan and coexisting northern and earlier grants, prior to 157 | Source structure, occupational meaning, lexical identity and related genitive | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactCrafts : RuleExact "4.1.153" (offer crafts) (Grant CraftSpec) := by
  refine ⟨offerIff _ _ ?_,⟨test (craftsman "takṣan") "aṇ",by decide⟩,
    ⟨test (craftsman "takṣan") "iñ",by decide⟩⟩
  intro s a
  by_cases h : s.frame.stem = "takṣan" <;>
    simp [crafts,CraftSpec,available_iff,h,profession_iff]

/-!
We use the inventory actually printed in Puṣpā at 154, not a
conflation of gaṇapāṭha editions. Aurasa is the kṣatriya entry,
and Kauravya derived by 172 shares that restriction. The same
spelling derived under 151 is kept distinct by the semantic analysis.
The special y of vṛṣa is shown after loss of the final vowel, before
grading, i.e. vṛṣ-y. This is the y of the stipulated formation, not
an ordinary intrinsic y of the original noun.
-/
def tika := ["tika","kitava","saṃjñā","bāla","śikhā","uras","śāṭya","saindhava",
  "yamunda","rūpya","grāmya","nīla","amitra","gaukakṣya","kuru","devaratha",
  "taitila","bhauriki","bhauliki","caupayata","caitayata","caiṭayata","śaikayata",
  "kṣaitayata","dhvājavata","candramas","śubha","gaṅgā","vareṇya","suyāman",
  "ārada","vahyakā","khalyā","lomakā","udanya","yajña"]

def tikaGrant : Plan := fun s =>
  let ordinary := if s.ksatriya then ["aurasa","kauravya"] ++ tika else tika
  update ordinary id "phiñ" s ++
    update ["vṛṣa"] (fun k => String.mk k.toList.dropLast ++ "y") "phiñ" s

def TikaSpec : Law := fun s f =>
  let k := s.frame.stem
  ((k ∈ tika ∨ (s.ksatriya = true ∧ (k = "aurasa" ∨ k = "kauravya"))) ∧
    f = (k,"phiñ")) ∨
  (k = "vṛṣa" ∧ f = ("vṛṣy","phiñ"))

-- coverage: 4.1.154 | exactTika | Grant phiñ to tikādi, testing the kṣatriya readings and providing the special y in the vṛṣa branch.
-- reading: 4.1.154 | exactTika | Puṣpā Kāśikā list with Nyāsa on aurasa and kauravya and the y-final treatment of vṛṣa | Genitive source, exact citation including lineage sense and proposed intermediate base | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactTika : RuleExact "4.1.154" (run tikaGrant) (Permits TikaSpec) := by
  refine ⟨planIff _ _ ?_,⟨altered "vṛṣa" "vṛṣy" "phiñ",by decide⟩,
    ⟨word "kauravya" "phiñ",by decide⟩⟩
  intro s f
  have h : String.mk "vṛṣa".toList.dropLast ++ "y" = "vṛṣy" := by decide
  by_cases he : s.frame.stem = "vṛṣa" <;> cases hs : s.ksatriya <;>
    simp [tikaGrant,TikaSpec,he,hs,update_iff,h,or_comm,or_assoc,or_left_comm]

def primary : Plan := fun s =>
  [("kosala","kausalya"),("karmāra","kārmārya")].filterMap fun p =>
    if s.frame.stem == p.1 then some (p.2,"phiñ") else none

-- coverage: 4.1.155 | exactPrimary | Derive directly from kosala and karmāra by substituting kausalya and kārmārya with phiñ.
-- reading: 4.1.155 | exactPrimary | Kāśikā on the primary lexical sources, using the pinned dental s against the alternate ś reading | Original source, genitive relation and candidate transformed base and affix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactPrimary : RuleExact "4.1.155" (run primary)
    (Permits (fun s f => (s.frame.stem = "kosala" ∧ f = ("kausalya","phiñ")) ∨
      (s.frame.stem = "karmāra" ∧ f = ("kārmārya","phiñ")))) := by
  refine ⟨planIff _ _ ?_,⟨altered "kosala" "kausalya" "phiñ",by decide⟩,
    ⟨word "kausalya" "phiñ",by decide⟩⟩
  intro s f
  by_cases h : s.frame.stem = "kosala" <;> by_cases g : s.frame.stem = "karmāra" <;>
    simp [primary,h,g] <;> contradiction

def twoAn : Choices := fun s =>
  whenTrue (two s.sounds && [Origin.patronymic "aṇ",.other "aṇ"].contains s.origin) ["phiñ"]

private def kartra := {site "kārtra" with
  sounds := [.consonant "k",.vowel "ā",.consonant "r",.consonant "t",.consonant "r",.vowel "a"]
  origin := .patronymic "aṇ"}

-- coverage: 4.1.156 | exactTwoAn | A two-vowel base ending in the affix aṇ takes phiñ.
-- reading: 4.1.156 | exactTwoAn | Kāśikā on aṇ as a morphological termination and the vowel count of the whole source | Segmented sounds, immediate affix identity and dependent genitive | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactTwoAn : RuleExact "4.1.156" (offer twoAn)
    (Grant (fun s a => Two s.sounds ∧
      (s.origin = .patronymic "aṇ" ∨ s.origin = .other "aṇ") ∧ a = "phiñ")) := by
  exact ⟨offerIff _ _ (by intros; simp [twoAn,available_iff,two_iff,and_assoc]),
    ⟨test kartra "phiñ",by decide⟩,⟨test {kartra with origin := .simple} "phiñ",by decide⟩⟩

/-! A 157 query asks whether the northern school adds a phiñ route
at this source. The prior list contains the other available derivations
before the northern competition. On 152 sources the independent ṇya
is also recovered directly. The earlier northern iñ from 153 loses to
phiñ by priority, as explained in
[Nyāsa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.157.htm).
This applies to the whole overlapping 153 class. A regular iñ on a
different source such as āmragupta survives on declining the northern
route. The kuk operations below apply within the northern branch. -/
def vrddhaSource (s : Site) := s.vrddha && !s.gotra

structure North where
  q : Query
  previous : List Form

def surviving (s : Site) (prior : List Form) :=
  if profession s then (s.frame.stem,"ṇya") :: prior.filter (fun f => f.2 != "iñ")
  else prior

def north (x : North) :=
  run (fun s =>
    if vrddhaSource s then (s.frame.stem,"phiñ") :: surviving s x.previous else []) x.q

def NorthSpec (x : North) :=
  Permits (fun s f => s.vrddha = true ∧ s.gotra = false ∧
    ((f.1 = s.frame.stem ∧ f.2 = "phiñ") ∨
      (Profession s ∧ f.1 = s.frame.stem ∧ f.2 = "ṇya") ∨
      (f ∈ x.previous ∧ (Profession s → f.2 ≠ "iñ")))) x.q

-- coverage: 4.1.157 | exactNorth | Vṛddha non-gotra offers northern phiñ. In the 153 overlap this replaces iñ while preserving ṇya.
-- reading: 4.1.157 | exactNorth | Kāśikā and Nyāsa on northern formation and the nāpita competition before kuk | Technical vṛddha and gotra, 152 lexical and occupational analysis, genitive link and prior proposals | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.157.htm
theorem exactNorth : RuleExact "4.1.157" north NorthSpec := by
  let mango := {site "āmragupta" with vrddha := true}
  refine ⟨?_,⟨⟨test mango "phiñ",[("āmragupta","iñ")]⟩,by decide +revert⟩,
    ⟨⟨test {mango with gotra := true} "phiñ",[]⟩,by decide +revert⟩⟩
  intro x
  apply planIff
  rintro s ⟨b,a⟩
  by_cases c : Profession s <;>
    simp [vrddhaSource,surviving,profession_iff,c,and_assoc]

/-- This exclusion is independent of which occurrences of iñ the
earlier menu recorded. -/
theorem overlap_excludes_in (x : North) (h : Profession x.q.site)
    (ha : x.q.form.2 = "iñ") : north x = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  rcases ((exactNorth.iff_spec x).mp e).2.2.2.2 with p | p | p
  · exact (show "iñ" ≠ "phiñ" by decide) (ha.symm.trans p.2)
  · exact (show "iñ" ≠ "ṇya" by decide) (ha.symm.trans p.2.2)
  · exact p.2 h ha

example :
    let n := {craftsman "nāpita" with vrddha := true}
    let old := attach crafts n
    offer crafts (test n "iñ") = true ∧
    north ⟨test n "phiñ",old⟩ = true ∧ north ⟨test n "iñ",old⟩ = false ∧
    north ⟨test n "ṇya",old⟩ = true ∧
    north ⟨test {site "āmragupta" with vrddha := true} "iñ",[("āmragupta","iñ")]⟩ = true := by
  decide


/-! The list in 158 does not inherit the two tests on vṛddha and
gotra. It requires kuk when the northern branch is taken. Carmin
and varmin also lose n. The previous grants on declination can
differ by entry, e.g. ḍhak on laṅkā and aṇ on the two stems in
-in. See also [Padamañjarī](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/चतुर्थोऽध्यायः/प्रथमः_पादः).
The optionality of kuk at 159 instead produces three routes. -/

def ordinaryKuk := ["vākina","gāredha","kārkaṭya","kāka","laṅkā"]
def loseN := ["carmin","varmin"]

def northernKuk (x : North) :=
  run (fun s =>
    let k := s.frame.stem
    let b := if loseN.contains k then String.mk k.toList.dropLast else k
    if (ordinaryKuk ++ loseN).contains k then (b ++ "k","phiñ") :: x.previous else []) x.q

def NorthernKukSpec (x : North) :=
  Permits (fun s f =>
    let k := s.frame.stem
    (k ∈ ordinaryKuk ∨ k = "carmin" ∨ k = "varmin") ∧
      (f ∈ x.previous ∨
        (f.2 = "phiñ" ∧ ((k = "carmin" ∧ f.1 = "carmik") ∨
          (k = "varmin" ∧ f.1 = "varmik") ∨
          (k ≠ "carmin" ∧ k ≠ "varmin" ∧ f.1 = k ++ "k"))))) x.q

-- coverage: 4.1.158 | exactVakina | Apply kuk with northern phiñ throughout vākinādi, deleting n on carmin and varmin and preserving independent alternatives.
-- reading: 4.1.158 | exactVakina | Kāśikā including the gaṇasūtra and optional northern route even beyond the scope of 157 | Descent frame, one of the lexical sources or a control and independently granted earlier proposals | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactVakina : RuleExact "4.1.158" northernKuk NorthernKukSpec := by
  refine ⟨?_,⟨⟨altered "varmin" "varmik" "phiñ",[("varmin","aṇ")]⟩,by decide⟩,
    ⟨⟨altered "carmin" "carmink" "phiñ",[("carmin","aṇ")]⟩,by decide⟩⟩
  intro x
  apply planIff
  rintro s ⟨b,a⟩
  have h : "carmin" ≠ "varmin" := by decide
  have hc : String.mk "carmin".toList.dropLast ++ "k" = "carmik" := by decide
  have hv : String.mk "varmin".toList.dropLast ++ "k" = "varmik" := by decide
  by_cases c : s.frame.stem = "carmin" <;> by_cases v : s.frame.stem = "varmin" <;>
    simp [loseN,c,v,h,Ne.symm h,hc,hv,or_comm,and_comm]

def putra : Plan := fun s =>
  let k := s.frame.stem
  if vrddhaSource s && head s == "putra" then
    [(k ++ "k","phiñ"),(k,"phiñ"),(k,"iñ")] else []

def PutraSpec : Law := fun s f =>
  s.vrddha = true ∧ s.gotra = false ∧ terminal s "putra" ∧
    ((f.1 = s.frame.stem ∧ f.2 = "iñ") ∨
      (f.2 = "phiñ" ∧ (f.1 = s.frame.stem ∨ f.1 = s.frame.stem ++ "k")))

private def son := {site "gārgīputra" with shape := .compound "gārgī" "putra", vrddha := true}

-- coverage: 4.1.159 | exactSon | For vṛddha non-gotra bases in putra give northern phiñ with or without kuk and the regular iñ without kuk.
-- reading: 4.1.159 | exactSon | Kāśikā triple outcome retaining both restrictions from 157 | Genitive relation, compound cut, technical vṛddha and gotra, proposed base and suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactSon : RuleExact "4.1.159" (run putra) (Permits PutraSpec) := by
  refine ⟨planIff _ _ ?_,⟨⟨son,1,("gārgīputrak","phiñ")⟩,by decide⟩,
    ⟨⟨son,1,("gārgīputrak","iñ")⟩,by decide⟩⟩
  rintro s ⟨b,a⟩
  simp [putra,PutraSpec,vrddhaSource,terminal_iff,and_or_left,and_assoc,and_comm,and_left_comm,
    or_assoc,or_comm,or_left_comm]

example : run putra (test son "phiñ") ∧ run putra (test son "iñ") := by decide

def human (x : Independent) :=
  x.meaning == .className &&
    (update ["manu"] (· ++ "ṣ") "añ" (site x.stem) ++
     update ["manu"] (· ++ "ṣ") "yat" (site x.stem)).contains x.result

-- coverage: 4.1.161 | exactHuman | Derive the class name with ṣuk and either añ or yat from manu, excluding a mere patronymic.
-- reading: 4.1.161 | exactHuman | Kāśikā separates the class meaning of mānuṣa and manuṣya from descent | Intended denotation of the whole and the marked formation before grading | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactHuman : RuleExact "4.1.161" human
    (fun x => x.stem = "manu" ∧ x.meaning = .className ∧
      x.result.1 = "manuṣ" ∧ (x.result.2 = "yat" ∨ x.result.2 = "añ")) := by
  refine ⟨?_,⟨⟨"manu",.className,("manuṣ","yat")⟩,by decide⟩,
    ⟨⟨"manu",.descendant,("manuṣ","añ")⟩,by decide⟩⟩
  rintro ⟨k,r,b,a⟩
  have ha : "manu" ++ "ṣ" = "manuṣ" := by decide
  by_cases h : k = "manu" <;> simp [human,update_iff,site,h,ha,and_or_left,or_comm]

/-! ## Generations and speech intent

The distance counts edges along the chosen descent relation. When no
such relation is intended we use none, even if the person is someone's
grandchild on a different analysis. The roster describes relatives of
the referent, including all applicable forebears on the line, their
living status, and collateral kin. Birth order is compared by age and
place in kinship by rank, with larger numbers for seniors. We take
sapinda membership from the separate seven-generation kinship analysis.
At 164 we use the age interpretation and the pair of brothers in the
[Kāśikā and Bālamanoramā](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.164.htm).
At 165 the additional relative is other than a brother. The repeated
jīvati now tests the referent too, and seniority is twofold, as in
[Nyāsa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.165.htm).

Outputs are grades in the sense of FamilyNames, before the subsequent
feminine treatment under 4.1.94. Where multiple independent grounds
for youth exist, declining 165 leaves the earlier determination intact.
The vṛddha of 166 denotes gotra in another terminology. It does not
test the vowel of a word. -/

open FamilyNames (Grade)

inductive Relation where
  | forebear | sibling | other
  deriving DecidableEq

structure Relative where
  connection : Relation
  male : Bool
  alive : Bool
  age : Nat
  rank : Nat
  sapinda : Bool

structure Pedigree where
  distance : Option Nat
  male : Bool
  alive : Bool
  age : Nat
  rank : Nat
  roster : List Relative

structure Classification where
  kin : Pedigree
  result : Grade

def reaches (p : Pedigree) (n : Nat) := decide (n ≤ p.distance.getD 0)

def Later (p : Pedigree) (n : Nat) := ∃ m, p.distance = some (n + m)

private theorem distance_iff (p : Pedigree) (n : Nat) :
    reaches p (n+1) ↔ Later p (n+1) := by
  cases h : p.distance with
  | none => simp [reaches,Later,h]
  | some v =>
    simp [reaches,Later,h]
    constructor
    · intro le
      exact ⟨v - (n + 1), by omega⟩
    · rintro ⟨m,hm⟩
      omega

private def third : Pedigree := ⟨some 2,true,true,23,2,[]⟩
private def fourth : Pedigree := {third with distance := some 3}

def basicAge (x : Classification) :=
  (if reaches x.kin 2 then [Grade.gotra] else []).contains x.result

-- coverage: 4.1.162 | exactGrandchild | Give gotra from the grandchild onward relative to the ancestor in the intended descent relation.
-- reading: 4.1.162 | exactGrandchild | Kāśikā relative use of apatya before special yuvan designations | Number of descent edges on the intended line if any and proposed grade | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactGrandchild : RuleExact "4.1.162" basicAge
    (fun x => Later x.kin 2 ∧ x.result = .gotra) := by
  refine ⟨?_,⟨⟨third,.gotra⟩,by decide⟩,
    ⟨⟨{third with distance := some 1},.gotra⟩,by decide⟩⟩
  intro x
  have h := distance_iff x.kin 1
  simp [basicAge,h]

def lineal (r : Relative) := r.alive && r.connection == .forebear

def olderBrother (p : Pedigree) (r : Relative) :=
  r.alive && r.connection == .sibling && r.male && decide (p.age < r.age)

def Forebear (p : Pedigree) :=
  ∃ r ∈ p.roster, r.alive = true ∧ r.connection = .forebear

def Brother (p : Pedigree) :=
  p.male = true ∧ ∃ r ∈ p.roster,
    r.alive = true ∧ r.connection = .sibling ∧ r.male = true ∧ p.age < r.age

def lineAlive (p : Pedigree) := p.roster.any lineal
def seniorBrother (p : Pedigree) := p.male && p.roster.any (olderBrother p)

theorem line_iff (p : Pedigree) : lineAlive p = true ↔ Forebear p := by
  simp [lineAlive,Forebear,lineal]

theorem senior_iff (p : Pedigree) : seniorBrother p = true ↔ Brother p := by
  simp [seniorBrother,Brother,olderBrother,and_assoc]

def exclusive (cause : Pedigree → Bool) (x : Classification) :=
  let p := x.kin
  (if reaches p 3 ∧ cause p then [Grade.young] else []).contains x.result

def ExclusiveSpec (why : Pedigree → Prop) (x : Classification) :=
  Later x.kin 3 ∧ why x.kin ∧ x.result = .young

private theorem exclusive_iff (cause : Pedigree → Bool) (why : Pedigree → Prop)
    (h : ∀ p, cause p = true ↔ why p) (x : Classification) :
    exclusive cause x = true ↔ ExclusiveSpec why x := by
  have d := distance_iff x.kin 2
  simp [exclusive,ExclusiveSpec,d,h,and_assoc]

private def father : Relative := ⟨.forebear,true,true,55,3,true⟩

-- coverage: 4.1.163 | exactForebear | A living direct forebear gives exclusively yuvan from the fourth generation inclusive.
-- reading: 4.1.163 | exactForebear | Kāśikā takes pautraprabhṛti in the genitive and tu as exclusion of gotra | Intended descent distance and roster recording kin relationships and living status | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactForebear : RuleExact "4.1.163" (exclusive lineAlive)
    (ExclusiveSpec Forebear) := by
  exact ⟨exclusive_iff _ _ line_iff,
    ⟨⟨{fourth with roster := [father]},.young⟩,by decide⟩,
    ⟨⟨{third with roster := [father]},.young⟩,by decide⟩⟩

private def sibling : Relative := ⟨.sibling,true,true,27,2,true⟩

-- coverage: 4.1.164 | exactSenior | A living elder brother independently makes his younger brother yuvan from the fourth generation.
-- reading: 4.1.164 | exactSenior | Kāśikā and Bālamanoramā with jyāyas by age even when the direct ancestors are dead | Descent distance, sibling relationship, sexes, ages and living status | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.164.htm
theorem exactSenior : RuleExact "4.1.164" (exclusive seniorBrother)
    (ExclusiveSpec Brother) := by
  exact ⟨exclusive_iff _ _ senior_iff,
    ⟨⟨{fourth with roster := [sibling]},.young⟩,by decide⟩,
    ⟨⟨{fourth with roster := [{sibling with age := 20}]},.young⟩,by decide⟩⟩

def seniorKin (p : Pedigree) (r : Relative) :=
  r.sapinda && r.alive && !(r.connection == .sibling && r.male) &&
    decide (p.rank < r.rank) && decide (p.age < r.age)

def SeniorKin (p : Pedigree) :=
  ∃ r ∈ p.roster, r.sapinda = true ∧ r.alive = true ∧
    (r.connection ≠ .sibling ∨ r.male = false) ∧ p.rank < r.rank ∧ p.age < r.age

def priorAge (p : Pedigree) : Grade :=
  if lineAlive p || seniorBrother p then .young else .gotra

def collateral (x : Classification) :=
  let p := x.kin
  (if reaches p 3 ∧ p.alive ∧ p.roster.any (seniorKin p) then
    [Grade.young,priorAge p] else []).contains x.result

def CollateralSpec (x : Classification) :=
  let p := x.kin
  Later p 3 ∧ p.alive = true ∧ SeniorKin p ∧
    (x.result = .young ∨ (x.result = .gotra ∧ ¬ Forebear p ∧ ¬ Brother p))

private def uncle : Relative := ⟨.other,true,true,56,3,true⟩

-- coverage: 4.1.165 | exactSapinda | For living descendants from the fourth generation a living non-brother sapiṇḍa senior in rank and age adds optional yuvan.
-- reading: 4.1.165 | exactSapinda | Kāśikā and Nyāsa on both uses of jīvati and two axes of seniority, preserving prior mandatory yuvan on declining | Roster, traditional sapiṇḍa membership, kinship rank, ages, sex and descent distance | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.165.htm
theorem exactSapinda : RuleExact "4.1.165" collateral CollateralSpec := by
  refine ⟨?_,⟨⟨{fourth with roster := [uncle]},.gotra⟩,by decide⟩,
    ⟨⟨{fourth with alive := false, roster := [uncle]},.young⟩,by decide⟩⟩
  rintro ⟨p,g⟩
  have d := distance_iff p 2
  have a : p.roster.any (seniorKin p) = true ↔ SeniorKin p := by
    simp [seniorKin,SeniorKin,and_assoc]
  by_cases hf : Forebear p <;> by_cases hb : Brother p <;>
    simp [collateral,CollateralSpec,priorAge,line_iff,senior_iff,d,a,hf,hb,and_assoc]

example :
    collateral ⟨{fourth with roster := [uncle]},.young⟩ ∧
    ¬ collateral ⟨{fourth with roster := [uncle,father]},.gotra⟩ ∧
    ¬ collateral ⟨{fourth with roster := [{uncle with rank := 1}]},.young⟩ := by decide

inductive Tone where
  | praise | blame | plain
  deriving DecidableEq

structure Usage where
  previous : Grade
  tone : Tone
  chosen : Grade

def changeGrade (fromGrade toGrade : Grade) (intent : Tone) (x : Usage) :=
  (if (x.tone,x.previous) == (intent,fromGrade) then
      [x.previous,toGrade] else []).contains x.chosen

-- coverage: 4.1.166 | exactHonor | In honor of a gotra referent allow reclassification as yuvan or retention of gotra.
-- reading: 4.1.166 | exactHonor | Kāśikā on vṛddha as the older name for gotra and on carried optionality | Prior grade from the kinship analysis and intended communicative force | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactHonor : RuleExact "4.1.166" (changeGrade .gotra .young .praise)
    (fun x => x.previous = .gotra ∧ x.tone = .praise ∧
      (x.chosen = .young ∨ x.chosen = .gotra)) := by
  refine ⟨?_,⟨⟨.gotra,.praise,.young⟩,by decide⟩,⟨⟨.gotra,.plain,.young⟩,by decide⟩⟩
  intro x
  by_cases h : x.previous = .gotra <;> simp [changeGrade,h,or_comm]

-- coverage: 4.1.167 | exactBlame | When censuring a yuvan referent allow withdrawal to gotra alongside retention of yuvan.
-- reading: 4.1.167 | exactBlame | Kāśikā on optional loss of the young designation and restoration of gotra | Prior grade and intended communicative force | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactBlame : RuleExact "4.1.167" (changeGrade .young .gotra .blame)
    (fun x => x.previous = .young ∧ x.tone = .blame ∧
      (x.chosen = .gotra ∨ x.chosen = .young)) := by
  refine ⟨?_,⟨⟨.young,.blame,.gotra⟩,by decide⟩,⟨⟨.young,.praise,.gotra⟩,by decide⟩⟩
  intro x
  by_cases h : x.previous = .young <;> simp [changeGrade,h,or_comm]

/-! ## Territorial names

For offspring a kṣatriya designation must also occur as a country
name. The supplement under 168, repeated by the Kāśikā through
173, treats the king of a country with the corresponding kṣatriya
name like an offspring. For that branch we require the country sense
of the genitive and the ruler sense of its head. We interpret the
possessive paraphrase through the same grammatical construction.
One may supply any number of names in the two lexicons. Names with
no territorial use and personal uses referring to e.g. a brahmin
are distinguished.

Each theorem characterizes one affix proposal before wider
competition. 169 is treated explicitly as a restoration overriding
171, with its two names excluded from that proposal. The extra
ḍyaṇ prescription for pāṇḍu is outside the numbered rules. -/

structure Territory where
  q : Query
  landNames : List String
  warriorNames : List String
  denotesLand : Bool := false
  headIsKing : Bool := false

def localUse (x : Territory) :=
  let s := x.q.site
  let f := s.frame
  x.landNames.contains f.stem &&
    ((f.sense == .offspring && s.ksatriya) ||
      (f.sense == .possession && x.denotesLand && x.headIsKing &&
        x.warriorNames.contains f.stem))

def SourceUse (x : Territory) :=
  let f := x.q.site.frame
  f.stem ∈ x.landNames ∧
    ((f.sense = .offspring ∧ x.q.site.ksatriya = true) ∨
      (f.sense = .possession ∧ x.denotesLand = true ∧ x.headIsKing = true ∧
       f.stem ∈ x.warriorNames))

def asDescent (x : Territory) : Query :=
  {x.q with site := {x.q.site with frame := {x.q.site.frame with sense := .offspring}}}

def regional (p : Choices) (x : Territory) := localUse x && offer p (asDescent x)

def RegionalSpec (c : Condition) (x : Territory) := SourceUse x ∧ Grant c (asDescent x)

private theorem regional_iff (p : Choices) (c : Condition)
    (h : ∀ s a, a ∈ p s ↔ c s a) (x : Territory) :
    regional p x = true ↔ RegionalSpec c x := by
  have hs : localUse x = true ↔ SourceUse x := by
    simp [localUse,SourceUse,and_assoc]
  simp [regional,RegionalSpec,hs,offerIff p c h]

private def nation (s : Site) (a : String) : Territory :=
  { q := test {s with ksatriya := true} a, landNames := [s.frame.stem], warriorNames := [s.frame.stem] }

private def ruler (k a : String) : Territory :=
  { q := test {frame := {stem := k,sense := .possession}} a
    landNames := [k], warriorNames := [k], denotesLand := true, headIsKing := true }

def country : Choices := fun _ => ["añ"]

-- coverage: 4.1.168 | exactTerritory | Offer añ for a kṣatriya's descendant under a country name and for the king of the corresponding territory.
-- reading: 4.1.168 | exactTerritory | Kāśikā including the ruler extension before local exceptions | Genitive analysis, country and kṣatriya names, meanings of source and head | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactTerritory : RuleExact "4.1.168" (regional country)
    (RegionalSpec (fun _ a => a = "añ")) := by
  exact ⟨regional_iff _ _ (by intros; simp [country]),
    ⟨nation (site "pañcāla") "añ",by decide⟩,
    ⟨{nation (site "pañcāla") "añ" with q := word "pañcāla" "añ"},by decide⟩⟩

example : regional country (ruler "pañcāla" "añ") ∧
    ¬ regional country {ruler "pañcāla" "añ" with warriorNames := []} := by decide

def restored := ["sālveya","gāndhāri"]

-- coverage: 4.1.169 | exactRestore | Reinstate añ for sālveya and gāndhāri in the territorial descent and ruler construction.
-- reading: 4.1.169 | exactRestore | Kāśikā reinstatement over the vṛddha exception in 171 | Shared territorial analysis and lexeme identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactRestore : RuleExact "4.1.169" (regional (fromKeys restored ["añ"]))
    (RegionalSpec (fun s a =>
      (s.frame.stem = "sālveya" ∨ s.frame.stem = "gāndhāri") ∧ a = "añ")) := by
  exact ⟨regional_iff _ _ (by intros; simp [fromKeys,restored,available_iff]),
    ⟨ruler "gāndhāri" "añ",by decide⟩,⟨ruler "gāndhāri" "ñyaṅ",by decide⟩⟩

def magadha : Choices := fun s =>
  whenTrue (two s.sounds || ["magadha","kaliṅga","sūramasa"].contains s.frame.stem) ["aṇ"]

private def anga := {site "aṅga" with
  sounds := [.vowel "a",.consonant "ṅ",.consonant "g",.vowel "a"]}

-- coverage: 4.1.170 | exactMagadha | Offer aṇ instead of añ after two-vowel sources and magadha, kaliṅga or sūramasa in the territorial construction.
-- reading: 4.1.170 | exactMagadha | Kāśikā with both the descendant and ruler uses | Territorial analysis, vowel segmentation and normalized lexical key | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactMagadha : RuleExact "4.1.170" (regional magadha)
    (RegionalSpec (fun s a =>
      (Two s.sounds ∨ s.frame.stem = "magadha" ∨ s.frame.stem = "kaliṅga" ∨
        s.frame.stem = "sūramasa") ∧ a = "aṇ")) := by
  exact ⟨regional_iff _ _ (by intros; simp [magadha,two_iff,available_iff]),
    ⟨nation anga "aṇ",by decide⟩,⟨nation anga "añ",by decide⟩⟩

def kosala : Choices := fun s =>
  whenTrue (!restored.contains s.frame.stem &&
    (s.vrddha || finalI s.sounds || ["kosala","ajāda"].contains s.frame.stem)) ["ñyaṅ"]

def KosalaSpec : Condition := fun s a =>
  s.frame.stem ≠ "sālveya" ∧ s.frame.stem ≠ "gāndhāri" ∧
    (s.vrddha = true ∨ FinalI s.sounds ∨ s.frame.stem = "kosala" ∨ s.frame.stem = "ajāda") ∧
    a = "ñyaṅ"

private def avanti := {site "avanti" with
  sounds := [.vowel "a",.consonant "v",.vowel "a",.consonant "n",.consonant "t",.vowel "i"]}

-- coverage: 4.1.171 | exactKosala | Offer ñyaṅ after vṛddha, short-i-final, kosala and ajāda territorial sources except the restored añ pair.
-- reading: 4.1.171 | exactKosala | Kāśikā on short i and reinstatement in 169 with the ruler extension | Territorial analysis, vṛddha, segmental ending and lexical identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactKosala : RuleExact "4.1.171" (regional kosala) (RegionalSpec KosalaSpec) := by
  refine ⟨regional_iff _ _ ?_,⟨nation avanti "ñyaṅ",by decide⟩,
    ⟨nation {site "sālveya" with vrddha := true} "ñyaṅ",by decide⟩⟩
  intro s a
  simp [kosala,KosalaSpec,restored,available_iff,final_iff,and_assoc,or_assoc]

def kuru : Choices := fun s =>
  whenTrue (s.frame.stem == "kuru" || s.sounds.head? == some (.consonant "n")) ["ṇya"]

-- coverage: 4.1.172 | exactKuru | Offer ṇya after kuru or an n-initial territorial source for a descendant or ruler.
-- reading: 4.1.172 | exactKuru | Kāśikā reads nādi as initial dental n | Territorial analysis and independently segmented source | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactKuru : RuleExact "4.1.172" (regional kuru) (RegionalSpec (fun s a =>
    (s.frame.stem = "kuru" ∨ ∃ t, s.sounds = .consonant "n" :: t) ∧ a = "ṇya")) := by
  refine ⟨regional_iff _ _ ?_,⟨ruler "kuru" "ṇya",by decide⟩,
    ⟨nation avanti "ṇya",by decide⟩⟩
  intro s a
  cases h : s.sounds <;> simp [kuru,available_iff,h]

def salvaParts := ["udumbara","tilakhala","madrakāra","yugandhara","bhuliṅga","śaradaṇḍa"]

def pratyagratha := fromKeys (salvaParts ++ ["pratyagratha","kalakūṭa","aśmaka"]) ["iñ"]

-- coverage: 4.1.173 | exactSalva | Offer iñ for the six Sālva divisions or pratyagratha, kalakūṭa and aśmaka under territorial descent or kingship.
-- reading: 4.1.173 | exactSalva | Kāśikā including the six names in the verse on Sālva divisions | Territorial analysis and lexical key of the source | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactSalva : RuleExact "4.1.173" (regional pratyagratha)
    (RegionalSpec (fun s a =>
      (s.frame.stem ∈ salvaParts ∨ s.frame.stem = "pratyagratha" ∨
       s.frame.stem = "kalakūṭa" ∨ s.frame.stem = "aśmaka") ∧ a = "iñ")) := by
  exact ⟨regional_iff _ _ (by intros; simp [pratyagratha,fromKeys,available_iff]),
    ⟨ruler "udumbara" "iñ",by decide⟩,⟨ruler "kuru" "iñ",by decide⟩⟩


/-! ## Assigning the technical name and deleting a suffix

A Derivative records which derivation was selected after any
competition. Its citation, proposed marked suffix and granting rule
are part of its history. Recheck each of the six territorial
proposals above, rather than recognizing a suffix by its spelling.
The question at 174 specifically asks for a designation by 174.
For subsequent feminine loss we also include independent grants by
[5.3.119](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.119.htm).
Of that series, only the pair under 5.3.117 has whole exponent a.
The other input classes are distinguished even if spelling agrees.
A fifth-chapter history is supplied by the earlier derivation of
that occurrence, including its lexical analysis. We do not rederive
that history in this file. -/

inductive Authority where
  | country | restored | magadha | kosala | kuru | salva
  | fifth (rule : Nat) | other
  deriving DecidableEq

structure Derivative where
  grant : Authority
  input : Territory

def Derivative.suffix (d : Derivative) := d.input.q.form.2
def Derivative.stem (d : Derivative) := d.input.q.site.frame.stem

def confirmed (d : Derivative) :=
  match d.grant with
  | .country => regional country d.input
  | .restored => regional (fromKeys restored ["añ"]) d.input
  | .magadha => regional magadha d.input
  | .kosala => regional kosala d.input
  | .kuru => regional kuru d.input
  | .salva => regional pratyagratha d.input
  | _ => false

def Chartered (d : Derivative) : Prop :=
  match d.grant with
  | .country => RegionalSpec (fun _ a => a = "añ") d.input
  | .restored => RegionalSpec (fun s a =>
      (s.frame.stem = "sālveya" ∨ s.frame.stem = "gāndhāri") ∧ a = "añ") d.input
  | .magadha => RegionalSpec (fun s a =>
      (Two s.sounds ∨ s.frame.stem = "magadha" ∨ s.frame.stem = "kaliṅga" ∨
        s.frame.stem = "sūramasa") ∧ a = "aṇ") d.input
  | .kosala => RegionalSpec KosalaSpec d.input
  | .kuru => RegionalSpec (fun s a =>
      (s.frame.stem = "kuru" ∨ ∃ t, s.sounds = .consonant "n" :: t) ∧ a = "ṇya") d.input
  | .salva => RegionalSpec (fun s a =>
      (s.frame.stem ∈ salvaParts ∨ s.frame.stem = "pratyagratha" ∨
       s.frame.stem = "kalakūṭa" ∨ s.frame.stem = "aśmaka") ∧ a = "iñ") d.input
  | _ => False

theorem confirmed_iff (d : Derivative) : confirmed d = true ↔ Chartered d := by
  rcases d with ⟨g,x⟩
  cases g <;> simp only [confirmed,Chartered,exactTerritory.iff_spec,exactRestore.iff_spec,
    exactMagadha.iff_spec,exactKosala.iff_spec,exactKuru.iff_spec,exactSalva.iff_spec,
    Bool.false_eq_true]

inductive Label where
  | tadraja | other
  deriving DecidableEq

structure Designation where
  d : Derivative
  marked : Nat × String × Label

def assign (x : Designation) :=
  let d := x.d
  let event := (d.input.q.source,d.suffix,Label.tadraja)
  (if confirmed d then [event] else []).contains x.marked

def Assigned (x : Designation) :=
  Chartered x.d ∧ x.marked.1 = x.d.input.q.source ∧
    x.marked.2.1 = x.d.suffix ∧ x.marked.2.2 = .tadraja

private def kamb : Derivative := ⟨.country,nation (site "kamboja") "añ"⟩

-- coverage: 4.1.174 | exactTadraja | Assign tadrāja to the particular suffix occurrence licensed in the six-rule territorial series.
-- reading: 4.1.174 | exactTadraja | Kāśikā limits te to the grants since 168, excluding identical earlier suffixes | Recorded granting rule, selected formation with frame and actual proposed designation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactTadraja : RuleExact "4.1.174" assign Assigned := by
  refine ⟨?_,⟨⟨kamb,(1,"añ",.tadraja)⟩,by decide⟩,
    ⟨⟨{kamb with grant := .other},(1,"añ",.tadraja)⟩,by decide⟩⟩
  rintro ⟨d,i,a,l⟩
  simp [assign,Assigned,confirmed_iff]

/-- The result is the residual morphological sequence. Keep the complete
base and the following sequence unchanged. The result of a prohibition
retains the suffix, with its markers. Feminine morphology such as ṅīṣ
is independent, and can still apply after this step. -/
structure Loss where
  d : Derivative
  feminine : Bool
  easternKsatriya : Bool
  following : List String
  result : List String

def perform (trigger : Loss → Bool) (retain : Bool) (x : Loss) :=
  let body := x.d.stem :: ((if retain then [x.d.suffix] else []) ++ x.following)
  trigger x && x.result == body

def Delete (whenLuk : Loss → Prop) (x : Loss) :=
  whenLuk x ∧ x.result = x.d.stem :: x.following

def kamboja (x : Loss) :=
  confirmed x.d && x.d.grant == .country && x.d.stem == "kamboja"

-- coverage: 4.1.175 | exactKamboja | Delete territorial añ from kamboja irrespective of gender, preserving the surrounding sequence.
-- reading: 4.1.175 | exactKamboja | Kāśikā on 168 as the source of añ, with the wider colādi supplement separate | Territorial derivation history, citation and remaining morphology | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactKamboja : RuleExact "4.1.175" (perform kamboja false)
    (Delete (fun x => Chartered x.d ∧ x.d.grant = .country ∧ x.d.stem = "kamboja")) := by
  refine ⟨?_,⟨⟨kamb,false,false,["su"],["kamboja","su"]⟩,by decide⟩,
    ⟨⟨kamb,false,false,[],["kamboja","añ"]⟩,by decide⟩⟩
  intro x
  simp [perform,kamboja,Delete,confirmed_iff,and_assoc]

def threeLuk (x : Loss) :=
  x.feminine && confirmed x.d &&
    [("avanti",Authority.kosala),("kunti",.kosala),("kuru",.kuru)].contains (x.d.stem,x.d.grant)

def ThreeSpec (x : Loss) :=
  x.feminine = true ∧ Chartered x.d ∧
    (((x.d.stem = "avanti" ∨ x.d.stem = "kunti") ∧ x.d.grant = .kosala) ∨
      (x.d.stem = "kuru" ∧ x.d.grant = .kuru))

private def avantya : Derivative := ⟨.kosala,nation avanti "ñyaṅ"⟩

-- coverage: 4.1.176 | exactThree | In the feminine delete territorial ñyaṅ after avanti or kunti and ṇya after kuru.
-- reading: 4.1.176 | exactThree | Kāśikā specifies which of the tadrāja suffixes is removed after each base | Recorded territorial grant and denotation of the derivative, independent of the grammatical gender of the source | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactThree : RuleExact "4.1.176" (perform threeLuk false) (Delete ThreeSpec) := by
  refine ⟨?_,⟨⟨avantya,true,false,[],["avanti"]⟩,by decide⟩,
    ⟨⟨avantya,false,false,[],["avanti"]⟩,by decide⟩⟩
  intro x
  simp [perform,threeLuk,Delete,ThreeSpec,confirmed_iff,and_assoc,or_and_right,or_assoc]


/-! The t in ataḥ clarifies the whole short-a affix. Testing the
last vowel alone would wrongly remove, for example, ñyaṅ in the
ambaṣṭha formation. In 178 take the two lists exactly as in the
Puṣpā text, including karūṣa and the two different entries vārteya
and dhārteya. Compare the variant spellings in the
[other transmission](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.178.htm),
where the heading and body can also differ in numbering. The eastern
ksatriya classification is geographical and supplied independently
of the two enumerations. -/

def wholeA (x : Loss) :=
  x.feminine && (confirmed x.d || x.d.grant == .fifth 117) &&
    ["aṇ","añ"].contains x.d.suffix

def WholeASpec (x : Loss) :=
  x.feminine = true ∧
    (Chartered x.d ∨ x.d.grant = .fifth 117) ∧
    (x.d.suffix = "añ" ∨ x.d.suffix = "aṇ")

theorem whole_iff (x : Loss) : wholeA x = true ↔ WholeASpec x := by
  simp [wholeA,WholeASpec,confirmed_iff,and_assoc,or_comm]

private def donated (k a : String) : Derivative :=
  ⟨.fifth 117,{q := word k a, landNames := [], warriorNames := []}⟩

private def madra : Derivative :=
  ⟨.magadha,nation {site "madra" with
    sounds := [.consonant "m",.vowel "a",.consonant "d",.consonant "r",.vowel "a"]} "aṇ"⟩

-- coverage: 4.1.177 | exactShortA | Before the veto, delete the entire short-a tadrāja affix in the feminine, including aṇ and añ of 5.3.117.
-- reading: 4.1.177 | exactShortA | Kāśikā rejects mere a-finality and extends this operation to the fifth chapter by 178 | Sex of the referent, selected affix and derivation history including independent fifth-chapter grants | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactShortA : RuleExact "4.1.177" (perform wholeA false) (Delete WholeASpec) := by
  refine ⟨?_,⟨⟨madra,true,false,[],["madra"]⟩,by decide⟩,
    ⟨⟨avantya,true,false,[],["avanti"]⟩,by decide⟩⟩
  intro x
  simp [perform,Delete,whole_iff]

def bharga := ["bharga","karūṣa","kekaya","kaśmīra","sālva","susthāla","uraśa","kauravya"]
def yaudheya := ["yaudheya","śaubhreya","śaukreya","jyābāṇeya","vārteya","dhārteya",
  "trigarta","bharata","uśīnara"]

def exempt (x : Loss) :=
  x.easternKsatriya || (bharga ++ yaudheya).contains x.d.stem

def ExemptSpec (x : Loss) :=
  x.easternKsatriya = true ∨ x.d.stem ∈ bharga ∨ x.d.stem ∈ yaudheya

def preserve (x : Loss) := wholeA x && exempt x

def Preservation (x : Loss) :=
  WholeASpec x ∧ ExemptSpec x ∧ x.result = x.d.stem :: x.d.suffix :: x.following

private def eastern : Derivative := ⟨.country,nation (site "pañcāla") "añ"⟩

-- coverage: 4.1.178 | exactVeto | In the 177 environment preserve the suffix after eastern kṣatriya, bhargādi and yaudheyādi sources.
-- reading: 4.1.178 | exactVeto | Kāśikā inhibition of the feminine short-a deletion including the later yaudheya formation | Geographical kṣatriya classification, lexeme, supplied fifth-chapter or recomputed territorial authority, output sequence | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactVeto : RuleExact "4.1.178" (perform preserve true) Preservation := by
  refine ⟨?_,⟨⟨donated "yaudheya" "añ",true,false,[],["yaudheya","añ"]⟩,by decide⟩,
    ⟨⟨eastern,true,true,[],["pañcāla"]⟩,by decide⟩⟩
  intro x
  simp [perform,preserve,whole_iff,exempt,Preservation,ExemptSpec,and_assoc]

/-- Resolve just the proposal of 177 against 178. Other kinds of
loss, including those of 175 and 176, have their own environments. -/
def resolve (x : Loss) := perform wholeA (exempt x) x

theorem resolve_iff (x : Loss) :
    resolve x = true ↔ Preservation x ∨ (Delete WholeASpec x ∧ ¬ ExemptSpec x) := by
  have e : exempt x = true ↔ ExemptSpec x := by simp [exempt,ExemptSpec]
  by_cases hx : ExemptSpec x <;>
    simp [resolve,perform,Preservation,Delete,whole_iff,e,hx]

example :
    resolve ⟨donated "parśu" "aṇ",true,false,[],["parśu"]⟩ ∧
    resolve ⟨donated "yaudheya" "añ",true,false,[],["yaudheya","añ"]⟩ ∧
    resolve ⟨eastern,true,true,["ṅīn"],["pañcāla","añ","ṅīn"]⟩ ∧
    ¬ resolve ⟨eastern,true,true,["ṅīn"],["pañcāla","ṅīn"]⟩ ∧
    ¬ resolve ⟨{madra with grant := .other},true,false,[],["madra"]⟩ := by decide

end Panini.Certified.Lineage
