import Panini.RuleExact
import Panini.Certified.Feminines
import Panini.Certified.FeminineAffixes
import Panini.Certified.FamilyNames

/-!
# Feminine stems and secondary derivation in the first pāda of chapter four

We compute local proposals at a grammatical boundary, before independently
numbered exceptions and ordinary sound changes. The basic input is an
analyzed nominal, in the same unaccented IAST as Feminines. Citation
keys denote the actual lexeme, suffix names the actual formation. Where
a shape is also at issue we test it separately. A compound's final unit
can have a derivational history distinct from the rest of the compound.

The principal source is the Puṣpā Kāśikā of Jayāditya and Vāmana
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/.
The Nyāsa and the Bālamanoramā are cited at the particular rules.
Separate vārttikas are distinguished from the sūtra proposals.
-/

namespace Panini.Certified.FeminineDerivations

namespace Early
open Feminines (Stem Offer fem Feminine fem_iff possessiveAn PossessiveAn possessive_iff
  main Principal main_iff shortA Ends ends_iff yanOrigin Patronymic yanOrigin_iff)

/-! The primary prescription couples ṅīp to the replacement of the
final n. The Nyāsa identifies the suffixes as kvanip and vanip.
We test the proposal before the separate restriction 'vano na haśaḥ'
under 4.1.7. This distinction matters for sahayudhvan. The Nyāsa
itself refuses an across-the-board haś ban because of śarvarī.
The options in 4.1.13 apply after the general ṅīp prohibition and
before the special later treatment of internal vowel loss in 4.1.28.
-/

structure Question where
  s : Stem
  result : List Char × Offer

def history (s : Stem) := ["kvanip","vanip"].contains s.suffixName
def History (s : Stem) := s.suffixName = "kvanip" ∨ s.suffixName = "vanip"

def coupled (s : Stem) : List (List Char × Offer) :=
  if history s && ['v','a','n'].isSuffixOf s.word.toList then
    [(s.word.toList.dropLast ++ ['r'],.ngip)]
  else []

def Coupled (q : Question) := History q.s ∧ ∃ p,
  q.s.word.toList = p ++ ['v','a','n'] ∧ q.result = (p ++ ['v','a','r'],.ngip)

theorem coupled_iff (q : Question) : q.result ∈ coupled q.s ↔ Coupled q := by
  unfold coupled
  split
  · next h =>
      simp [history,List.IsSuffix] at h
      obtain ⟨kind,p,hp⟩ := h
      constructor
      · intro e
        refine ⟨kind,p,hp.symm,?_⟩
        simpa [← hp, List.dropLast_append_of_ne_nil] using e
      · rintro ⟨_,t,ht,e⟩
        rw [ht,e]
        simp [List.dropLast_append_of_ne_nil]
  · next h =>
      simp only [List.not_mem_nil,false_iff]
      rintro ⟨k,p,hp,_⟩
      apply h
      simp [history,k,History,List.IsSuffix,hp]
      exact ⟨k,p,hp.symm⟩

def van (q : Question) := fem q.s && (coupled q.s).contains q.result
def vanSpec (q : Question) := Feminine q.s ∧ Coupled q

-- coverage: 4.1.7 | exactVan | Couple ṅīp with final n to r on every feminine van formation from vanip or kvanip.
-- reading: 4.1.7 | exactVan | Kāśikā primary prescription with Nyāsa on the two formative histories, before the separate haś prohibition | Normalized feminine stem and terminal suffix identity, before competing restrictions | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.7.htm
theorem exactVan : RuleExact "4.1.7" van vanSpec := by
  constructor
  · intro q; simp [van,vanSpec,fem_iff,coupled_iff]
  · exact ⟨⟨{word := "dhīvan",suffixName := "vanip"},"dhīvar".toList,.ngip⟩,rfl⟩
  · exact ⟨⟨{word := "dhīvan",suffixName := "vanip"},"dhīvan".toList,.ngip⟩,rfl⟩

def choices (s : Stem) :=
  if fem s && (['m','a','n'].isSuffixOf s.word.toList || possessiveAn s)
  then [(s.word.toList,Offer.dap),(s.word.toList,.bare)] ++
    (if s.kind == .bahuvrihi then coupled s else [])
  else []

def options (q : Question) := (choices q.s).contains q.result
def optionSpec (q : Question) := Feminine q.s ∧
  ((∃ p, p ++ ['m','a','n'] = q.s.word.toList) ∨ PossessiveAn q.s) ∧
  (q.result = (q.s.word.toList,.dap) ∨ q.result = (q.s.word.toList,.bare) ∨
   (q.s.kind = .bahuvrihi ∧ Coupled q))

private def many : Stem := {word := "bahudhīvan",kind := .bahuvrihi,suffixName := "vanip"}

-- coverage: 4.1.13 | exactOptions | Give ḍāp or bare inflection on man and on an-final bahuvrīhis and restore the paired ṅīp and r option on van bahuvrīhis.
-- reading: 4.1.13 | exactOptions | Kāśikā with the Nyāsa’s yogavibhāga applying the option also to the blocked 4.1.7 proposal | Compound designation, feminine prātipadika and terminal history, before ḍit-induced deletion or later special grants | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.13.htm
theorem exactOptions : RuleExact "4.1.13" options optionSpec := by
  constructor
  · intro q
    unfold options choices
    split
    · next h =>
        simp only [Bool.and_eq_true, fem_iff, Bool.or_eq_true, possessive_iff,
          List.isSuffixOf_iff_suffix, List.IsSuffix] at h
        simp only [optionSpec,h.1,h.2,true_and]
        simp [List.mem_ite_nil_right,coupled_iff,or_assoc]
    · next h =>
        simp [fem_iff,possessive_iff,List.IsSuffix] at h
        simp [optionSpec]
        intro a b
        rcases b with ⟨p,hp⟩ | hb
        · exact False.elim ((h a).1 p hp)
        · exact False.elim ((h a).2 hb)
  · exact ⟨⟨many,"bahudhīvar".toList,.ngip⟩,rfl⟩
  · exact ⟨⟨many,"bahudhīvan".toList,.ngip⟩,rfl⟩

example : options ⟨many,many.word.toList,.dap⟩ ∧ options ⟨many,many.word.toList,.bare⟩ := by decide


/-! Follow the segment of gargādi read in the Kāśikā under 4.1.105.
The special arrangement at 4.1.18 puts śakala at the end of this
group and at the beginning of the next. Only the free entry kata
after kapi counts as the boundary. Kurukata does not extend it. -/

def lohita : List String :=
  ["lohita","śaṃsita","babhru","maṇḍu","makṣu","aligu","śaṅku","ligu","gulu",
   "mantu","jigīṣu","manu","tantu","manāyī","bhūta","kathaka","kaṣa","taṇḍa",
   "vataṇḍa","kapi","kata"]

def Lohita (s : String) :=
  s = "lohita" ∨ s = "śaṃsita" ∨ s = "babhru" ∨ s = "maṇḍu" ∨
  s = "makṣu" ∨ s = "aligu" ∨ s = "śaṅku" ∨ s = "ligu" ∨ s = "gulu" ∨
  s = "mantu" ∨ s = "jigīṣu" ∨ s = "manu" ∨ s = "tantu" ∨ s = "manāyī" ∨
  s = "bhūta" ∨ s = "kathaka" ∨ s = "kaṣa" ∨ s = "taṇḍa" ∨ s = "vataṇḍa" ∨
  s = "kapi" ∨ s = "kata"

theorem lohita_iff (s : String) : s ∈ lohita ↔ Lohita s := by simp [lohita,Lohita]

def allSchools := Feminines.grant
  (fun s => yanOrigin s && (lohita ++ ["śakala"]).contains s.source) [.taddhitaSpha]
def universal (q : Feminines.Query) :=
  Patronymic q.s ∧ (Lohita q.s.source ∨ q.s.source = "śakala") ∧
    Feminines.Puts q .taddhitaSpha

private def child (s w : String) : Feminines.Query :=
  ⟨{word := w, source := s, suffixName := "yañ", offspring := true},w,.taddhitaSpha⟩

-- coverage: 4.1.18 | exactLohita | Require the taddhita ṣpha proposal in either school for patronymic yañ from lohita through independent kata and for śakala.
-- reading: 4.1.18 | exactLohita | Kāśikā with the stated reordering at 4.1.18 and the gargādi recitation at 4.1.105 | Principal feminine stem, yañ history, source citation and descent reading, before ṣit processing | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactLohita : RuleExact "4.1.18" (Feminines.run allSchools) universal := by
  constructor
  · intro q
    simp [allSchools,universal,Feminines.grant_iff,yanOrigin_iff,lohita_iff,and_assoc]
  · exact ⟨child "śakala" "śākalya",rfl⟩
  · exact ⟨child "kurukata" "kaurukatya",rfl⟩

/-- Life stages are indexed from zero in the selected division of
life. The Nyāsa's non-final reading works for two, three or four
stages and thus includes vadhūṭa. A term that only suggests age
by a circumstance, e.g. lying on one's back, is distinguished.
The jñāpaka of 4.1.116 keeps kanyā on its ordinary route. -/
inductive Age where
  | lexical (index count : Nat)
  | contextual | unrelated
  deriving DecidableEq

structure AgeQuery where
  s : Stem
  timing : Age
  result : String × Offer

def young (x : AgeQuery) :=
  main x.s && shortA x.s && x.s.citation != "kanya" &&
  (match x.timing with
   | .lexical i n => decide (i+1 < n)
   | _ => false) &&
  x.result == (x.s.word,Offer.ngip)

def youngSpec (x : AgeQuery) :=
  Principal x.s ∧ Ends x.s 'a' ∧ x.s.citation ≠ "kanya" ∧
  (∃ stage last, x.timing = .lexical stage last ∧ stage + 2 ≤ last) ∧
  x.result = (x.s.word,.ngip)

-- coverage: 4.1.20 | exactAge | Select ṅīp for a principal short-a stem directly denoting a nonfinal age, with the kanya exception.
-- reading: 4.1.20 | exactAge | Nyāsa taking prathama to include all but the last stage, with the Kāśikā's jñāpaka at 4.1.116 | Nominal analysis, lexical citation before ṭāp, denotation and index within the chosen division of life | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.20.htm
theorem exactAge : RuleExact "4.1.20" young youngSpec := by
  constructor
  · intro x
    cases e : x.timing <;>
      simp [young,youngSpec,e,main_iff,shortA,ends_iff,and_assoc]
    intros; omega
  · exact ⟨⟨{word := "vadhūṭa",citation := "vadhūṭa"},.lexical 1 3,"vadhūṭa",.ngip⟩,rfl⟩
  · exact ⟨⟨{word := "uttānaśaya",citation := "uttānaśaya"},.contextual,"uttānaśaya",.ngip⟩,rfl⟩

end Early

namespace Particular
open FeminineAffixes (Stem Mark Operation Principal check check_iff whenTrue when_iff)

/-- The input keys follow the pinned text and the Kāśikā examples
in the Sanskrit Documents recension, including short i in kusida.
Puṣpā spells the fourth name with long ī. The new high tone belongs
to the ai substitute. Its conversion to āy is a later step. -/
def wives := whenTrue
  (fun s => s.link == .throughMale && ["vṛṣākapi","agni","kusita","kusida"].contains s.word)
  (fun s => [.highAi (s.word.dropRight 1 ++ "ai") .ngip])

def wifeSpec (x : FeminineAffixes.Query) :=
  Principal x.s ∧ x.s.link = .throughMale ∧
  ((x.s.word = "vṛṣākapi" ∧ x.proposed = .highAi "vṛṣākapai" .ngip) ∨
   (x.s.word = "agni" ∧ x.proposed = .highAi "agnai" .ngip) ∨
   (x.s.word = "kusita" ∧ x.proposed = .highAi "kusitai" .ngip) ∨
   (x.s.word = "kusida" ∧ x.proposed = .highAi "kusidai" .ngip))

-- coverage: 4.1.37 | exactWives | Replace the final vowel by udātta ai and attach ṅīp in the four wife designations.
-- reading: 4.1.37 | exactWives | Kāśikā on puṃyoga and udātta, retaining pinned kusida in agreement with its examples | Principal feminine stem, lexical identity and relation through a male, before ai becomes āy | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.37.htm
theorem exactWives : RuleExact "4.1.37" (check wives) wifeSpec := by
  constructor
  · intro x
    simp only [check_iff,wives,when_iff,wifeSpec]
    simp [and_assoc,or_and_right]
    intro _ _
    constructor
    · rintro (⟨h,e⟩ | ⟨h,e⟩ | ⟨h,e⟩ | ⟨h,e⟩) <;> rw [h] at e
      · exact Or.inl ⟨h,e⟩
      · exact Or.inr (Or.inl ⟨h,e⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h,e⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h,e⟩))
    · rintro (⟨h,e⟩ | ⟨h,e⟩ | ⟨h,e⟩ | ⟨h,e⟩) <;> rw [h]
      · exact Or.inl ⟨rfl,e⟩
      · exact Or.inr (Or.inl ⟨rfl,e⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,e⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl,e⟩))
  · exact ⟨⟨{word := "agni",link := .throughMale},.highAi "agnai" .ngip⟩,rfl⟩
  · exact ⟨⟨{word := "agni",link := .throughMale},.attach "agnai" .ngip⟩,rfl⟩


/-! The order correspondence of 4.1.42. Bhāja denotes what has
been cooked. The Nāga condition here concerns attribution of bulk,
not naming the species. Iron ploughshare distinguishes the implement
of the Nyāsa from a similar one made of wood. Sexual desire describes
its bearer. The nīla option for a name retains the non-covering
condition even on the optional branch. -/

inductive Use where
  | livelihood | vessel | grainSack | naturalSite | cooked | bulky
  | colour | herb | living | covering | ironPloughshare | desiringIntercourse
  | hairArrangement | other
  deriving DecidableEq

structure Pair where
  s : Stem
  use : Use
  given : Operation

def senses : List (String × Use) :=
  [("jānapada",.livelihood), ("kuṇḍa",.vessel), ("goṇa",.grainSack),
   ("sthala",.naturalSite), ("bhāja",.cooked), ("nāga",.bulky), ("kāla",.colour),
   ("kuśa",.ironPloughshare), ("kāmuka",.desiringIntercourse), ("kabara",.hairArrangement)]

def paired (x : Pair) :=
  let w := x.s.word
  let affixes : List Mark :=
    if w == "nīla" && x.s.name && x.use != .covering then [.ngis,.tap]
    else if senses.contains (w,x.use) ||
      (w == "nīla" && [Use.herb,.living].contains x.use) then [.ngis]
    else []
  FeminineAffixes.active x.s && (affixes.map (.attach w ·)).contains x.given

def Matches (w : String) (u : Use) :=
  w = "jānapada" ∧ u = .livelihood ∨ w = "kuṇḍa" ∧ u = .vessel ∨
  w = "goṇa" ∧ u = .grainSack ∨ w = "sthala" ∧ u = .naturalSite ∨
  w = "bhāja" ∧ u = .cooked ∨ w = "nāga" ∧ u = .bulky ∨
  w = "kāla" ∧ u = .colour ∨ w = "kuśa" ∧ u = .ironPloughshare ∨
  w = "kāmuka" ∧ u = .desiringIntercourse ∨ w = "kabara" ∧ u = .hairArrangement

def pairedSpec (x : Pair) :=
  Principal x.s ∧
  ((Matches x.s.word x.use ∨ x.s.word = "nīla" ∧ (x.use = .herb ∨ x.use = .living)) ∧
     x.given = .attach x.s.word .ngis ∨
   x.s.word = "nīla" ∧ x.s.name ∧ x.use ≠ .covering ∧
     (x.given = .attach x.s.word .ngis ∨ x.given = .attach x.s.word .tap))

-- coverage: 4.1.42 | exactPairs | Pair the eleven jānapada through kabara entries with their specified senses for ṅīṣ, including optional ṭāp on non-covering nīla names.
-- reading: 4.1.42 | exactPairs | Kāśikā with Nyāsa on the nīla restrictions, quality senses, the iron ploughshare and the bearer of desire | Principal feminine stem, lexical sense of its use and naming status, before unrelated affix proposals | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.42.htm
theorem exactPairs : RuleExact "4.1.42" paired pairedSpec := by
  constructor
  · intro x
    simp only [paired,pairedSpec,Bool.and_eq_true,FeminineAffixes.active_iff]
    have h : (x.s.word,x.use) ∈ senses ↔ Matches x.s.word x.use := by
      simp [senses,Matches]
    by_cases a : x.s.word = "nīla" ∧ x.s.name ∧ x.use ≠ .covering
    · simp [a,a.1,a.2.1,a.2.2,or_assoc]
      intro _
      exact fun _ _ => by simp_all
    · have impossible (p : Prop) :
          ¬ (x.s.word = "nīla" ∧ x.s.name ∧ x.use ≠ .covering ∧ p) :=
        fun e => a ⟨e.1,e.2.1,e.2.2.1⟩
      simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,a,if_false,List.contains_iff_mem,
        Bool.or_eq_true,h,List.mem_cons,List.not_mem_nil,or_false,impossible,and_assoc]
      split <;> rename_i z <;> simp [h] at z <;> simp [z]
      intro _ hw u
      exact False.elim (u.elim (z.2 hw).1 (z.2 hw).2)
  · exact ⟨⟨{word := "nīla",name := true},.living,.attach "nīla" .tap⟩,rfl⟩
  · exact ⟨⟨{word := "nīla",name := true},.covering,.attach "nīla" .ngis⟩,rfl⟩

/-- A stipulated form includes the lexical output as well as the
technical suffix. The Nyāsa's saha plus kha analysis is included
alongside the ordinary friend noun. Aśiśu is possessive 'having
no child', not the negative tatpuruṣa 'not a child'. The scope here
is bhāṣā as in the Kāśikā, without an extension to sporadic Vedic
uses in the Kaumudī. -/
structure Fixed where
  s : Stem
  proposed : Operation
  citation : String

def friend (s : Stem) :=
  s.word == "sakhi" || (s.word == "sakha" && s.first == "saha" &&
    s.last == "kha" && s.bahuvrihi)

def fixed (x : Fixed) :=
  let s := x.s
  let forms := if friend s then [s.word.dropRight 1 ++ "ī"]
    else if s.word == "aśiśu" && s.bahuvrihi && s.first == "nañ" && s.last == "śiśu"
    then [s.word.dropRight 1 ++ "vī"] else []
  FeminineAffixes.active s && !s.vedic &&
    x.proposed == .attach s.word .ngis && forms.contains x.citation

def fixedSpec (x : Fixed) :=
  Principal x.s ∧ x.s.vedic = false ∧ x.proposed = .attach x.s.word .ngis ∧
    ((x.s.word = "sakhi" ∨ (x.s.word = "sakha" ∧ x.s.first = "saha" ∧
      x.s.last = "kha" ∧ x.s.bahuvrihi)) ∧ x.citation = "sakhī" ∨
     x.s.word = "aśiśu" ∧ x.s.bahuvrihi ∧ x.s.first = "nañ" ∧ x.s.last = "śiśu" ∧
      x.citation = "aśiśvī")

-- coverage: 4.1.62 | exactFixed | Prescribe ṅīṣ and the two ordinary-language citations sakhī and aśiśvī with the childless bahuvrīhi restriction.
-- reading: 4.1.62 | exactFixed | Kāśikā on the two nipātanas with the Nyāsa on the saha plus kha homophone and compound analysis | Principal nominal, Vedic versus ordinary use and lexical members before juncture | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactFixed : RuleExact "4.1.62" fixed fixedSpec := by
  constructor
  · intro x
    by_cases a : x.s.word = "sakhi"
    · simp [fixed,fixedSpec,FeminineAffixes.active_iff,friend,a,and_assoc,
        show "sakhi" ≠ "aśiśu" by decide,show "sakhi".dropRight 1 ++ "ī" = "sakhī" from rfl]
    by_cases b : x.s.word = "sakha"
    · simp [fixed,fixedSpec,FeminineAffixes.active_iff,friend,a,b,and_assoc,List.mem_ite_nil_right,
        show "sakha" ≠ "aśiśu" by decide,show "sakha".dropRight 1 ++ "ī" = "sakhī" from rfl]
    by_cases c : x.s.word = "aśiśu" <;>
      simp [fixed,fixedSpec,FeminineAffixes.active_iff,friend,a,b,c,and_assoc,List.mem_ite_nil_right,
        show "aśiśu".dropRight 1 ++ "vī" = "aśiśvī" from rfl]
  · exact ⟨⟨{word := "aśiśu",first := "nañ",last := "śiśu",bahuvrihi := true},
      .attach "aśiśu" .ngis,"aśiśvī"⟩,rfl⟩
  · exact ⟨⟨{word := "aśiśu",first := "nañ",last := "śiśu"},.attach "aśiśu" .ngis,"aśiśvī"⟩,rfl⟩

end Particular


namespace ClassTerms
open Feminines (Stem Offer main Principal main_iff shortA Ends ends_iff)

/-! A class term includes the gotra and caraṇa readings. The
classification is independent of gender distribution. In particular
it is not a test that a word qualifies for ṅīṣ. We follow the
Bālamanoramā under 4.1.73 on carrying short a into the general
jāti prescription. Thus nṛ does not get 4.1.63.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.73.htm

4.1.4 and 4.1.64 are compared using the supplied contextual ajādi
entries of Feminines. This includes e.g. triphalā only on the dvigu
reading. The seventh word of 4.1.64 is vāla in the pinned text and
Siddhāntakaumudī 519 (govālī), spelled bāla in Puṣpā. -/

inductive Denotation where
  | species | school | lineage | otherClass | individual | wife
  deriving DecidableEq

structure Input where
  s : Stem
  meaning : Denotation
  fixedFemale : Bool := false
  initial : Option String := none
  outcome : String × Offer

def jati (d : Denotation) := ![Denotation.individual,.wife].contains d
def Jati (d : Denotation) :=
  d = .species ∨ d = .school ∨ d = .lineage ∨ d = .otherClass

theorem jati_iff (d : Denotation) : jati d ↔ Jati d := by
  cases d <;> simp [jati,Jati]

def common (p : Input → Bool) (x : Input) :=
  main x.s && jati x.meaning && !x.s.classes.contains .ajadi && p x &&
  x.outcome == (x.s.word,Offer.ngis)

def Assignment (x : Input) :=
  Principal x.s ∧ Jati x.meaning ∧ Feminines.Gana.ajadi ∉ x.s.classes ∧
    x.outcome = (x.s.word,.ngis)

theorem common_iff (p : Input → Bool) (x : Input) :
    common p x ↔ Assignment x ∧ p x := by
  simp [common,Assignment,main_iff,jati_iff,and_assoc,and_left_comm,and_comm]

def ordinary (x : Input) :=
  !x.fixedFemale && shortA x.s &&
   (!['y','a'].isSuffixOf x.s.word.toList ||
     ["haya","gavaya","mukaya","matsya","manuṣya"].contains x.s.citation)

def ordinarySpec (x : Input) :=
  Assignment x ∧ x.fixedFemale = false ∧ Ends x.s 'a' ∧
    ((∃ p, p ++ ['y','a'] = x.s.word.toList) →
      x.s.citation = "haya" ∨ x.s.citation = "gavaya" ∨ x.s.citation = "mukaya" ∨
      x.s.citation = "matsya" ∨ x.s.citation = "manuṣya")

-- coverage: 4.1.63 | exactKind | Grant ṅīṣ on class terms of variable gender in short a, testing the penultimate y with all five stated exceptions.
-- reading: 4.1.63 | exactKind | Kāśikā including the y exceptions, with Bālamanoramā on 4.1.73 for ataḥ, giving ajādi priority | Principal stem, lexical class use, terminal citation, gender distribution and full ajādi analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactKind : RuleExact "4.1.63" (common ordinary) ordinarySpec := by
  constructor
  · intro x
    simp [common_iff,ordinary,ordinarySpec,shortA,ends_iff,List.IsSuffix,and_assoc,
      ← Bool.not_eq_true, Classical.or_iff_not_imp_left]
  · exact ⟨⟨{word := "matsya",citation := "matsya"},.species,false,none,"matsya",.ngis⟩,rfl⟩
  · exact ⟨⟨{word := "kṣatriya",citation := "kṣatriya"},.otherClass,false,none,"kṣatriya",.ngis⟩,rfl⟩

def compound (x : Input) :=
  x.initial.isSome && ["pāka","karṇa","parṇa","puṣpa","phala","mūla","vāla"].contains x.s.citation

def compoundSpec (x : Input) :=
  Assignment x ∧ (∃ k, x.initial = some k) ∧
    (x.s.citation = "pāka" ∨ x.s.citation = "karṇa" ∨ x.s.citation = "parṇa" ∨
     x.s.citation = "puṣpa" ∨ x.s.citation = "phala" ∨ x.s.citation = "mūla" ∨
     x.s.citation = "vāla")

-- coverage: 4.1.64 | exactPlant | Introduce ṅīṣ for class-denoting compounds in pāka through vāla even when feminine-only, respecting the ajādi exceptions.
-- reading: 4.1.64 | exactPlant | Siddhāntakaumudī 519 with Kāśikā on priority for ajādi, using pinned vāla | Terminal lexical member, presence of a preceding constituent, class sense of the whole and contextual ajādi membership | https://sa.wikisource.org/wiki/%E0%A4%B8%E0%A4%BF%E0%A4%A6%E0%A5%8D%E0%A4%A7%E0%A4%BE%E0%A4%A8%E0%A5%8D%E0%A4%A4%E0%A4%95%E0%A5%8C%E0%A4%AE%E0%A5%81%E0%A4%A6%E0%A5%80/%E0%A4%AA%E0%A5%8D%E0%A4%B0%E0%A4%95%E0%A4%B0%E0%A4%A3%E2%80%8C%E0%A5%A7%E0%A5%A7-%E0%A5%A8%E0%A5%A6
theorem exactPlant : RuleExact "4.1.64" (common compound) compoundSpec := by
  constructor
  · intro x; simp [common_iff,compound,compoundSpec,Option.isSome_iff_exists]
  · exact ⟨⟨{word := "govāla",citation := "vāla"},.species,true,some "go","govāla",.ngis⟩,rfl⟩
  · exact ⟨⟨{word := "triphala",citation := "phala",kind := .dvigu,classes := [.ajadi]},
      .species,true,some "tri","triphala",.ngis⟩,rfl⟩

/-! Gaurādi is an open class (ākṛtigaṇa in the Laghu at 4.1.41).
The lexicon supplies entries for the actual terminal nominal in this
context, including e.g. the instrumental use of eṣaṇa and naming use
of sumaṅgala. The other branch inspects actual it histories. A letter
ṣ in the surface string is insufficient. The exception of daṃṣṭra,
the example of anitya ṣit in the Kāśikā, concerns the ṣit branch.
-/

inductive Group where
  | gauradi | other (key : String)
  deriving DecidableEq

structure Lexicon where
  s : Stem
  entries : List Group
  outcome : String × Offer

def marked (x : Lexicon) :=
  main x.s && (x.entries.contains .gauradi ||
    (x.s.citation != "daṃṣṭra" && x.s.terminal.any fun t => t.markers.contains 'ṣ')) &&
  x.outcome == (x.s.word,Offer.ngis)

def markedSpec (x : Lexicon) :=
  Principal x.s ∧ (Group.gauradi ∈ x.entries ∨
   x.s.citation ≠ "daṃṣṭra" ∧ ∃ t ∈ x.s.terminal, 'ṣ' ∈ t.markers) ∧
    x.outcome = (x.s.word,.ngis)

-- coverage: 4.1.41 | exactMarked | Award ṅīṣ by contextual gaurādi membership or an actual terminal ṣ marker, retaining the daṃṣṭra exception.
-- reading: 4.1.41 | exactMarked | Laghu on open gaurādi and Kāśikā on the non-universal ṣit provision | Principal stem, terminal marker histories and independently supplied full contextual lexical classification including gaṇa conditions | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.41.htm
theorem exactMarked : RuleExact "4.1.41" marked markedSpec := by
  constructor
  · intro x; simp [marked,markedSpec,main_iff,List.any_eq_true,and_assoc]
  · exact ⟨⟨{word := "nartaka",citation := "nartaka",terminal := [⟨.affix,['ṣ','n']⟩]},
      [],"nartaka",.ngis⟩,rfl⟩
  · exact ⟨⟨{word := "daṃṣṭra",citation := "daṃṣṭra",terminal := [⟨.affix,['ṣ']⟩]},
      [],"daṃṣṭra",.ngis⟩,rfl⟩

/-- The suffix-introduction analysis of ṣyaṅ, not the substitution
analysis of 4.1.78. The Puṣpā entries do not all end in aṇ or iñ.
The youth in the entry sūta is a life stage, not the technical
lineage designation yuvan. Kṣatriya in the bhoja entry is a caste. -/
inductive Reference where
  | youngWoman | ksatriyaClass | other
  deriving DecidableEq

def kraudi := ["krauḍi","lāḍi","vyāḍi","āpiśali","āpakṣiti","caupayata","caiṭayata",
   "śaikayata","bailvayata","vaikalpayata","saudhātaki","bhauriki","bhauliki","śālmali",
   "śālāsthali","kāpiṣṭhali","gaulakṣya","gaukakṣya"]

structure Special where
  s : Stem
  meaning : Reference
  answer : String × Batch.B067.Affix

def group (x : Special) :=
  main x.s && (kraudi.contains x.s.citation ||
    [("sūta",Reference.youngWoman),("bhoja",.ksatriyaClass)].contains (x.s.citation,x.meaning)) &&
    x.answer == (x.s.word,Batch.B067.Affix.ShyaNg)

def groupSpec (x : Special) :=
  Principal x.s ∧
  (x.s.citation ∈ kraudi ∨ (x.s.citation = "sūta" ∧ x.meaning = .youngWoman) ∨
   (x.s.citation = "bhoja" ∧ x.meaning = .ksatriyaClass)) ∧
    x.answer.1 = x.s.word ∧ x.answer.2 = .ShyaNg

-- coverage: 4.1.80 | exactKraudi | Introduce ṣyaṅ after the twenty krauḍyādi entries, restricting sūta to a young woman and bhoja to the kṣatriya class.
-- reading: 4.1.80 | exactKraudi | Puṣpā Kāśikā with Nyāsa’s suffix reading, admitting light penults and endings outside aṇ and iñ | Principal feminine stem, terminal lexeme, age or caste denotation and suffix, before cāp | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactKraudi : RuleExact "4.1.80" group groupSpec := by
  constructor
  · intro x; simp [group,groupSpec,main_iff,Prod.ext_iff,and_assoc]
  · exact ⟨⟨{word := "sūta",citation := "sūta"},.youngWoman,"sūta",.ShyaNg⟩,rfl⟩
  · exact ⟨⟨{word := "sūta",citation := "sūta"},.other,"sūta",.ShyaNg⟩,rfl⟩

end ClassTerms


namespace Domain

open FamilyNames (Decision)
open Feminines (Basis Nominal nominal nominal_iff)

/-! Citations are of genuine instructions, encoded as in B067 by
chapter, pāda and a three-digit number. A supplementary introduction
carries the position at which the additional provision is read.
Keeping that kind of event separate accounts for the plural of
4.1.76. In particular the lexical substitutions in the same domain
are not all new affixes. -/

inductive Action where
  | grant (key : String)
  | supplement (key : String)
  | substitution (key : String)
  | other

inductive Status where
  | taddhita | other
  deriving DecidableEq

structure Context where
  location : Nat
  action : Action
  tagged : String × Status

def inserted : Action → List String
  | .grant a | .supplement a => [a]
  | _ => []

def classify (x : Context) :=
  decide (41076 < x.location && x.location ≤ 54160) &&
   ((inserted x.action).map (·,Status.taddhita)).contains x.tagged

def classified (x : Context) :=
  41077 ≤ x.location ∧ x.location ≤ 54160 ∧
   (∃ a, (x.action = .grant a ∨ x.action = .supplement a) ∧
     x.tagged.1 = a ∧ x.tagged.2 = .taddhita)

-- coverage: 4.1.76 | exactHeading | Designate each newly introduced affix from 4.1.77 through 5.4.160 taddhita, including supplements.
-- reading: 4.1.76 | exactHeading | Kāśikā on the end of the heading and the force of the plural for additional affixes | Location of introduction, grammatical action and technical key of the affix including any supplement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactHeading : RuleExact "4.1.76" classify classified := by
  constructor
  · intro x; cases h : x.action <;> simp [classify,classified,inserted,h,Prod.ext_iff,and_assoc] <;> omega
  · exact ⟨⟨41085,.supplement "ñā", "ñā",.taddhita⟩,rfl⟩
  · exact ⟨⟨41075,.grant "cāp","cāp",.taddhita⟩,rfl⟩

/-- The given slots instantiate an actual meaning prescription,
in the order it names its participants. Its case interpretations
are supplied, as are the identifiers of the semantic relations
linking the occurrences. Two juxtaposed words from separate
predications need not be connected. The group field identifies
the relation in this analysis, not mere presence in a sentence.
Declining derivation retains all participants, leaving chapter
two available if a compound formation is independently licensed. -/
structure Slot where
  id : Nat
  stem : String
  basis : Basis
  group : Nat

structure Construction where
  meaningRule : Nat
  first : Slot
  rest : List Slot

def ids (x : Construction) := (x.first :: x.rest).map Slot.id

def related (x : Construction) :=
  nominal x.first.basis && !x.rest.isEmpty &&
    x.rest.all (fun s => s.id != x.first.id && s.group == x.first.group)

def Related (x : Construction) :=
  Nominal x.first.basis ∧ x.rest ≠ [] ∧
    ∀ s ∈ x.rest, s.id ≠ x.first.id ∧ s.group = x.first.group

theorem related_iff (x : Construction) : related x ↔ Related x := by
  simp [related,Related,nominal_iff,List.all_eq_true,and_assoc]

def choose (x : Construction) : List Decision :=
  if decide (41082 < x.meaningRule ∧ x.meaningRule < 53001) && related x
  then [.authorize x.first.id x.first.stem,.leave (ids x)] else []

abbrev SourceQuery := FamilyNames.Query Construction Decision

def allow (q : SourceQuery) := (choose q.input).contains q.answer
def Valid (x : Construction) := 41082 < x.meaningRule ∧ x.meaningRule < 53001 ∧ Related x
def allowSpec (q : SourceQuery) :=
  Valid q.input ∧
    (q.answer = .leave (q.input.first.id :: q.input.rest.map Slot.id) ∨
     q.answer = .authorize q.input.first.id q.input.first.stem)

private def descent : Construction :=
  ⟨41092,⟨4,"upagu",.stem,1⟩,[⟨7,"apatya",.stem,1⟩]⟩

-- coverage: 4.1.82 | exactChoice | For a connected construction before 5.3.1 authorize only the first named support or preserve the entire construction.
-- reading: 4.1.82 | exactChoice | Kāśikā on all three carried conditions, preserving both phrase and any independent compound route on declining taddhita | Instantiated meaning prescription, actual slot order, nominal basis and identifiers of occurrences and their semantic relations | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactChoice : RuleExact "4.1.82" allow allowSpec := by
  constructor
  · intro q
    simp only [allow,choose,allowSpec,Valid,List.contains_iff_mem]
    split <;> rename_i h <;> simp [related_iff,and_assoc] at h
    · simp [ids,h.1,h.2.1,h.2.2,or_comm]
    · simp
      intro a b c
      exact False.elim (h a b c)
  · exact ⟨⟨descent,.authorize 4 "upagu"⟩,rfl⟩
  · exact ⟨⟨descent,.authorize 7 "apatya"⟩,rfl⟩

example : allow ⟨descent,.leave [4,7]⟩ := by rfl
example : ¬ allow ⟨{descent with rest := [⟨7,"apatya",.stem,3⟩]},.authorize 4 "upagu"⟩ := by decide

/-- The actual local grants and their source occurrences are given
independently. The heading offers the default on the derivation
branch only when no special grant for *this occurrence* occupies
that slot. An optional special grant is recorded only on the
branch choosing it. -/
structure Formation where
  input : Construction
  exceptions : List (Nat × String)
  result : Nat × String × String

def basic (q : Formation) :=
  let x := q.input
  let a := x.first
  Batch.B067.beforeDiv x.meaningRule && allow ⟨x,.authorize a.id a.stem⟩ &&
    !(q.exceptions.map Prod.fst).contains a.id && q.result == (a.id,a.stem,"aṇ")

def basicSpec (q : Formation) :=
  41083 < q.input.meaningRule ∧ q.input.meaningRule < 44002 ∧ Related q.input ∧
  (∀ key, (q.input.first.id,key) ∉ q.exceptions) ∧
    q.result.1 = q.input.first.id ∧ q.result.2.1 = q.input.first.stem ∧ q.result.2.2 = "aṇ"

-- coverage: 4.1.83 | exactDefault | Supply aṇ on the chosen first support for prāgdīvyatīya meanings with no operative exception at that slot.
-- reading: 4.1.83 | exactDefault | Kāśikā with 4.4.2 as exclusive boundary and exceptions displacing the default | Connected meaning frame, selected derivation branch and independently granted special affixes by occurrence | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactDefault : RuleExact "4.1.83" basic basicSpec := by
  constructor
  · intro q
    have h : q.input.first.id ∈ q.exceptions.map Prod.fst ↔
        ∃ a, (q.input.first.id,a) ∈ q.exceptions := by simp
    simp [basic,basicSpec,exactChoice.iff_spec,allowSpec,Valid,h,Batch.B067.beforeDiv,
      Prod.ext_iff,and_assoc]
    intro lo hi
    simp [show 41082 < q.input.meaningRule by omega,show q.input.meaningRule < 53001 by omega]
  · exact ⟨⟨descent,[],4,"upagu","aṇ"⟩,rfl⟩
  · exact ⟨⟨descent,[(4,"añ")],4,"upagu","aṇ"⟩,rfl⟩

/-! 4.1.88. Bālamanoramā carries the aci condition back from
4.1.89. It thereby excludes rūpya and mayaṭ without a list of
individual exceptions. The requested affix is the trigger of the
dvigu itself, distinct from a later affix on that same compound.
The deleted affix stays identified in the morphological history. -/

inductive Cause where
  | dvigu (occasion : Nat)
  | other
  deriving DecidableEq

inductive Piece where
  | term (key : String)
  | overt (key : String)
  | luk (key : String)
  deriving DecidableEq

structure Loss where
  meaningRule : Nat
  initial : Panini.Sound
  descent : Bool
  cause : Cause
  event : Nat
  earlier : List Piece
  suffix : String
  answer : List Piece

def removeSlot (q : Loss) :=
  Batch.B067.vowelContact q.meaningRule q.initial && !q.descent &&
    q.cause == .dvigu q.event && q.answer == q.earlier ++ [.luk q.suffix]

def omission (q : Loss) :=
  41083 < q.meaningRule ∧ q.meaningRule < 44002 ∧
    q.initial ∈ [Panini.Sound.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au] ∧
    q.descent = false ∧ q.cause = .dvigu q.event ∧
    q.answer.reverse = .luk q.suffix :: q.earlier.reverse

private def pots : Loss :=
  ⟨42016,.a,false,.dvigu 2,2,[.term "pañcan",.term "kapāla"],"aṇ",
    [.term "pañcan",.term "kapāla",.luk "aṇ"]⟩

-- coverage: 4.1.88 | exactDvigu | Perform luk on the particular vowel-initial prāgdīvyatīya taddhita occasioning a dvigu unless the sense is descent.
-- reading: 4.1.88 | exactDvigu | Bālamanoramā on causal genitive and anticipation of aci from 4.1.89, using the effective onset | Meaning citation, descent reading, suffix with onset, prior sequence and identity of the derivation causing the compound | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.88.htm
theorem exactDvigu : RuleExact "4.1.88" removeSlot omission := by
  constructor
  · intro q
    have h : q.answer = q.earlier ++ [.luk q.suffix] ↔
        q.answer.reverse = .luk q.suffix :: q.earlier.reverse := by
      rw [← List.reverse_inj]; simp
    have vowels : Panini.decode .a 4 = [Panini.Sound.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au] := rfl
    simp only [removeSlot,omission,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,
      Batch.B067.contact_iff,vowels,and_assoc,h]
  · exact ⟨pots,rfl⟩
  · exact ⟨{pots with event := 3},rfl⟩

end Domain


namespace Descent

open FamilyNames (Family Ask Grade Proposal Mark Eligible Gotra gotra_iff target gotra
  attach Offer award award_one start start_iff clan_iff onClan)

/-! We share FamilyNames' checks on case, connectedness, source
order, grade, the one-gotra limit, and adjustment of a feminine young
reading. Here the outcome is an actual suffix proposal on that
occurrence, before general phonology and inflection. Other proposals
from overlapping gaṇas remain independent. There is always the
separate option of retaining the expression under 4.1.82.

Use Puṣpā spellings of gaṇa entries where lists differ. The special
conditions and replacements below are part of the grant itself.
The Nyāsa on 4.1.99 explains the retained genitive amuṣya and the
respective conditions on kṛṣṇa and raṇa.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.99.htm
-/

def atBase (f : Family) (base : String) (s : Batch.B068.Affix) :=
  Proposal.attach f.source base (.known s)

def nadaPlain :=
  ["naḍa","cara","baka","muñja","itika","itiśa","upaka","lamaka","saptala","vājapya",
   "tika","prāṇa","nara","sāyaka","dāsa","mitra","dvīpa","piṅgara","piṅgala","kiṅkara",
   "kiṅkala","kātara","kātala","kāśya","kāśyapa","kāvya","aja","amitra","ligu","citra",
   "kumāra","loha","durga","stambha","śiṃśapā","agra","tṛṇa","śakaṭa","sumanas","sumata",
   "mimata","ṛc","jat","yugandhara","haṃsaka","daṇḍin","hastin","pañcāla","camasin",
   "sukṛtya","sthiraka","brāhmaṇa","caṭaka","badara","aśvaka","kharapa","kāmuka",
   "brahmadatta","udumbara","śoṇa","aloha","daṇḍa"]

inductive SpecialClan where
  | vrsagana | vasistha | other
  deriving DecidableEq

structure Nada where
  q : Ask
  clan : SpecialClan

def specialNada (f : Family) (c : SpecialClan) :=
  if f.stem == "śalaṅku" then if f.clan == .kausika then some "śalaṅka" else none
  else if f.stem == "kroṣṭu" then some "kroṣṭa"
  else if f.stem == "adas" then some "amuṣya"
  else if (f.stem == "agniśarman" && c == .vrsagana) ||
          (f.stem == "kṛṣṇa" && f.brahmin) ||
          (f.stem == "raṇa" && c == .vasistha) then some f.stem
  else none

def nada (x : Nada) :=
  let f := x.q.input
  onClan x.q (nadaPlain.contains f.stem) .phak ||
    (specialNada f x.clan).any (fun w => award x.q (gotra f) [atBase f w .phak])

def nadaSpec (x : Nada) :=
  let f := x.q.input
  Eligible f ∧ Gotra f ∧
  (((f.stem ∈ nadaPlain ∨ f.stem = "agniśarman" ∧ x.clan = .vrsagana ∨
      f.stem = "kṛṣṇa" ∧ f.brahmin ∨ f.stem = "raṇa" ∧ x.clan = .vasistha) ∧
       Offer x.q (attach f .phak)) ∨
    (f.stem = "śalaṅku" ∧ f.clan = .kausika ∧ Offer x.q (atBase f "śalaṅka" .phak)) ∨
    (f.stem = "kroṣṭu" ∧ Offer x.q (atBase f "kroṣṭa" .phak)) ∨
    (f.stem = "adas" ∧ Offer x.q (atBase f "amuṣya" .phak)))

private def named (word : String) (rank : Grade := .gotra) : Family :=
  {stem := word, grade := rank}

-- coverage: 4.1.99 | exactNada | Grant gotra phak throughout naḍādi with the clan pairings, amuṣya retention and both stem replacements.
-- reading: 4.1.99 | exactNada | Kāśikā Puṣpā with the first resolution restricting śalaṅku to Kauśika, and Nyāsa on the three other restrictions | Lexical source, genitive descent history, intended rank, clan and brāhmaṇa status, before separate phonology | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactNada : RuleExact "4.1.99" nada nadaSpec := by
  constructor
  · intro x
    have q1 : "śalaṅku" ∉ nadaPlain := by decide
    have q2 : "kroṣṭu" ∉ nadaPlain := by decide
    have q3 : "adas" ∉ nadaPlain := by decide
    by_cases a : x.q.input.stem = "śalaṅku"
    · cases h : x.q.input.clan <;>
        simp [nada,nadaSpec,clan_iff,specialNada,a,q1,h,award_one,gotra_iff] <;> decide
    by_cases b : x.q.input.stem = "kroṣṭu"
    · simp [nada,nadaSpec,clan_iff,specialNada,b,q2,award_one,gotra_iff] <;> decide
    by_cases c : x.q.input.stem = "adas"
    · simp [nada,nadaSpec,clan_iff,specialNada,c,q3,award_one,gotra_iff] <;> decide
    by_cases t : (x.q.input.stem = "agniśarman" ∧ x.clan = .vrsagana) ∨
        (x.q.input.stem = "kṛṣṇa" ∧ x.q.input.brahmin) ∨
        (x.q.input.stem = "raṇa" ∧ x.clan = .vasistha) <;>
      simp [nada,nadaSpec,clan_iff,specialNada,a,b,c,t,award_one,gotra_iff,
        atBase,FamilyNames.attach,and_assoc,or_assoc,← and_or_left]
  · let f := {named "śalaṅku" with clan := .kausika}
    exact ⟨⟨⟨f,atBase f "śalaṅka" .phak⟩,.other⟩,rfl⟩
  · let f := named "śalaṅku"
    exact ⟨⟨⟨f,atBase f "śalaṅka" .phak⟩,.other⟩,rfl⟩

/-! The inner haritādi begins at harita and runs to the end of
bidādi. A primary non-sage entry can receive añ here only for an
immediate child. Such an immediate affix cannot later masquerade
as a gotra suffix under 4.1.100. The sage status is the sense of
the particular lexical source, independent of the intended rank.
For the extent of the nested list see also
https://jainqq.org/booktext/Paniniya_Ashtadhyayi_Pravachanam_Part_03/003298
under 4.1.100. -/

def harita :=
  ["harita","kindāsa","vahyaska","arkalūṣa","vadhyoṣa","viṣṇuvṛddha",
   "pratibodha","rathantara","rathītara","gaviṣṭhira","niṣāda","maṭhara",
   "mṛda","punarbhū","putra","duhitṛ","nanāndṛ","parastrī"]

def bida :=
  ["bida","urva","kaśyapa","kuśika","bharadvāja","upamanyu","kilālapa","kidarbha",
   "viśvānara","ṛṣṭiṣeṇa","ṛtabhāga","haryaśva","priyaka","āpastamba","kūcavāra",
   "śaradvat","śunaka","dhenu","gopavana","śigru","bindu","bhājana","aśvāvatāna",
   "śyāmāka","śyamāka","śyāparṇa"]

structure Primary where
  q : Ask
  sage : Bool

def first (x : Primary) :=
  let f := x.q.input
  let changed := if f.stem == "parastrī" then "paraśu" else f.stem
  award x.q ((bida ++ harita).contains f.stem &&
    target f == (if x.sage then .gotra else .immediate)) [atBase f changed .«añ»]

def firstSpec (x : Primary) :=
  let f := x.q.input
  Eligible f ∧ (f.stem ∈ bida ∨ f.stem ∈ harita) ∧
    ((x.sage ∧ Gotra f) ∨ (x.sage = false ∧ f.grade = .immediate)) ∧
    ((f.stem = "parastrī" ∧ Offer x.q (atBase f "paraśu" .«añ»)) ∨
     (f.stem ≠ "parastrī" ∧ Offer x.q (attach f .«añ»)))

theorem immediate_iff (f : Family) : target f = .immediate ↔ f.grade = .immediate := by
  cases a : f.grade <;> cases b : f.feminine <;> simp [target,a,b]

theorem target_iff (f : Family) : target f = .gotra ↔ Gotra f := by
  simpa [gotra] using gotra_iff f

-- coverage: 4.1.104 | exactBida | Select añ on bidādi for gotra from sage names and immediate offspring from non-sage terms, replacing parastrī with paraśu.
-- reading: 4.1.104 | exactBida | Kāśikā reading anṛṣyānantarye positively, including the nested haritādi group and gaṇa rule 67 | Full connected descent request and history, source lexeme and its sense, actual rank before other clan-specific proposals | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactBida : RuleExact "4.1.104" first firstSpec := by
  constructor
  · intro x
    cases h : x.sage <;> by_cases b : x.q.input.stem = "parastrī" <;>
      simp [first,firstSpec,award_one,h,b,target_iff,immediate_iff,atBase,FamilyNames.attach,and_assoc]
  · let f := named "parastrī" .immediate
    exact ⟨⟨⟨f,atBase f "paraśu" .«añ»⟩,false⟩,rfl⟩
  · let f := named "putra"
    exact ⟨⟨⟨f,attach f .«añ»⟩,false⟩,rfl⟩

structure Later where
  q : Ask
  original : String

def subsequent (x : Later) :=
  let f := x.q.input
  award x.q (harita.contains x.original && target f == .young &&
    f.history.map FamilyNames.Layer.mark == [.known .«añ»]) [attach f .phak]

def subsequentSpec (x : Later) :=
  let f := x.q.input
  FamilyNames.Descent f.toFrame ∧ x.original ∈ harita ∧
  f.grade = .young ∧ f.feminine = false ∧ f.history = [⟨.gotra,.known .«añ»⟩] ∧
  Offer x.q (attach f .phak)

private def haritaChild : Family :=
  {named "hārita" .young with history := [⟨.gotra,.known .«añ»⟩]}

-- coverage: 4.1.100 | exactHarita | After a gotra añ on a haritādi source give phak to the next nonfeminine young descendant.
-- reading: 4.1.100 | exactHarita | Kāśikā with Nyāsa on the single-gotra constraint and the consequent young reading | Original source of the existing derivation, current stem, genitive relation, history and intended descendant grade and gender | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactHarita : RuleExact "4.1.100" subsequent subsequentSpec := by
  constructor
  · intro x
    cases g : x.q.input.grade <;> cases z : x.q.input.feminine <;>
      simp [subsequent,subsequentSpec,g,z,award,start,FamilyNames.sourceOK,target,
        FamilyNames.related_iff,Offer,and_assoc]
    cases h : x.q.input.history with
    | nil => simp
    | cons l ls =>
      cases l
      cases ls <;> simp [and_assoc,and_left_comm,and_comm]
  · exact ⟨⟨⟨haritaChild,attach haritaChild .phak⟩,"harita"⟩,rfl⟩
  · exact ⟨⟨⟨haritaChild,attach haritaChild .phak⟩,"bida"⟩,rfl⟩


/-- Gargādi before lohita and after kata. The source citation of a
complex stem is that of its terminal member, with the unjoined part
separately identified. Vāja is restricted to a noncompound. Full
stem material is preserved when the affix is awarded. -/
def gargaOuter :=
  ["garga","vatsa","saṃkṛti","aja","vyāghrapāt","vidabhṛt","prācīnayoga","agasti",
   "pulasti","rebha","agniveśa","śaṅkha","śaṭha","dhūma","avaṭa","camasa","dhanaṃjaya",
   "manasa","vṛkṣa","viśvāvasu","janamāna","kurukata","anaḍuh","kaṇva","śakala",
   "gokakṣa","agastya","kuṇḍinī","yajñavalka","ubhaya","jāta","virohita","vṛṣagaṇa",
   "rahūgaṇa","śaṇḍila","vaṇa","kaculuka","mudgala","musala","parāśara","jatūkarṇa",
   "mantrita","saṃhita","aśmaratha","śarkarākṣa","pūtimāṣa","sthūṇa","araraka","piṅgala",
   "kṛṣṇa","golunda","ulūka","titikṣa","bhiṣaj","bhaḍita","bhaṇḍita","dalbha","cikita",
   "devahū","indrahū","ekalū","pippalū","vṛdagni","jamadagni","sulobhin","ukattha","kuṭīgu"]

structure Terminal where
  q : Ask
  finalMember : Option String

def key (x : Terminal) := x.finalMember.getD x.q.input.stem

def garga (x : Terminal) :=
  let word := key x
  let family := x.q.input.clan
  onClan x.q (((gargaOuter ++ Early.lohita).contains word ||
    (x.finalMember.isNone && word == "vāja")) &&
    (word != "babhru" || family == .kausika) &&
    (word != "kapi" || family == .angirasa)) .«yañ»

def gargaSpec (x : Terminal) :=
  Eligible x.q.input ∧ Gotra x.q.input ∧
    (key x ∈ gargaOuter ∨ Early.Lohita (key x) ∨
      (x.finalMember = none ∧ key x = "vāja")) ∧
    (key x = "babhru" → x.q.input.clan = .kausika) ∧
    (key x = "kapi" → x.q.input.clan = .angirasa) ∧
     Offer x.q (attach x.q.input .«yañ»)

-- coverage: 4.1.105 | exactGarga | Introduce gotra yañ for gargādi including lohitādi, with the noncompound vāja entry and the Babhru and Kapi restrictions.
-- reading: 4.1.105 | exactGarga | Kāśikā Puṣpā using imputed gotra where intended and Nyāsa on ase, applying 4.1.106–107 before any subsequent feminine luk | Analyzed name and final member, rank, lineage, prior layers and actual genitive construction | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactGarga : RuleExact "4.1.105" garga gargaSpec := by
  constructor
  · intro x
    simp [garga,gargaSpec,clan_iff,Early.lohita_iff,and_assoc,or_assoc,
      Classical.or_iff_not_imp_left]
  · let f := named "garga"
    exact ⟨⟨⟨f,attach f .«yañ»⟩,none⟩,rfl⟩
  · let f := named "suvāja"
    exact ⟨⟨⟨f,attach f .«yañ»⟩,some "vāja"⟩,by decide⟩

/-! The Puṣpā list of aśvādi is read with the individual restrictions
in the Nyāsa and Tattvabodhinī. In particular puṃsi jāta is a
condition on the source. The three prior gotra formations are vailya
with ñyaṅ, ānaḍuhya with yañ and ātreya with ḍhak. They alone require
the young route. Bhāradvāja is the primary name here.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.1.110.htm
-/

def horsePlain :=
  ["aśva","aśman","śaṅkha","bida","puṭa","rohiṇa","kharjūra","kharjūla","piñjūra",
   "bhaḍila","bhaṇḍila","bhaḍita","bhaṇḍita","bhaṇḍika","prahṛta","rāmoda","kṣatra",
   "grīvā","kāśa","golāṅkya","arka","svana","dhvana","pāda","cakra","kula","pavitra",
   "gomin","śyāma","dhūma","dhūmra","vāgmin","viśvānara","kuṭa","veśa","natta","taḍa",
   "naḍa","grīṣma","arha","viśamya","viśālā","giri","capala","cunama","dāsaka","dharma",
   "arjuna","śūdraka","sumanas","durmanas","kṣānta","prācya","kita","kāṇa","cumpa",
   "śraviṣṭhā","vīkṣya","pavindā","kutsa","ātava","kitava","śiva","khadira"]

structure Horse where
  q : Ask
  masculineSource : Bool

def newHorse (x : Horse) :=
  let f := x.q.input
  horsePlain.contains f.stem ||
    (["śapa","bhāradvāja"].contains f.stem && f.clan == .atri) ||
    (f.stem == "jāta" && x.masculineSource)

def pastHorse (f : Family) :=
  [(("vailya" : String),[FamilyNames.Layer.mk .gotra (.other "ñyaṅ")]),
    ("ānaḍuhya",[⟨.gotra,.known .«yañ»⟩])].contains (f.stem,f.history) ||
  (f.stem == "ātreya" && f.history == [⟨.gotra,.known .«ḍhak»⟩] && f.clan == .bharadvaja)

def horse (x : Horse) :=
  let f := x.q.input
  award x.q ((gotra f && newHorse x) || (target f == .young && pastHorse f)) [attach f .«phañ»]

def horseSpec (x : Horse) :=
  let f := x.q.input
  Eligible f ∧
  ((Gotra f ∧ (f.stem ∈ horsePlain ∨
       (f.stem = "śapa" ∨ f.stem = "bhāradvāja") ∧ f.clan = .atri ∨
       f.stem = "jāta" ∧ x.masculineSource)) ∨
   (f.grade = .young ∧ f.feminine = false ∧
      (f.stem = "vailya" ∧ f.history = [⟨.gotra,.other "ñyaṅ"⟩] ∨
       f.stem = "ānaḍuhya" ∧ f.history = [⟨.gotra,.known .«yañ»⟩] ∨
       f.stem = "ātreya" ∧ f.history = [⟨.gotra,.known .«ḍhak»⟩] ∧ f.clan = .bharadvaja))) ∧
  Offer x.q (attach f .«phañ»)

theorem young_iff (f : Family) : target f = .young ↔ f.grade = .young ∧ f.feminine = false := by
  cases a : f.grade <;> cases b : f.feminine <;> simp [target,a,b]

-- coverage: 4.1.110 | exactHorse | Give phañ on the complete aśvādi list with three prior formations reserved for young descent, the clan pairings and the jāta gender condition.
-- reading: 4.1.110 | exactHorse | Puṣpā Kāśikā with Nyāsa and Tattvabodhinī on vailya, ānaḍuhya and ātreya, and Bālamanoramā on puṃsi jāta | Source gender and lexical identity, current genitive analysis, intended grade and clan, preceding affix identities | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactHorse : RuleExact "4.1.110" horse horseSpec := by
  constructor
  · intro x
    simp [horse,horseSpec,award_one,gotra_iff,newHorse,pastHorse,young_iff,and_assoc,or_assoc]
  · let f := {named "ātreya" .young with clan := .bharadvaja, history := [⟨.gotra,.known .«ḍhak»⟩]}
    exact ⟨⟨⟨f,attach f .«phañ»⟩,true⟩,rfl⟩
  · let f := named "jāta"
    exact ⟨⟨⟨f,attach f .«phañ»⟩,false⟩,rfl⟩

/-! Śivādi reopens general descent. This rule is the aṇ grant only.
An independent permission like that of ḍhak on Gaṅgā is not removed.
The special prohibition on Āṅgirasa gotra of Vataṇḍa is respected.
The last two gaṇa rules cover productive disyllabic river names
and a particular replacement. -/

def sivaPlain :=
  ["śiva","prauṣṭha","prauṣṭhika","caṇḍa","jambha","muni","sandhi","bhūri","kuṭhāra",
   "anabhimlāna","kakutstha","kahoḍa","lekha","rodha","khañjana","kohaḍa","piṣṭa",
   "hehaya","khañjāra","khañjāla","surohikā","parṇa","kahūṣa","parila","vataṇḍa",
   "tṛṇa","karṇa","kṣīrahrada","jalahrada","pariṣika","jaṭilika","gophilika","badhirikā",
   "mañjīraka","vṛṣṇika","rekha","ālekhana","viśravaṇa","ravaṇa","vartanākṣa","piṭaka",
   "piṭāka","tṛkṣāka","nabhāka","ūrṇanābha","jaratkāru","utkṣipā","rohitika","āryaśveta",
   "supiṣṭa","kharjūrakarṇa","masūrakarṇa","tūṇakarṇa","mayūrakarṇa","khaḍaraka","takṣan",
   "ṛṣṭiṣeṇa","gaṅgā","vipāśa","yaska","lahya","drugha","ayaḥsthūṇa","bhalandana",
   "virūpākṣa","bhūmi","ilā","sapatnī"]

structure River where
  q : Ask
  river : Bool
  vowels : List Panini.Sound

def river (x : River) :=
  let f := x.q.input
  let w := f.stem
  award x.q
    ((sivaPlain.contains w || (x.river && x.vowels.length == 2) || w == "triveṇī") &&
      !(gotra f && w == "vataṇḍa" && f.clan == .angirasa))
    [atBase f (if w == "triveṇī" then "trivaṇa" else w) .«aṇ»]

def riverSpec (x : River) :=
  let f := x.q.input
  Eligible f ∧
    (f.stem ∈ sivaPlain ∨ x.river ∧ (∃ one two, x.vowels = [one,two]) ∨ f.stem = "triveṇī") ∧
    (Gotra f → f.stem = "vataṇḍa" → f.clan ≠ .angirasa) ∧
    ((f.stem = "triveṇī" ∧ Offer x.q (atBase f "trivaṇa" .«aṇ»)) ∨
     (f.stem ≠ "triveṇī" ∧ Offer x.q (attach f .«aṇ»)))

theorem two_iff (v : List Panini.Sound) : v.length = 2 ↔ ∃ one two, v = [one,two] := by
  cases v with
  | nil => simp
  | cons one t => cases t <;> simp

-- coverage: 4.1.112 | exactSiva | Authorize aṇ in general descent throughout śivādi, including disyllabic river names and triveṇī to trivaṇa, except the restricted Vataṇḍa branch.
-- reading: 4.1.112 | exactSiva | Kāśikā Puṣpā and 4.1.108, with lexical co-grants left independent | Genitive descent and prior layers, lexical source, river identity and segmented vowel nuclei, before phonology | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactSiva : RuleExact "4.1.112" river riverSpec := by
  constructor
  · intro x
    by_cases a : x.q.input.stem = "triveṇī" <;>
      simp [river,riverSpec,award_one,gotra_iff,two_iff,a,atBase,FamilyNames.attach,and_assoc,
        or_assoc,← Bool.not_eq_true, Classical.or_iff_not_imp_left]
  · let f := named "triveṇī" .immediate
    exact ⟨⟨⟨f,atBase f "trivaṇa" .«aṇ»⟩,true,[.i,.e,.i]⟩,rfl⟩
  · let f := {named "vataṇḍa" with clan := .angirasa}
    exact ⟨⟨⟨f,attach f .«aṇ»⟩,false,[.a,.a,.a]⟩,rfl⟩


/-- The Nyāsa takes the verse under 4.1.148 as an exhaustive
enumeration. Each of the three names has an initial ā in the first
syllable and denotes a Sauvīra lineage in the relevant use. The
history records the actual gotra affix. Ṭhak competes with the
specific ordinary continuation, not with the ṇa of 4.1.147. -/
structure Sauvira where
  q : Ask
  sauviraLine : Bool
  contempt : Bool

def elder : List (String × Batch.B068.Affix) :=
  [("bhāgavitti",.«iñ»),("tārṇabindava",.«aṇ»),("ākaśāpeya",.«ḍhak»)]

def alternate (a : Batch.B068.Affix) :=
  if a == .«iñ» then Batch.B068.Affix.phak else .«iñ»

def after (f : Family) (a : Batch.B068.Affix) :=
  f.history == [⟨.gotra,.known a⟩]

def insult (x : Sauvira) :=
  let f := x.q.input
  x.sauviraLine && x.contempt && target f == .young &&
    elder.any (fun (w,a) => award x.q (w == f.stem && after f a)
       [.attach f.source f.stem (.other "ṭhak"),attach f (alternate a)])

def Alternatives (q : Ask) (a : Batch.B068.Affix) :=
  Offer q (.attach q.input.source q.input.stem (.other "ṭhak")) ∨
    q.answer = attach q.input a

def insultSpec (x : Sauvira) :=
  let f := x.q.input
  x.sauviraLine ∧ x.contempt ∧ f.grade = .young ∧ f.feminine = false ∧ Eligible f ∧
   ((f.stem = "bhāgavitti" ∧ f.history = [⟨.gotra,.known .«iñ»⟩] ∧ Alternatives x.q .phak) ∨
    (f.stem = "tārṇabindava" ∧ f.history = [⟨.gotra,.known .«aṇ»⟩] ∧ Alternatives x.q .«iñ») ∨
    (f.stem = "ākaśāpeya" ∧ f.history = [⟨.gotra,.known .«ḍhak»⟩] ∧ Alternatives x.q .«iñ»))

private def elderName : Family :=
  {named "bhāgavitti" .young with history := [⟨.gotra,.known .«iñ»⟩]}

-- coverage: 4.1.148 | exactScorn | For a censured young descendant of the three enumerated vṛddha Sauvīra names allow ṭhak beside phak or iñ as appropriate.
-- reading: 4.1.148 | exactScorn | Nyāsa on the exhaustive verse and Kāśikā on the ordinary alternatives and absence of ṇa | Source name and gotra suffix, connected descent, intended grade and gender, Sauvīra affiliation and censure | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.148.htm
theorem exactScorn : RuleExact "4.1.148" insult insultSpec := by
  constructor
  · intro x
    simp [insult,insultSpec,elder,young_iff,award,start_iff,after,alternate,Alternatives,Offer,
      eq_comm (b := x.q.input.stem),and_assoc,or_assoc,← and_or_left]
  · exact ⟨⟨⟨elderName,attach elderName .phak⟩,true,true⟩,rfl⟩
  · exact ⟨⟨⟨elderName,.attach 1 "bhāgavitti" (.other "ṭhak")⟩,true,false⟩,rfl⟩

example : insult ⟨⟨elderName,.attach 1 "bhāgavitti" (.other "ṭhak")⟩,true,true⟩ := by rfl

/-! The marked ṇya here is distinct in its effects from the tadrāja
of 4.1.172. The transfer at vāmaratha extends to any later use
except accent. For each queried use we give the actual and effective
affixes. Keśinī retains its feminine stem for subsequent operations.
-/
inductive Task where
  | accent | other (name : String)
  deriving DecidableEq

structure RuleUse where
  f : Family
  sourceKsatriya : Bool
  descendantKsatriya : Bool
  casteTerm : Bool
  vedic : Bool
  task : Task
  answer : Proposal
  effective : Option Mark
  preserveFeminine : Bool

def kuruPlain :=
  ["garga","maṅguṣa","ajamāraka","vāvadūka","kavi","mati","vāc","pitṛmat","indrajāli",
   "dāmoṣṇīṣi","gaṇakāri","kaiśori","kāpiñjalādi","kuṭa","śalākā","mura","eraka",
   "abhra","darbha","keśinī","śūrpaṇāya","śyāvanāya","śyāvaratha","śyāvaputra",
   "satyaṃkāra","vaḍabhīkāra","śaṅku","śāka","pathikārin","mūḍha","śakandhu","kartṛ",
   "hartṛ","śākin","inapiṇḍī","vāmaratha"]

def selection (x : RuleUse) :=
  let s := x.f.stem
  kuruPlain.contains s || (s == "kuru" && !x.sourceKsatriya) ||
    (s == "rathakāra" && x.casteTerm) ||
    (s == "samrāj" && x.descendantKsatriya) || (s == "vena" && x.vedic)

def analogy (x : RuleUse) : Mark :=
  if x.f.stem == "vāmaratha" && x.task != .accent then .known .«yañ» else .other "ṇya"

def kuru (x : RuleUse) :=
  let w := x.f.stem
  start x.f && selection x &&
    [(.defer x.f.analysis,none,false),
     (Proposal.attach x.f.source w (.other "ṇya"),some (analogy x),w == "keśinī")].contains
       (x.answer,x.effective,x.preserveFeminine)

def Kurvadi (x : RuleUse) :=
  x.f.stem ∈ kuruPlain ∨ x.f.stem = "kuru" ∧ x.sourceKsatriya = false ∨
  x.f.stem = "rathakāra" ∧ x.casteTerm ∨
  x.f.stem = "samrāj" ∧ x.descendantKsatriya ∨ x.f.stem = "vena" ∧ x.vedic

def kuruSpec (x : RuleUse) :=
  Eligible x.f ∧ Kurvadi x ∧
    ((x.answer = .defer x.f.analysis ∧ x.effective = none ∧ x.preserveFeminine = false) ∨
     (x.answer = .attach x.f.source x.f.stem (.other "ṇya") ∧
      ((x.f.stem = "vāmaratha" ∧ x.task ≠ .accent ∧ x.effective = some (.known .«yañ»)) ∨
       ((x.f.stem ≠ "vāmaratha" ∨ x.task = .accent) ∧ x.effective = some (.other "ṇya"))) ∧
      (x.preserveFeminine ↔ x.f.stem = "keśinī")))

private def chariot : RuleUse :=
  ⟨named "vāmaratha",false,false,false,false,.other "luk",
   .attach 1 "vāmaratha" (.other "ṇya"),some (.known .«yañ»),false⟩

-- coverage: 4.1.151 | exactKuru | Propose non-tadrāja ṇya on kurvādi with the caste and register restrictions, preserving Keśinī and transferring Kāṇvādi yañ behavior except accent at Vāmaratha.
-- reading: 4.1.151 | exactKuru | Puṣpā Kāśikā and Nyāsa distinguishing non-kṣatriya Kuru, caste rathakāra and kṣatriya offspring of samrāj | Source and descendant classifications, register, prior genitive descent, and particular later operation whose effective suffix is queried | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
theorem exactKuru : RuleExact "4.1.151" kuru kuruSpec := by
  constructor
  · intro x
    have sel : selection x ↔ Kurvadi x := by simp [selection,Kurvadi,or_assoc]
    have keep : x.preserveFeminine = (x.f.stem == "keśinī") ↔
        (x.preserveFeminine ↔ x.f.stem = "keśinī") := by
      cases h : x.preserveFeminine <;> simp [← Bool.not_eq_true]
    simp only [kuru,kuruSpec, Bool.and_eq_true,start_iff,sel,List.contains_iff_mem,
      List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,keep,and_assoc]
    by_cases a : x.f.stem = "vāmaratha" <;> by_cases t : x.task = .accent <;>
      simp [analogy,a,t]
  · exact ⟨chariot,rfl⟩
  · exact ⟨{chariot with task := .accent},rfl⟩

/-! Bāhvādi is open, as explicitly stated in the Kāśikā. An
external lexical entry records membership on the relevant terminal
lexeme, including unlisted extensions. A lineage founder in the
ordinary sense must be distinguished from an unrelated bearer of
the same name. The label is not the technical rank gotra. The
special sound instructions are checked here. The gaṇa spelling
udañcu identifies udañc with its nasal retained in the supplied
citation. Independent śiras changes under 6.1.60 are later.
-/
inductive LexicalClass where
  | bahvadi | other (name : String)
  deriving DecidableEq

inductive Usage where
  | lineageFounder | unrelatedNamesake | personalName | other
  deriving DecidableEq

structure OpenEntry where
  targetWord : Terminal
  lexicon : List LexicalClass
  use : Usage

def bahu (x : OpenEntry) :=
  let q := x.targetWord.q
  let w := key x.targetWord
  let edited := if ["amitaujas","sambhūyas","ambhas"].contains w
    then String.mk (q.input.stem.toList.take (q.input.stem.toList.length - 1)) else q.input.stem
  award q (x.lexicon.contains .bahvadi && x.use != .unrelatedNamesake &&
    (w != "udaṅka" || x.use == .personalName || x.use == .lineageFounder))
    [atBase q.input edited .«iñ»]

def bahuSpec (x : OpenEntry) :=
  let q := x.targetWord.q
  let w := key x.targetWord
  Eligible q.input ∧ LexicalClass.bahvadi ∈ x.lexicon ∧ x.use ≠ .unrelatedNamesake ∧
    (w = "udaṅka" → x.use = .personalName ∨ x.use = .lineageFounder) ∧
    (if w = "amitaujas" ∨ w = "sambhūyas" ∨ w = "ambhas" then
       Offer q (atBase q.input (String.mk q.input.stem.toList.dropLast) .«iñ»)
     else Offer q (attach q.input .«iñ»))

-- coverage: 4.1.96 | exactBahu | Give descent iñ on open bāhvādi entries, excluding unrelated namesakes, testing udaṅka and removing s in the three prescribed stems.
-- reading: 4.1.96 | exactBahu | Kāśikā and Nyāsa taking ca as opening the class, with the lineage-founder distinction and gaṇa rules 60–62 | Actual terminal entry and contextual open-class lexicon including extensions, naming use, genitive descent and history, normalized nasal of udañc | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.96.htm
theorem exactBahu : RuleExact "4.1.96" bahu bahuSpec := by
  constructor
  · intro x
    simp [bahu,bahuSpec,award_one,List.dropLast_eq_take,FamilyNames.attach,atBase,and_assoc,or_assoc]
    split <;> simp [Classical.or_iff_not_imp_left]
  · let f := named "amitaujas" .immediate
    exact ⟨⟨⟨⟨f,atBase f "amitauja" .«iñ»⟩,none⟩,[.bahvadi],.lineageFounder⟩,rfl⟩
  · let f := named "bāhu" .immediate
    exact ⟨⟨⟨⟨f,attach f .«iñ»⟩,none⟩,[.bahvadi],.unrelatedNamesake⟩,rfl⟩

end Descent


namespace Sources

open Feminines (Stem fem Feminine fem_iff shortA Ends ends_iff Offer)

/-! 4.1.15 follows the twelve-term text in the project and
Bālamanoramā, which counts the forms through kvarap. The separate
supplement with khyun is not inserted into the text. We follow the
first explanation there for the non-transfer of a lakāra's markers.
The Kāśikā also excludes an augment's ṭ. Ṭ itself can be an indicator
of a root, a nominal or a suffix.

Only actual terminal contributors to the stem's final short a enter
this test. For a suffix, technical denotes its original identity,
residue its marker-stripped shape before substitution. Thus a ḍhak
instance has residue ḍha even if it later appears as eya. For the
ten individually named affixes the technical identity is essential,
e.g. ṭhan is not ṭhak. Aṇ here includes both kṛt and taddhita aṇ.
The separate discussion of ṇa analogies does not change that class.
Subordination is tested on this ending, not inferred from the
compound as a whole. A deleted second aṇ cannot lend its vowel to
a surviving subordinate one in the Āpiśala example.
-/

inductive Origin where
  | root | nominal | suffix (technical residue : String)
  | augment | inheritedLakara
  deriving DecidableEq

structure Entry where
  origin : Origin
  markers : List Char
  subordinate : Bool
  contributesFinal : Bool

structure Candidate where
  s : Stem
  terminal : List Entry
  answered : String × Offer

def namedAffixes := ["aṇ","añ","dvayasac","daghnac","mātrac","tayap","ṭhak","ṭhañ","kañ","kvarap"]

def counts (e : Entry) :=
  e.contributesFinal && !e.subordinate &&
    match e.origin with
    | .root | .nominal => e.markers.contains 'ṭ'
    | .suffix a r => e.markers.contains 'ṭ' || r == "ḍha" || namedAffixes.contains a
    | _ => false

def gives (e : Entry) :=
  e.contributesFinal ∧ e.subordinate = false ∧
  (('ṭ' ∈ e.markers ∧ e.origin ≠ .augment ∧ e.origin ≠ .inheritedLakara) ∨
   ∃ key raw, e.origin = .suffix key raw ∧
      (raw = "ḍha" ∨ key = "aṇ" ∨ key = "añ" ∨ key = "dvayasac" ∨ key = "daghnac" ∨
        key = "mātrac" ∨ key = "tayap" ∨ key = "ṭhak" ∨ key = "ṭhañ" ∨ key = "kañ" ∨ key = "kvarap"))

theorem counts_iff (e : Entry) : counts e ↔ gives e := by
  cases h : e.origin <;> simp [counts,gives,h,namedAffixes,and_assoc,or_assoc]

def twelve (q : Candidate) :=
  fem q.s && shortA q.s && q.terminal.any counts && q.answered == (q.s.word,Offer.ngip)

def twelveSpec (q : Candidate) :=
  Feminine q.s ∧ Ends q.s 'a' ∧ (∃ e ∈ q.terminal, gives e) ∧
    q.answered.1 = q.s.word ∧ q.answered.2 = .ngip

-- coverage: 4.1.15 | exactTwelve | Append ṅīp on a feminine short-a stem when a principal terminal contributor is ṭit, of the ḍha class or one of ten named suffixes.
-- reading: 4.1.15 | exactTwelve | Bālamanoramā on the twelve-term reading and locus of subordination, with the first lakāra analysis and Kāśikā on augments | Stem spelling and gender, terminal units and their markers, actual vowel contribution, subordination and prior suffix histories | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
theorem exactTwelve : RuleExact "4.1.15" twelve twelveSpec := by
  constructor
  · intro q
    simp [twelve,twelveSpec,fem_iff,shortA,ends_iff,List.any_eq_true,counts_iff,Prod.ext_iff,and_assoc]
  · exact ⟨⟨{word := "sauparṇeya"},[⟨.suffix "ḍhak" "ḍha",['k'],false,true⟩],
      "sauparṇeya",.ngip⟩,rfl⟩
  · exact ⟨⟨{word := "āpiśala"},[⟨.suffix "aṇ" "a",['ṇ'],true,true⟩,
      ⟨.suffix "aṇ" "a",['ṇ'],false,false⟩],"āpiśala",.ngip⟩,rfl⟩

end Sources

namespace Utsa

open Domain (Construction allow exactChoice allowSpec Related Valid)

/-! Gaṇa 56 allows vaṣkaya only when uncompounded, as explained
by the Nyāsa on 4.1.86. Other entries allow the terminal-member
interpretation. Use the normalized paṅkti of the Sanskrit Documents
recension, vaṣkaya of the Nyāsa, and the underlying forms triṣṭubh,
anuṣṭubh and uṣṇih. The exceptional sattvantu recitation represents
sat with matup and num, not another common noun. Grīṣma excludes
metres throughout, not Vedic usage as such.
-/

inductive Denotation where
  | country | portion | metre | other
  deriving DecidableEq

structure Site where
  x : Construction
  finalMember : Option String
  denoted : Denotation
  source : String
  suffix : String
  augment : String
  answer : Nat × String × String

def plain :=
  ["utsa","udapāna","vikara","vinoda","mahānada","mahānasa","mahāprāṇa","taruṇa",
   "taluna","dhenu","pṛthivī","paṅkti","jagatī","triṣṭubh","anuṣṭubh","janapada",
   "bharata","uśīnara","pīlu","kula","bhallakīya","rathantara","madhyandina","bṛhat",
   "mahat","kuru","pañcāla","indrāvasāna","uṣṇih","kakubh","suvarṇa","deva"]

def entry (q : Site) := q.finalMember.getD q.x.first.stem

def relevant (q : Site) :=
  plain.contains (entry q) || (entry q == "vaṣkaya" && q.finalMember.isNone) ||
  [("udasthāna",Denotation.country),("pṛṣad",.portion)].contains (entry q,q.denoted) ||
  (entry q == "grīṣma" && q.denoted != .metre) ||
  (q.source,q.suffix,q.augment) == ("sat","matup","num")

def grant (q : Site) :=
  let loc := q.x.first
  Batch.B067.beforeDiv q.x.meaningRule &&
    allow ⟨q.x,.authorize loc.id loc.stem⟩ &&
    relevant q && q.answer == (loc.id,loc.stem,"añ")

def proposal (q : Site) :=
  41083 < q.x.meaningRule ∧ q.x.meaningRule < 44002 ∧ Related q.x ∧
    (entry q ∈ plain ∨ entry q = "vaṣkaya" ∧ q.finalMember = none ∨
     entry q = "udasthāna" ∧ q.denoted = .country ∨
     entry q = "pṛṣad" ∧ q.denoted = .portion ∨
     entry q = "grīṣma" ∧ q.denoted ≠ .metre ∨
     q.source = "sat" ∧ q.suffix = "matup" ∧ q.augment = "num") ∧
   q.answer.1 = q.x.first.id ∧ q.answer.2.1 = q.x.first.stem ∧ q.answer.2.2 = "añ"

private def season : Site :=
  ⟨⟨43016,⟨1,"grīṣma",.stem,7⟩,[⟨2,"bhava",.stem,7⟩]⟩,none,.other,"","","",1,"grīṣma","añ"⟩

-- coverage: 4.1.86 | exactUtsa | Offer añ throughout utsādi in prāgdīvyatīya senses with the uncombined, country, portion, metre and sat plus matup restrictions.
-- reading: 4.1.86 | exactUtsa | Kāśikā and Nyāsa on the full group, together with the terminal-member interpretation in Tattvabodhinī | Connected meaning frame on the chosen derivation branch, source and terminal member, original affix and augment history and denotation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.86.htm
theorem exactUtsa : RuleExact "4.1.86" grant proposal := by
  constructor
  · intro q
    simp [grant,proposal,relevant,Batch.B067.beforeDiv,exactChoice.iff_spec,allowSpec,
      Valid,Prod.ext_iff,and_assoc,or_assoc]
    intro lo hi
    simp [show 41082 < q.x.meaningRule by omega,show q.x.meaningRule < 53001 by omega]
  · exact ⟨season,rfl⟩
  · exact ⟨{season with denoted := .metre},rfl⟩

end Utsa


namespace LineageTerms
open ClassTerms (Denotation jati Jati jati_iff)
open Feminines (Stem main main_iff Principal shortA Ends ends_iff)

/-- Use Puṣpā's śārṅgaravādi list, with the lexical histories
given in the Nyāsa. In particular the kṛt i of ehi is distinct
from an iñ. The a of añ must survive as the final a, as explained
by Bālamanoramā. Mere reference to a wife via a male bearer is
not jāti. The two special names are explicitly prescribed as
names in the gaṇa, with ṅīn rather than ṅīp in order to obtain
the later obligatory shortening. Only affix assignment and the
grade paired with it occur here. -/
inductive Origin where
  | an | dhak | phak | nyang | krtI | yanj | yanjLuk | anj | other
  deriving DecidableEq

def entries : List (String × Origin) :=
  [("śārṅgarava",.an),("kāpaṭava",.an),("gaugulava",.an),("brāhmaṇa",.an),("gautama",.an),
   ("kāmaṇḍaleya",.dhak),("brāhmakṛteya",.dhak),("āniceya",.dhak),("ānidheya",.dhak),
   ("āśokeya",.dhak),("vātsyāyana",.phak),("mauñjāyana",.phak),("kaikaseya",.dhak),
   ("kāvya",.nyang),("śaivya",.nyang),("ehi",.krtI),("paryehi",.krtI),
   ("āśmarathya",.yanj),("audapāna",.an),("vataṇḍa",.yanjLuk)]

structure Input where
  s : Stem
  origin : Origin
  meaning : Denotation
  answer : String × Batch.B067.Affix

def grant (x : Input) :=
  let w := x.s.word
  let qualified := entries.contains (w,x.origin) ||
    ["arāla","caṇḍāla","nṛ","nara"].contains w ||
    (x.origin == .anj && shortA x.s)
  let changed := if ["nṛ","nara"].contains w then "nār" else w
  main x.s && ((jati x.meaning && qualified) ||
    (x.s.name && ["bhogavat","gaurimat"].contains w)) &&
    x.answer == (changed,Batch.B067.Affix.ngIn)

def grantSpec (x : Input) :=
  let w := x.s.word
  Principal x.s ∧
    ((Jati x.meaning ∧ ((w,x.origin) ∈ entries ∨
      w = "arāla" ∨ w = "caṇḍāla" ∨ w = "nṛ" ∨ w = "nara" ∨
      (x.origin = .anj ∧ Ends x.s 'a'))) ∨
      x.s.name ∧ (w = "bhogavat" ∨ w = "gaurimat")) ∧
    x.answer.2 = .ngIn ∧
    ((w = "nṛ" ∨ w = "nara") ∧ x.answer.1 = "nār" ∨
     (w ≠ "nṛ" ∧ w ≠ "nara" ∧ x.answer.1 = w))

-- coverage: 4.1.73 | exactNgin | Select ṅīn on śārṅgaravādi and overt añ class terms including the two special names and the common graded nār stem.
-- reading: 4.1.73 | exactNgin | Puṣpā Kāśikā with Nyāsa on technical origins and gaṇa rules 52–53, Bālamanoramā on actual a of añ | Principal feminine stem, terminal formative history with anj denoting surviving añ, lexical class or name use, before independent shortening | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.73.htm
theorem exactNgin : RuleExact "4.1.73" grant grantSpec := by
  constructor
  · intro x
    by_cases h : x.s.word = "nṛ" <;> by_cases k : x.s.word = "nara" <;>
      simp [grant,grantSpec,main_iff,jati_iff,shortA,ends_iff,Prod.ext_iff,h,k,
        or_assoc,and_assoc,and_left_comm,and_comm]
  · exact ⟨⟨{word := "nṛ"},.other,.species,"nār",.ngIn⟩,rfl⟩
  · exact ⟨⟨{word := "baida"},.anj,.wife,"baida",.ngIn⟩,rfl⟩

end LineageTerms

end Panini.Certified.FeminineDerivations

