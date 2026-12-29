import Panini.RuleExact
import Panini.Certified.NominalBases

/-!
# Conditions on the form of compound members

The analysis supplies the lexical and technical identities of the
parts and their currently exposed sounds in SLP1. Outputs are local
edits before further sandhi. The readings are from the Kāśikā in the
Puṣpā edition, with the numbering of the pinned text. Statements
based on śiṣṭa usage are relative to a supplied collection of actual
citation forms and an independent inventory of ordinary derivations.
-/
namespace Panini.Certified.LengthConditions
open StemLength (Site Length Lengthened longRun long_iff eitherRun either_iff EitherLength)
open NominalBases (Text w ac vowels Evidence attested Attested)

private theorem usage (e : Evidence) (s : Text) :
    attested e s ↔ Attested e s := by
  simp only [attested,Attested,List.contains_iff,List.append_assoc]
  constructor
  · intro h
    exact ⟨_,h,rfl,rfl⟩
  · rintro ⟨⟨id,t⟩,h,rfl,rfl⟩
    exact h

/-! ## Gālava

Here the Kāśikā takes the teacher's name as honorific. We follow
its first analysis of the bhrū group, with actual shortening and
without the alternative teacher's replacement by a. The iyaṅ and
uvaṅ classes are classified upstream, without assuming a glide
has actually been formed before a consonant.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.61.htm
-/
structure Short where
  memberFollows : Bool
  before : Text
  final : Char
  ngi : Bool
  indeclinable : Bool
  glideClass : Bool
  bhruKumsaGroup : Bool
  out : Text

def shortened : Char → Option Char
  | 'I' => some 'i'
  | 'U' => some 'u'
  | 'F' => some 'f'
  | _ => none

def galava (x : Short) :=
  x.memberFollows && !x.ngi && !x.indeclinable &&
  (x.before ++ [x.final] != w "kArIzaganDI") &&
  (x.bhruKumsaGroup || !x.glideClass) &&
  (shortened x.final).any fun c =>
    x.out == x.before ++ [c] || (!x.bhruKumsaGroup && x.out == x.before ++ [x.final])

def ShortPair (a b : Char) :=
  (a = 'I' ∧ b = 'i') ∨ (a = 'U' ∧ b = 'u') ∨ (a = 'F' ∧ b = 'f')
def Galava (x : Short) :=
  x.memberFollows ∧ x.ngi = false ∧ x.indeclinable = false ∧
    x.before ++ [x.final] ≠ w "kArIzaganDI" ∧ (x.bhruKumsaGroup ∨ x.glideClass = false) ∧
    ∃ b, ShortPair x.final b ∧
      (x.out = x.before ++ [b] ∨
        (x.bhruKumsaGroup = false ∧ x.out = x.before ++ [x.final]))

private def eyebrow : Short :=
  ⟨true,w "Br",'U',false,false,true,true,w "Bru"⟩

-- coverage: 6.3.61 | exactGalava | Shorten a long ik optionally before another member, applying the Kāśikā's restrictions and compulsory bhrūkumsādi branch.
-- reading: 6.3.61 | exactGalava | Kāśikā vyavasthitavibhāṣā excludes ṅī, kārīṣagandhī, indeclinables and ordinarily the iyaṅ and uvaṅ classes. Only actual length contrasts are tested. | First member, origin, following-member status, glide class and external bhrūkuṃsādi membership, proposed form. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactGalava : RuleExact "6.3.61" galava Galava := by
  refine ⟨?_,⟨eyebrow,by decide⟩,⟨{eyebrow with bhruKumsaGroup := false},by decide⟩⟩
  intro x
  unfold galava
  unfold shortened
  split <;> simp_all [Galava,ShortPair,and_assoc]

/-! ## Adrí

The ṭi runs from the last vowel through the end, checked here on an
arbitrary proposed cut. The accent is the index from the right of the
new high vowel before later gliding. The pinned apratyaye takes añc
with a suffix intrinsically silent, e.g. kvin. The Puṣpā text has
vapratyaye and illustrates this same suffix. The separate supplementary
provision for Vedic feminine usage is outside this general grant.
-/
structure Direction where
  lexeme : String
  pronominal : Bool
  before : Text
  vowel : Char
  tail : Text
  followingRoot : String
  zeroSuffix : Bool
  out : Text
  highFromEnd : Nat

def adri (x : Direction) :=
  (["vizvak","deva"].contains x.lexeme || x.pronominal) &&
    x.followingRoot == "aYc" && x.zeroSuffix && ac x.vowel && !x.tail.any ac &&
    (x.out.reverse,x.highFromEnd) == ('i' :: 'r' :: 'd' :: 'a' :: x.before.reverse,0)
def Adri (x : Direction) :=
  ((x.lexeme = "vizvak" ∨ x.lexeme = "deva") ∨ x.pronominal) ∧
    x.followingRoot = "aYc" ∧ x.zeroSuffix ∧ x.vowel ∈ vowels ∧
    (∀ c ∈ x.tail, c ∉ vowels) ∧ x.out = x.before ++ w "adri" ∧ x.highFromEnd = 0
private def toward : Direction :=
  ⟨"vizvak",false,w "vizv",'a',['k'],"aYc",true,w "vizvadri",0⟩

-- coverage: 6.3.92 | exactAdri | Replace ṭi of viṣvak, deva or any pronoun by final-accented adri before añc with an intrinsically silent suffix.
-- reading: 6.3.92 | exactAdri | Kāśikā with pinned apratyaye, before the separately proposed Vedic feminine variation. The rule does not require a preserved a of añc. | Lexeme and pronominal class, current first member segmented at the proposed cut, root and suffix analysis of the next member, result and high accent. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactAdri : RuleExact "6.3.92" adri Adri := by
  refine ⟨?_,⟨toward,by decide⟩,⟨{toward with tail := w "aka"},by decide⟩⟩
  intro x
  have h : x.out.reverse = 'i' :: 'r' :: 'd' :: 'a' :: x.before.reverse ↔
      x.out = x.before ++ w "adri" := by
    conv => rhs; rw [← List.reverse_inj]
    simp [show w "adri" = ['a','d','r','i'] by decide]
  simp [adri,Adri,ac,h,and_assoc]


/-! ## Connected speech

Under bahulam a citation is checked in its own construction and
surrounding material. We follow the Kāśikā's further prescriptions
on man-made objects and on the veśa class rather than inferring
their distribution from examples. -/
structure Prefix where
  connected : Bool
  upasarga : Bool
  locus : Site
  next : String
  ghan : Bool
  human : Bool
  fabricated : Bool
  vesaGroup : Bool
  evidence : Evidence

def prefixForm (x : Prefix) :=
  x.connected && x.upasarga && x.locus.right.isEmpty && x.ghan && !x.human &&
    eitherRun x.locus &&
    if ["sAda","kAra"].contains x.next then
      if x.fabricated then longRun x.locus else x.locus.result == x.locus.old
    else x.vesaGroup || attested x.evidence x.locus.result

def PrefixForm (x : Prefix) :=
  x.connected ∧ x.upasarga ∧ x.locus.right = [] ∧ x.ghan ∧ x.human = false ∧
    EitherLength x.locus ∧
    (((x.next = "sAda" ∨ x.next = "kAra") ∧
      ((x.fabricated ∧ Lengthened x.locus) ∨
       (x.fabricated = false ∧ x.locus.result = x.locus.old))) ∨
     (x.next ≠ "sAda" ∧ x.next ≠ "kAra" ∧
       (x.vesaGroup ∨ Attested x.evidence x.locus.result)))

private def wall : Prefix :=
  ⟨true,true,⟨w "pr",'a',[],w "prA"⟩,"kAra",true,false,true,false,⟨1,[],[],[]⟩⟩

-- coverage: 6.3.122 | exactPrefix | Resolve lengthening of a preverb before a ghañ derivative in nonhuman reference under saṃhitā.
-- reading: 6.3.122 | exactPrefix | Kāśikā with sāda and kāra restricted to the fabricated sense for lengthening, free variation for veśādi and other cases by usage. | Preverb with short final candidate, connected speech, lexical and suffix history, referent, external veśādi class and analysed citations. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactPrefix : RuleExact "6.3.122" prefixForm PrefixForm := by
  refine ⟨?_,⟨wall,by decide⟩,⟨{wall with fabricated := false},by decide⟩⟩
  intro x
  by_cases h : x.next = "sAda" <;> by_cases k : x.next = "kAra" <;>
    cases a : x.fabricated <;>
    simp_all [prefixForm,PrefixForm,long_iff,either_iff,usage,and_assoc]

/-- Unit is the analysed constituent whose own last vowel is at
issue. Thus tral contributes tra even inside atra and ṅ-marked ta
is the replacement of tha in the finite form, not arbitrary ta.
We take the marked-ta interpretation of the vṛtti itself, rather
than the Nyāsa's broader pratyāhāra reading
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.133.htm . -/
inductive Origin where
  | word | tral | fromTha | other
  deriving DecidableEq
structure Verse where
  connected : Bool
  rc : Bool
  origin : Origin
  markers : Text
  unit : Site

def verse (x : Verse) :=
  x.connected && x.rc && x.unit.right.isEmpty && longRun x.unit &&
    match x.origin with
    | .word => ["tu","nu","Ga","makzu","ku","uruzya"].contains (String.mk x.unit.old)
    | .tral => String.mk x.unit.old == "tra"
    | .fromTha => x.markers.contains 'N' && String.mk x.unit.old == "ta"
    | .other => false
def VerseSpec (x : Verse) :=
  x.connected ∧ x.rc ∧ x.unit.right = [] ∧ Lengthened x.unit ∧
    ((x.origin = .word ∧
      (x.unit.old = w "tu" ∨ x.unit.old = w "nu" ∨ x.unit.old = w "Ga" ∨
       x.unit.old = w "makzu" ∨ x.unit.old = w "ku" ∨ x.unit.old = w "uruzya")) ∨
     (x.origin = .tral ∧ x.unit.old = w "tra") ∨
     (x.origin = .fromTha ∧ 'N' ∈ x.markers ∧ x.unit.old = w "ta"))

private def carry : Verse := ⟨true,true,.fromTha,['N'],⟨['t'],'a',[],w "tA"⟩⟩

-- coverage: 6.3.133 | exactVerse | Lengthen the final vowel of tu, nu, gha, makṣu, ṅ-marked ta, ku, tra and uruṣya in connected ṛc.
-- reading: 6.3.133 | exactVerse | Kāśikā on the ṅ-marked substitute of tha and Nyāsa identification of tra from tral. The output changes only the unit in question. | Register, contact, constituent boundary and origin, affix markers and proposed unit. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactVerse : RuleExact "6.3.133" verse VerseSpec := by
  refine ⟨?_,⟨carry,by decide⟩,⟨{carry with markers := []},by decide⟩⟩
  intro x
  have eq (s : String) : String.mk x.unit.old = s ↔ x.unit.old = w s := by
    cases s
    simp [w]
  cases h : x.origin <;> simp [verse,VerseSpec,h,long_iff,eq,and_assoc]


/-! ## Received expressions

Pṛṣodara heads an open class in the vṛtti. For a derivation from
an analysed pair of members, collect the uttered shapes of the
same designation from independent śiṣṭa records. A changed shape
can involve deletion, insertion, substitution or any combination.
We remove the unmodified pair and all forms already accounted for
by regular operations. The ordinary list is for that same analysis
and includes its independently generated sandhi variants. No rule
identifiers or exception tags are stored in the citations.
-/
structure Record where
  first : Text
  last : Text
  denotation : Nat
  form : Text
structure Received where
  first : Text
  last : Text
  denotation : Nat
  regular : List Text
  citations : List Record
  out : Text

def collect (x : Received) :=
  ((x.citations.filter fun r =>
      (r.first,r.last,r.denotation) == (x.first,x.last,x.denotation)).map Record.form).filter
      fun t => !((x.first ++ x.last) :: x.regular).contains t
def ReceivedSpec (x : Received) :=
  ∃ r ∈ x.citations, r.first = x.first ∧ r.last = x.last ∧ r.denotation = x.denotation ∧
    r.form = x.out ∧ x.out ≠ x.first ++ x.last ∧ x.out ∉ x.regular

private def belly : Received :=
  ⟨w "pfzad",w "udara",1,[w "pfzadudara"],
    [⟨w "pfzad",w "udara",1,w "pfzodara"⟩],w "pfzodara"⟩

-- coverage: 6.3.109 | exactReceived | Admit received pṛṣodara-type shapes of compound expressions that ordinary rules do not produce.
-- reading: 6.3.109 | exactReceived | Kāśikā open class by śiṣṭa use, permitting deletion, insertion and sound changes. The separate supplements on particular words are independent. | Analysed members, referent, ordinary forms from other rules, independent cited formations and proposed whole form. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactReceived : RuleExact "6.3.109" (fun x => (collect x).contains x.out)
    ReceivedSpec := by
  refine ⟨?_,⟨belly,by decide⟩,⟨{belly with denotation := 2},by decide⟩⟩
  intro x
  simp only [collect,ReceivedSpec,List.contains_iff,List.mem_filter,List.mem_map,
    beq_iff_eq,Prod.mk.injEq,Bool.not_eq_true]
  simp [and_assoc]
  constructor
  · rintro ⟨⟨a,h,g,k,i,e⟩,n,m⟩
    exact ⟨a,h,g,k,i,e,n,m⟩
  · rintro ⟨a,h,g,k,i,e,n,m⟩
    exact ⟨⟨a,h,g,k,i,e⟩,n,m⟩

structure Residual where
  connected : Bool
  locus : Site
  ordinary : List Text
  evidence : Evidence

def extra (x : Residual) :=
  x.connected && longRun x.locus && !x.ordinary.contains x.locus.result &&
    attested x.evidence x.locus.result
private def man : Residual :=
  ⟨true,⟨['p'],'u',w "ruza",w "pUruza"⟩,[w "puruza"],
    ⟨2,[],[],[(2,w "pUruza")]⟩⟩

-- coverage: 6.3.137 | exactResidual | Lengthen a vowel at any cited locus in saṃhitā when independent rules have not provided that long reading.
-- reading: 6.3.137 | exactResidual | Kāśikā śiṣṭa usage, including internal targets such as pūruṣa. The separate śvan supplement is outside the general test. | Segmented expression, contact, ordinary results for that locus and analysed citations in the same use. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
theorem exactResidual : RuleExact "6.3.137" extra
    (fun x => x.connected ∧ Lengthened x.locus ∧ x.locus.result ∉ x.ordinary ∧
      Attested x.evidence x.locus.result) := by
  refine ⟨?_,⟨man,by decide⟩,⟨{man with ordinary := [w "pUruza"]},by decide⟩⟩
  intro x
  simp [extra,long_iff,usage,and_assoc]


/-! ## Interposed suṭ

The Kāśikā's list is open. The Nyāsa explicitly treats the first few
as conventional words whose internal derivations are secondary
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.157.htm .
Accordingly these are the pieces immediately around the insertion
point, after internal changes like duplication in kiṣkindhā. We
give the augment itself with s, before 8.3 or 8.4 changes such
as ṣ in kiṣku or ś in prāyaścitta. The two prescribed dental losses
are included in this very step. For the open class, analysed reports
are taken at that same point before later changes, as for the 6.3
usage rules. As a separate gaṇa provision the verbal pra + tump
construction requires a bovine agent, not a naming sense. It gives
the augmented root with prefix, independent of further inflection.
-/
inductive Sense where
  | country | tree | river | measure | cave | thief | deity | expiation | other
  deriving DecidableEq
structure Su where
  connected : Bool
  naming : Bool
  sense : Sense
  left : String
  right : String
  verbalRoot : Bool
  cowAgent : Bool
  evidence : Evidence
  ordinary : List Text
  out : Text

def names : List (String × String × Sense) :=
  [("pAra","kara",.country),("kAra","kara",.tree),("raTa","pA",.river),
   ("ki","ku",.measure),("ki","kinDA",.cave),("prAya","citta",.expiation),
   ("prAya","citti",.expiation)]
def dental : List (String × String × Sense) :=
  [("tad","kara",.thief),("bfhat","pati",.deity)]
def stems := (names ++ dental).map (fun k => (k.1,k.2.1))
def insertS (l r : Text) := l ++ 's' :: r
def sut (x : Su) :=
  let key := (x.left,x.right,x.sense)
  let form := insertS (w x.left) (w x.right)
  x.connected &&
    if x.verbalRoot then
      (x.left,x.right) == ("pra","tump") && x.cowAgent && x.out == form
    else x.naming &&
      if dental.contains key then x.out == insertS (w x.left).dropLast (w x.right)
      else x.out == form &&
        (names.contains key || (!(stems.contains (x.left,x.right)) &&
        !x.ordinary.contains form && attested x.evidence form))

def Listed (x : Su) :=
  (x.left = "pAra" ∧ x.right = "kara" ∧ x.sense = .country) ∨
  (x.left = "kAra" ∧ x.right = "kara" ∧ x.sense = .tree) ∨
  (x.left = "raTa" ∧ x.right = "pA" ∧ x.sense = .river) ∨
  (x.left = "ki" ∧ x.right = "ku" ∧ x.sense = .measure) ∨
  (x.left = "ki" ∧ x.right = "kinDA" ∧ x.sense = .cave) ∨
  (x.left = "prAya" ∧ x.right = "citta" ∧ x.sense = .expiation) ∨
  (x.left = "prAya" ∧ x.right = "citti" ∧ x.sense = .expiation)
def Lost (x : Su) :=
  (x.left = "tad" ∧ x.right = "kara" ∧ x.sense = .thief) ∨
  (x.left = "bfhat" ∧ x.right = "pati" ∧ x.sense = .deity)
def SuSpec (x : Su) :=
  x.connected ∧
    ((x.verbalRoot ∧ x.left = "pra" ∧ x.right = "tump" ∧ x.cowAgent ∧ x.out = w "prastump") ∨
    (x.verbalRoot = false ∧ x.naming ∧
      (((x.left = "tad" ∧ x.right = "kara" ∧ x.sense = .thief) ∧ x.out = w "taskara") ∨
       ((x.left = "bfhat" ∧ x.right = "pati" ∧ x.sense = .deity) ∧ x.out = w "bfhaspati") ∨
       (¬ Lost x ∧ x.out = w x.left ++ ['s'] ++ w x.right ∧
          (Listed x ∨ ((x.left,x.right) ∉ stems ∧ x.out ∉ x.ordinary ∧ Attested x.evidence x.out))))))

private def thief : Su :=
  ⟨true,true,.thief,"tad","kara",false,false,⟨1,[],[],[]⟩,[],w "taskara"⟩

-- coverage: 6.1.157 | exactSut | Introduce suṭ in connected pāraskara-type designations, including the two final dental losses and the bovine-agent pra plus tump construction.
-- reading: 6.1.157 | exactSut | Kāśikā gaṇa and open class by received use, with Nyāsa on the conventional forms. At the insertion site before retroflexion and palatalization. | Analysed pieces, name and sense, root and agent analysis, saṃhitā, independent ordinary forms and usage evidence, proposed augmented span. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactSut : RuleExact "6.1.157" sut SuSpec := by
  refine ⟨?_,⟨thief,by decide⟩,⟨{thief with sense := .other},by decide⟩⟩
  intro x
  have h : (dental.contains (x.left,x.right,x.sense)) ↔ Lost x := by
    simp [dental,Lost]
  have k : (names.contains (x.left,x.right,x.sense)) ↔ Listed x := by
    simp [names,Listed]
  cases hv : x.verbalRoot
  · by_cases d : Lost x
    · rcases d with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩ <;>
        simp [sut,SuSpec,hv,h₁,h₂,h₃,Lost,dental,
          show insertS (w "tad").dropLast (w "kara") = w "taskara" by decide,
          show insertS (w "bfhat").dropLast (w "pati") = w "bfhaspati" by decide]
    · have hx : dental.contains (x.left,x.right,x.sense) = false := Bool.eq_false_iff.mpr (mt h.mp d)
      have hn := not_or.mp (show ¬ (_ ∨ _) from d)
      simp only [sut,hv,hx,Bool.false_eq_true,if_false,Bool.and_eq_true,Bool.or_eq_true,
        beq_iff_eq,k,usage,Bool.not_eq_true,List.contains_iff]
      simp [SuSpec,hv,d,hn.1,hn.2,insertS,and_assoc]
      intro _ _ e
      rw [e]
  · by_cases a : x.left = "pra" <;> by_cases b : x.right = "tump" <;>
      simp [sut,SuSpec,hv,a,b,and_assoc,
        show insertS (w "pra") (w "tump") = w "prastump" by decide]


/-- Independent controls for the restricted members and the extension.
For the latter the first and last parts of vanaspati are treated as
vana and pati at this site. This example of the open group occurs
in the Bālamanoramā
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.157.htm . -/
theorem sutControls :
    let ritual := {thief with left := "bfhat", right := "pati", sense := .deity,
                               out := w "bfhaspati"}
    let animal := {thief with left := "pra", right := "tump", verbalRoot := true,
                               naming := false, cowAgent := true, out := w "prastump"}
    let tree := {thief with left := "vana", right := "pati", sense := .tree,
                            out := w "vanaspati", evidence := ⟨2,[],[],[(2,w "vanaspati")]⟩}
    sut ritual ∧ ¬ sut {ritual with out := w "bfhatspati"} ∧
    sut animal ∧ ¬ sut {animal with cowAgent := false} ∧
    sut tree ∧ ¬ sut {tree with naming := false} ∧
    ¬ sut {tree with ordinary := [w "vanaspati"]} := by decide

end Panini.Certified.LengthConditions

