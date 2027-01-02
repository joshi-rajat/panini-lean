import Panini.Whole.FieldUse
import Panini.Whole.VrddhiStem
import Panini.Certified.RemainingVoices
import Panini.Certified.Numerals
import Panini.Certified.PronounScope
import Panini.Certified.SecondaryQualities

/-!
# From a connected paraphrase to the exposed suffix in 5.2

Three local calculations on the derivative branch of 4.1.82. Inputs
give lexical keys in their cited senses, cases, semantic evidence and
(where appropriate) register and constituency. No independent phrase,
accent, inflection or global precedence over other grants is inferred.

* For 18–23 search for the actual base of khañ. Compare the computed
  stem with the stipulation only where one is given. The history keeps
  hiyaṅgu even though its pre-īna allomorph has av. Take this u/av
  alternation as local lexical data, then compute initial vṛddhi and
  the vowel contact. See Certified.Fields at 23 and Batch.B102–103.
* For 24–26 and 35 the outputs record an exposed boundary. We use the
  full two lists of Fields. The suffix cites its own lexical exceptions
  to cuṭū, and its final marker is removed. The only vowel-initial
  suffix in this group is aṭhac. The work reading has ordinary bha
  treatment. See Batch.B103 and Certified.RemainingVoices at 1.3.7.
* In 49–53 retain the actual augmentation host before later sound
  changes. In particular the Vedic choice is on the suffix and thuk is
  on the base. The two shorter forms for catur use independent suffixes.
  The final section derives the vatup history of the three pronominal
  hosts from 39. This is an extension of the domains of Whole.Ordinal,
  Whole.MassName and Whole.Quantifier, without extending their later
  phonology to new words.

Kāśikā and the local readings in the imported certificates
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.53.htm
-/

namespace Panini.Whole.NominalCounts

open Batch Certified
open CompoundGender (check)

/-! ## One khañ calculation, seven possible bases -/

structure Context where
  word : String
  second : Option String := none
  role : B102.Case := .other
  place : Nat := 0
  thenPens : List Nat := []
  nowPens : List Nat := []
  days : Nat := 0
  road : Bool := false
  value : Fields.Value := .other
  worker : Nat := 0
  members : List Nat := []
  mixed : Bool := false
  fixedTrade : Bool := false
  labour : Bool := false
  earns : Bool := false
  steps : List Nat := []
  friendship : Fields.Friendship := .other
  product : Fields.Dairy := .other
  designation : Bool := false

inductive Host where
  | pen | horse | hall | well | group | steps | milk
  deriving DecidableEq

def Host.key : Host → String
  | .pen => "goṣṭha" | .horse => "aśva" | .hall => "śālā" | .well => "kūpa"
  | .group => "vrāta" | .steps => "saptapada" | .milk => "hiyaṅgu"

/-- SLP1, with the special u-final represented at the av contact. -/
def Host.sounds : Host → List Char
  | .pen => "gozWa".toList | .horse => "aSva".toList | .hall => "SAlA".toList
  | .well => "kUpa".toList | .group => "vrAta".toList
  | .steps => "saptapada".toList | .milk => "hiyaNgava".toList

def strengthen (h : Host) :=
  match VrddhiStem.seek h.sounds with
  | none => h.sounds
  | some p =>
    if VerbAlternation.initialRun (VrddhiStem.probe [.ny] (FieldUse.expose .khaNy) p p.change)
    then p.change else h.sounds

def spell (cs : List Char) := (Grammar.Phonemes.slpToIAST? (String.mk cs)).getD ""

def stem (h : Host) :=
  let ending := FieldUse.expose .khaNy
  spell (VrddhiStem.clip (strengthen h) ending ++ ending)

def expected : Host → String
  | .pen => "gauṣṭhīna" | .horse => "āśvīna" | .hall => "śālīna"
  | .well => "kaupīna" | .group => "vrātīna" | .steps => "sāptapadīna"
  | .milk => "haiyaṅgavīna"

theorem expansion : FieldUse.expose .khaNy = ['I','n','a'] :=
  ((FieldUse.expose_iff .khaNy _).mpr
    (Or.inl ⟨rfl,by simp [FieldUse.change],['a'],Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩)).symm

private theorem grade (h : Host) : strengthen h =
    ((VrddhiStem.seek h.sounds).map VrddhiStem.Focus.change).getD h.sounds := by
  unfold strengthen
  cases site : VrddhiStem.seek h.sounds with
  | none => rfl
  | some p =>
    have f := (VrddhiStem.seek_iff _ _).mp site
    have permitted : VerbAlternation.initialRun
        (VrddhiStem.probe [.ny] (FieldUse.expose .khaNy) p p.change) = true := by
      rw [VerbAlternation.exactInitial.iff_spec]
      refine ⟨rfl, .inl (by simp [VrddhiStem.probe]), f.2.1, ?_⟩
      rw [← VerbAlternation.raiseSite_iff]
      simp [VerbAlternation.raiseSite,VrddhiStem.probe,VrddhiStem.Focus.change,f.2.2]
    simp [permitted]

theorem stem_eq (h : Host) : stem h = expected h := by
  have hi : VrddhiStem.Cut (strengthen h) := by
    rw [grade, VrddhiStem.Cut]
    cases h <;> decide
  have cut := (VrddhiStem.contact_iff (strengthen h) (FieldUse.expose .khaNy)
    (strengthen h).dropLast).mp (Or.inl ⟨hi,rfl⟩)
  rw [stem,← cut,expansion,grade]
  cases h <;> decide +kernel

def testKha (x : Context) (h : Host) :=
  let a := Fields.Product.affix h.key "khañ"
  let z : Fields.Stipulated := ⟨h.key,"khañ",stem h⟩
  (x.second.isNone &&
    (check Fields.oldPen ⟨⟨x.word,x.place,x.thenPens,x.nowPens⟩,a⟩ ||
     check Fields.rangeOf ⟨⟨x.word,x.role,x.days,x.road⟩,a⟩ ||
     check Fields.living ⟨⟨x.word,x.role,x.worker,x.members,x.mixed,x.fixedTrade,
       x.labour,x.earns⟩,a⟩ ||
     check Fields.companion ⟨⟨x.word,x.steps,x.role,x.friendship⟩,z⟩)) ||
  check Fields.reduce ⟨⟨x.word :: x.second.toList,x.role,x.value⟩,z⟩ ||
  check Fields.fromMilk ⟨⟨x.word,x.second.getD "",x.role,x.product,x.designation⟩,z⟩

def Kha (x : Context) : Host → Prop
  | .pen => x.second = none ∧ x.word = "goṣṭha" ∧
      x.place ∈ x.thenPens ∧ x.place ∉ x.nowPens
  | .horse => x.second = none ∧ x.word = "aśva" ∧ x.role = .gen ∧
      x.days = 1 ∧ x.road = true
  | .hall => x.role = .acc ∧ x.word = "śālā" ∧ x.second = some "praveśana" ∧ x.value = .timid
  | .well => x.role = .acc ∧ x.word = "kūpa" ∧ x.second = some "avatāra" ∧ x.value = .improper
  | .group => x.second = none ∧ x.role = .inst ∧ x.word = "vrāta" ∧ x.mixed = true ∧
      x.fixedTrade = false ∧ x.labour = true ∧ x.earns = true ∧ x.worker ∈ x.members
  | .steps => x.second = none ∧ x.role = .inst ∧ x.word = "pada" ∧ x.steps.length = 7 ∧
      (x.friendship = .bond ∨ x.friendship = .conduct ∨ x.friendship = .bearer true)
  | .milk => x.word = "hyas" ∧ x.second = some "godoha" ∧ x.role = .gen ∧
      x.product = .ghee ∧ x.designation = true

theorem testKha_iff (x : Context) (h : Host) : testKha x h = true ↔ Kha x h := by
  simp only [testKha, Bool.and_eq_true, Bool.or_eq_true, Fields.exactPen.iff_spec,
    Fields.exactDistance.iff_spec, Fields.exactLabour.iff_spec, Fields.exactFriend.iff_spec,
    Fields.exactReduced.iff_spec, Fields.exactGhee.iff_spec, Fields.OldPen, Fields.RangeOf,
    Fields.Living, Fields.Companion, Fields.Reduced, Fields.FromMilk, stem_eq,
    Fields.Product.affix.injEq, Fields.Stipulated.mk.injEq]
  have v : x.second.getD "" = "godoha" ↔ x.second = some "godoha" := by
    cases x.second <;> simp
  have s (k : String) : x.second.toList = [k] ↔ x.second = some k := by
    cases x.second <;> simp
  cases h <;> simp [Kha,Host.key,expected,v,s,and_assoc]

def forms (x : Context) : List Fields.Stipulated :=
  ([Host.pen,.horse,.hall,.well,.group,.steps,.milk].filter (testKha x)).map
    fun h => ⟨h.key,"khañ",stem h⟩

-- connects: Panini.Certified.Fields | Panini.Whole.VrddhiStem | forms_iff | Grade and clip the selected host and compare the resulting exposed stem with each applicable stipulation.
theorem forms_iff (x : Context) (z : Fields.Stipulated) :
    z ∈ forms x ↔ ∃ h, Kha x h ∧ z = ⟨h.key,"khañ",expected h⟩ := by
  have all (h : Host) : h ∈ [Host.pen,.horse,.hall,.well,.group,.steps,.milk] := by
    cases h <;> decide
  simp only [forms,List.mem_map,List.mem_filter,all,true_and,testKha_iff,stem_eq,
    eq_comm (a := z)]

/-! ## The next consonant or vowel

Marker tests use the original affix. Length is immaterial to the
initial stop test. The parallel SLP1 citation retains vowel length.
In this inventory only p, c and ṭ occur as terminal consonants and
all are markers. Ḍaṭ is used again in the next section. -/

inductive Suffix where
  | kunap | jahac | ti | cuncup | canap | athac | dat
  deriving DecidableEq

def label : Suffix → String
  | .kunap => "kuṇap" | .jahac => "jāhac" | .ti => "ti"
  | .cuncup => "cuñcup" | .canap => "caṇap" | .athac => "aṭhac" | .dat => "ḍaṭ"

def raw : Suffix → String
  | .kunap => "kuRap" | .jahac => "jAhac" | .ti => "ti"
  | .cuncup => "cuYcup" | .canap => "caRap" | .athac => "aWac" | .dat => "qaw"

def lex : Suffix → RemainingVoices.Affix
  | .cuncup => .cuncup | .canap => .canap | .jahac => .jahac | _ => .other

def original (s : Suffix) := (raw s).toList.filterMap Grammar.Phonemes.readSound?

def initial (s : Suffix) : RemainingVoices.MarkQuery :=
  ⟨.affix (lex s),true,original s,0,(original s).headD .a⟩

def expose (s : Suffix) : List Char :=
  let xs := (raw s).toList
  let start := if RemainingVoices.markRun (initial s) then xs.tail else xs
  if xs.getLast?.any (['p','c','w'].contains ·) then start.dropLast else start

def body : Suffix → List Char
  | .kunap => "kuRa".toList | .jahac => "jAha".toList | .ti => "ti".toList
  | .cuncup => "cuYcu".toList | .canap => "caRa".toList
  | .athac => "aWa".toList | .dat => ['a']

theorem initial_iff (s : Suffix) :
    RemainingVoices.markRun (initial s) = true ↔ s = .dat := by
  rw [RemainingVoices.exactCutu.iff_spec]
  have h (r : Suffix) : (∃ t, (initial r).sounds = (initial r).proposed :: t) := by
    refine ⟨(original r).tail,?_⟩
    cases r <;> decide +kernel
  simp only [RemainingVoices.markSpec,h,true_and]
  cases s <;> decide +kernel

theorem expose_eq (s : Suffix) : expose s = body s := by
  simp only [expose, initial_iff]
  cases s <;> decide

inductive Sense where
  | ripening | base | known | effort | other
  deriving DecidableEq

structure Nominal where
  key : String
  source : B063.Case
  use : Sense

def nominal (x : Nominal) : Fields.Nominal :=
  ⟨x.key, match x.source with
      | .gen => .gen | .instr => .inst | .acc => .acc | .loc => .loc | _ => .other,
    match x.use with
      | .ripening => .ripening | .base => .base | .known => .known | _ => .other⟩

def work (x : Nominal) : Numerals.Expression :=
  {word := x.key,source := x.source,
   link := if x.use == .effort then .appliesOneself else .other}

def select (x : Nominal) (s : Suffix) :=
  let q : CompoundGender.Query Fields.Nominal Fields.Product :=
    ⟨nominal x,.affix x.key (label s)⟩
  check Fields.ripen q || check Fields.fortnight q || check Fields.fame q ||
    Numerals.prescribes .work ⟨work x,.add (label s)⟩

def Selected (x : Nominal) : Suffix → Prop
  | .kunap => x.source = .gen ∧ x.use = .ripening ∧ Fields.FruitWord x.key
  | .jahac => x.source = .gen ∧ x.use = .base ∧ Fields.BodyWord x.key
  | .ti => x.source = .gen ∧ x.use = .base ∧ x.key = "pakṣa"
  | .cuncup | .canap => x.source = .instr ∧ x.use = .known
  | .athac => x.source = .loc ∧ x.use = .effort ∧ x.key = "karman"
  | .dat => False

theorem select_iff (x : Nominal) (s : Suffix) : select x s = true ↔ Selected x s := by
  have g : (nominal x).role = .gen ↔ x.source = .gen := by
    cases h : x.source <;> simp [nominal,h]
  have i : (nominal x).role = .inst ↔ x.source = .instr := by
    cases h : x.source <;> simp [nominal,h]
  have r : (nominal x).sense = .ripening ↔ x.use = .ripening := by
    cases h : x.use <;> simp [nominal,h]
  have b : (nominal x).sense = .base ↔ x.use = .base := by
    cases h : x.use <;> simp [nominal,h]
  have k : (nominal x).sense = .known ↔ x.use = .known := by
    cases h : x.use <;> simp [nominal,h]
  have e : (work x).link = .appliesOneself ↔ x.use = .effort := by simp [work]
  simp only [select,Bool.or_eq_true,Fields.exactRipening.iff_spec,Fields.exactFirstDay.iff_spec,
    Fields.exactFame.iff_spec,Numerals.exactWork.iff_spec,Fields.Ripening,Fields.FirstDay,
    Fields.Famous,Numerals.workSpec,g,i,r,b,k,e, Fields.Product.affix.injEq,
    Numerals.Ending.add.injEq]
  cases s <;> simp [label, Selected, nominal,work,and_assoc,and_left_comm,and_comm]

def cut (x : Nominal) (cs : List Char) : StemEndings.Junction :=
  let w := x.key.toList
  ⟨cs.head? == some 'a',w.dropLast,w.getLast?.getD ' ',{exposed := cs},w.dropLast.dropLast⟩

def result (x : Nominal) (s : Suffix) :=
  let a := expose s
  let j := cut x a
  let base := if a.head? == some 'a' && StemEndings.nasalCut j then String.mk j.out else x.key
  (base,spell a)

def Boundary (x : Nominal) (s : Suffix) : String × String :=
  match s with
  | .kunap => (x.key,"kuṇa") | .jahac => (x.key,"jāha") | .ti => (x.key,"ti")
  | .cuncup => (x.key,"cuñcu") | .canap => (x.key,"caṇa")
  | .athac => ("karm","aṭha") | .dat => (x.key,"a")

private theorem result_eq (x : Nominal) (s : Suffix) (h : Selected x s) :
    result x s = Boundary x s := by
  have sound : spell (body s) = (Boundary x s).2 := by
    cases s <;> simp only [Boundary] <;> decide +kernel
  simp only [result,expose_eq,sound]
  cases s with
  | athac =>
    have hx : x.key = "karman" := h.2.2
    have ok : StemEndings.nasalCut (cut x (body .athac)) = true := by
      rw [StemEndings.exactNasalCut.iff_spec]
      simp only [cut,hx]
      refine ⟨by trivial,by trivial,by trivial,'a',['n'],rfl,by decide,?_⟩
      simp [StemEndings.vowels]
      decide
    simp only [ok,cut,hx]
    rfl
  | dat => exact False.elim h
  | _ => rfl

def boundaries (x : Nominal) :=
  ([Suffix.kunap,.jahac,.ti,.cuncup,.canap,.athac].filter (select x)).map
    (fun s => (s,result x s))

-- connects: Panini.Certified.Fields | Panini.Certified.Numerals | boundaries_iff | The same case and sense feed both nominal searches, with only work exposing a vowel at an n-final bha base.
-- connects: Panini.Certified.RemainingVoices | Panini.Certified.Fields | boundaries_iff | Determine the live initials of jāhac and both fame suffixes from their original citations.
theorem boundaries_iff (x : Nominal) (s : Suffix) (z : String × String) :
    (s,z) ∈ boundaries x ↔ Selected x s ∧ z = Boundary x s := by
  simp only [boundaries,List.mem_map,List.mem_filter,select_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨_,h⟩,rfl,rfl⟩
    exact ⟨h,result_eq _ _ h⟩
  · rintro ⟨h,rfl⟩
    refine ⟨s,⟨?_,h⟩,rfl,result_eq _ _ h⟩
    cases s <;> first | decide | exact False.elim h

/-! ## Where does an ordinal augment belong?

Use SLP1 character codes for segment identifiers. This keeps an
aspirate at one position. The gap is relative to the host of the
augment before any subsequent sound change. Only the branches under
49–53 are sought, so a negative answer leaves bare ḍaṭ, tīya and
the tamaṭ series open. As in Whole.MassName take u in thuk and its
longer counterparts as pronunciation material. -/

inductive Way where
  | ma | tha | thuk | tithuk | ithuk | cha | yat
  deriving DecidableEq

def marked (b : Numerals.Base) : Way → Numerals.Formation
  | .ma => Numerals.datForm b (.suffixStart "maṭ")
  | .tha => Numerals.datForm b (.suffixStart "thaṭ")
  | .thuk => Numerals.datForm b (.stemEnd "thuk")
  | .tithuk => Numerals.datForm b (.stemEnd "tithuk")
  | .ithuk => Numerals.datForm b (.stemEnd "ithuk")
  | .cha => ⟨"tur",.none,"cha"⟩
  | .yat => ⟨"tur",.none,"yat"⟩

def ordinal (b : Numerals.Base) (w : Way) :=
  let q : Numerals.Ordinal := ⟨b,marked b w⟩
  Numerals.finalN false q || Numerals.finalN true q ||
    Numerals.thuk q || Numerals.tithuk q || Numerals.ithuk q

def Source (b : Numerals.Base) : Way → Prop
  | .ma => Numerals.nContext b
  | .tha => Numerals.nContext b ∧ b.vedic = true
  | .thuk => b.lemma = "ṣaṣ" ∨ b.lemma = "kati" ∨ b.lemma = "katipaya" ∨ b.lemma = "catur"
  | .tithuk => b.lemma = "bahu" ∨ b.lemma = "pūga" ∨ b.lemma = "gaṇa" ∨ b.lemma = "saṅgha"
  | .ithuk => Numerals.counts b ∧ b.lastAffix = some "vatup"
  | .cha | .yat => b.lemma = "catur"

theorem ordinal_iff (b : Numerals.Base) (w : Way) :
    ordinal b w = true ↔ Numerals.ordinalContext b ∧ Source b w := by
  simp only [ordinal,Bool.or_eq_true,Numerals.exactMa.iff_spec,Numerals.exactTha.iff_spec,
    Numerals.exactThuk.iff_spec,Numerals.exactTithuk.iff_spec,Numerals.exactIthuk.iff_spec,
    Numerals.maSpec,Numerals.thaSpec,Numerals.thukSpec,Numerals.tithukSpec,Numerals.ithukSpec]
  cases w <;> simp [Source,marked,Numerals.datForm,← and_or_left]
  exact fun _ hn _ => hn

abbrev Phones := List Nat
def ids (s : String) : Phones := s.toList.map Char.toNat

structure Joint where
  left : Phones
  right : Phones
  gap : Option Nat
  deriving DecidableEq

def attach (front : Bool) (host extra out : Phones) (gap : Option Nat) :=
  gap.any fun g => PronounScope.edgeInsert
    ⟨.augmentOf (if front then .«ṭit» else .kit),host,extra,g,out⟩

theorem attach_iff (front : Bool) (host extra out : Phones) (gap : Option Nat) :
    attach front host extra out gap = true ↔
    (if front then gap = some 0 ∧ out = extra ++ host
     else gap = some host.length ∧ out = host ++ extra) := by
  cases gap with
  | none => cases front <;> simp [attach]
  | some g =>
    cases front <;> simp [attach,PronounScope.exactEdgeAugment.iff_spec,PronounScope.edgeSpec]
    · constructor
      · rintro ⟨l,_,h,rfl,o,rfl⟩
        simp [h,o]
      · rintro ⟨rfl,rfl⟩
        exact ⟨host,[],by simp⟩
    · constructor
      · rintro ⟨_,r,h,g,o,rfl⟩
        simp [h,g,o]
      · rintro ⟨rfl,rfl⟩
        exact ⟨[],host,by simp⟩

def place (f : Numerals.Formation) (s : String) (j : Joint) : Bool :=
  let endPart := (expose .dat).map Char.toNat
  match f.augment with
  | .suffixStart m =>
    let extra := ids (if m == "maṭ" then "m" else "T")
    j.left == ids s && attach true endPart extra j.right j.gap
  | .stemEnd m =>
    let extra := ids (if m == "thuk" then "T" else if m == "tithuk" then "tiT" else "iT")
    j.right == endPart && attach false (ids s) extra j.left j.gap
  | .none =>
    let body := FieldUse.expose (if f.affix == "cha" then .cha else .yat)
    j.gap.isNone && j.left == ids s && j.right == body.map Char.toNat

def Positioned (s : String) (j : Joint) : Way → Prop
  | .ma => j.left = ids s ∧ j.gap = some 0 ∧ j.right = ids "ma"
  | .tha => j.left = ids s ∧ j.gap = some 0 ∧ j.right = ids "Ta"
  | .thuk => j.right = ids "a" ∧ j.gap = some (ids s).length ∧ j.left = ids s ++ ids "T"
  | .tithuk => j.right = ids "a" ∧ j.gap = some (ids s).length ∧ j.left = ids s ++ ids "tiT"
  | .ithuk => j.right = ids "a" ∧ j.gap = some (ids s).length ∧ j.left = ids s ++ ids "iT"
  | .cha => j.gap = none ∧ j.left = ids s ∧ j.right = ids "Iya"
  | .yat => j.gap = none ∧ j.left = ids s ∧ j.right = ids "ya"

theorem place_iff (b : Numerals.Base) (w : Way) (s : String) (j : Joint) :
    place (marked b w) s j = true ↔ Positioned s j w := by
  have ch : FieldUse.expose .cha = ['I','y','a'] :=
    ((FieldUse.expose_iff .cha _).mpr
      (Or.inl ⟨rfl,by simp [FieldUse.change],['a'],by decide⟩)).symm
  cases w <;> simp [place,marked,Numerals.datForm,expose_eq,body,attach_iff,Positioned,
    ch,and_assoc] <;> intro _ _ <;> rfl

/-- A proposed reading must use the spelling of the *selected*
host. The whole original numeral cannot be inserted before cha. -/
def verify (b : Numerals.Base) (w : Way) (s : String) (j : Joint) :=
  let f := marked b w
  ordinal b w && Grammar.Phonemes.slpToIAST? s == some f.stem && place f s j

def HostName (b : Numerals.Base) : Way → String
  | .cha | .yat => "tur"
  | _ => b.lemma

-- connects: Panini.Certified.Numerals | Panini.Certified.PronounScope | verify_iff | The selected ordinal history fixes the host, actual insertion gap and ordered segments on both sides.
theorem verify_iff (b : Numerals.Base) (w : Way) (s : String) (j : Joint) :
    verify b w s j = true ↔ Numerals.ordinalContext b ∧ Source b w ∧
      s ∈ Grammar.Phonemes.iastToSLP (HostName b w) ∧ Positioned s j w := by
  have key : (marked b w).stem = HostName b w := by cases w <;> rfl
  simp only [verify,Bool.and_eq_true,ordinal_iff,beq_iff_eq,key,
    Grammar.Phonemes.conversions_agree,place_iff,and_assoc]

/-! ## A vatup history obtained from the amount construction

Use the yāvat, tāvat and etāvat allomorphs in Batch.B104. The
pre-ordinal lexical shape is supplied by the local replacement of
final ad by āvat. The classification only needs the terminal history,
as in Whole.Quantifier. The second genitive belongs to the new
completion paraphrase, independently of the first two cases. -/

def inherited (q : SecondaryQualities.Extent.Query) (c : B063.Case)
    (m : Numerals.Completion) : Numerals.Base :=
  let vat := q.proposed == .vatup
  let prior : Labels.Stem := if vat then .vatup [] else .other .a []
  {lemma := q.base.dropRight 2 ++ "āvat", source := c, meaning := m
   kind := if Labels.from23 prior then .indefinite else .nonNumeral
   lastAffix := if vat then some "vatup" else none}

def chain (q : SecondaryQualities.Extent.Query) (c : B063.Case)
    (m : Numerals.Completion) (s : String) (j : Joint) :=
  SecondaryQualities.Extent.demonstrative q && verify (inherited q c m) .ithuk s j

def Amount (q : SecondaryQualities.Extent.Query) (s : String) :=
  q.source = .nom ∧ q.target = .gen ∧ q.reading = .amount ∧ q.proposed = .vatup ∧
    ((q.base = "yad" ∧ s ∈ Grammar.Phonemes.iastToSLP "yāvat") ∨
     (q.base = "tad" ∧ s ∈ Grammar.Phonemes.iastToSLP "tāvat") ∨
     (q.base = "etad" ∧ s ∈ Grammar.Phonemes.iastToSLP "etāvat"))

-- connects: Panini.Certified.SecondaryQualities | Panini.Certified.Numerals | chain_iff | The amount suffix on a pronoun supplies both the history and the grammatical numeral label required for ithuk.
theorem chain_iff (q : SecondaryQualities.Extent.Query) (c : B063.Case)
    (m : Numerals.Completion) (s : String) (j : Joint) :
    chain q c m s j = true ↔ Amount q s ∧ c = .gen ∧ m = .completesCount ∧
      j.right = ids "a" ∧ j.gap = some (ids s).length ∧ j.left = ids s ++ ids "iT" := by
  rw [chain,Bool.and_eq_true,SecondaryQualities.Extent.exactAmount.iff_spec,verify_iff]
  have numeral : Labels.from23 (.vatup []) = true :=
    (PronounScope.exactAdditional.iff_spec _).mpr (.inr (.inr (.inl ⟨[],rfl⟩)))
  have aux : (q.base = "yad" ∨ q.base = "tad" ∨ q.base = "etad") ∧
      s ∈ Grammar.Phonemes.iastToSLP (q.base.dropRight 2 ++ "āvat") ↔
      (q.base = "yad" ∧ s ∈ Grammar.Phonemes.iastToSLP "yāvat") ∨
      (q.base = "tad" ∧ s ∈ Grammar.Phonemes.iastToSLP "tāvat") ∨
      (q.base = "etad" ∧ s ∈ Grammar.Phonemes.iastToSLP "etāvat") := by
    constructor
    · rintro ⟨(e|e|e),h⟩ <;> rw [e] at h
      · exact .inl ⟨e,h⟩
      · exact .inr (.inl ⟨e,h⟩)
      · exact .inr (.inr ⟨e,h⟩)
    · rintro (⟨e,h⟩|⟨e,h⟩|⟨e,h⟩) <;> rw [e]
      · exact ⟨.inl rfl,h⟩
      · exact ⟨.inr (.inl rfl),h⟩
      · exact ⟨.inr (.inr rfl),h⟩
  by_cases h : q.proposed = .vatup
  · simp [Amount,← aux,h,inherited,numeral,Numerals.ordinalContext,HostName,Source,
      Numerals.counts,Positioned,and_assoc,and_left_comm,and_comm]
  · simp [h,Amount]

/-! ## Controls from the local examples -/

private def cattle : Context :=
  {word := "goṣṭha",place := 2,thenPens := [1,2],nowPens := [1]}

private def worker : Context :=
  {word := "vrāta",role := .inst,worker := 2,members := [2,3],
   mixed := true,labour := true,earns := true}

private def yesterday : Context :=
  {word := "hyas",second := some "godoha",role := .gen,product := .ghee,designation := true}

example :
    forms cattle = [⟨"goṣṭha","khañ","gauṣṭhīna"⟩] ∧
    forms {cattle with nowPens := [2]} = [] ∧
    forms worker = [⟨"vrāta","khañ","vrātīna"⟩] ∧
    forms {worker with worker := 4} = [] ∧
    forms yesterday = [⟨"hiyaṅgu","khañ","haiyaṅgavīna"⟩] ∧
    forms {yesterday with product := .buttermilk} = [] := by decide +kernel

example :
    forms {word := "kūpa",second := some "avatāra",role := .acc,value := .improper} =
      [⟨"kūpa","khañ","kaupīna"⟩] ∧
    forms {word := "aśva",role := .gen,days := 1,road := true} =
      [⟨"aśva","khañ","āśvīna"⟩] ∧
    forms {word := "pada",role := .inst,steps := List.range 7,friendship := .bearer true} =
      [⟨"saptapada","khañ","sāptapadīna"⟩] ∧
    forms {word := "pada",role := .inst,steps := List.range 7,friendship := .bearer false} =
      [] := by decide +kernel

example :
    boundaries ⟨"pīlu",.gen,.ripening⟩ = [(.kunap,"pīlu","kuṇa")] ∧
    boundaries ⟨"aṅguṣṭha",.gen,.base⟩ = [(.jahac,"aṅguṣṭha","jāha")] ∧
    boundaries ⟨"pakṣa",.gen,.base⟩ = [(.ti,"pakṣa","ti")] ∧
    boundaries ⟨"pakṣa",.gen,.ripening⟩ = [] ∧
    boundaries ⟨"vidyā",.instr,.known⟩ =
      [(.cuncup,"vidyā","cuñcu"),(.canap,"vidyā","caṇa")] ∧
    boundaries ⟨"karman",.loc,.effort⟩ = [(.athac,"karm","aṭha")] ∧
    boundaries ⟨"karman",.gen,.effort⟩ = [] := by decide +kernel

private def five : Numerals.Base := {lemma := "pañcan",kind := .cardinal 5,vedic := true}
private def four : Numerals.Base := {lemma := "catur",kind := .cardinal 4}

example :
    verify five .ma "paYcan" ⟨ids "paYcan",ids "ma",some 0⟩ = true ∧
    verify five .tha "paYcan" ⟨ids "paYcan",ids "Ta",some 0⟩ = true ∧
    verify {five with vedic := false} .tha "paYcan" ⟨ids "paYcan",ids "Ta",some 0⟩ = false ∧
    verify five .tha "paYcan" ⟨ids "paYcanT",ids "a",some 6⟩ = false ∧
    verify {five with firstIsNumeral := true} .ma "paYcan" ⟨ids "paYcan",ids "ma",some 0⟩ =
      false := by decide +kernel

example :
    verify four .thuk "catur" ⟨ids "caturT",ids "a",some 5⟩ = true ∧
    verify four .thuk "catur" ⟨ids "catur",ids "Ta",some 0⟩ = false ∧
    verify four .cha "tur" ⟨ids "tur",ids "Iya",none⟩ = true ∧
    verify four .yat "tur" ⟨ids "tur",ids "ya",none⟩ = true ∧
    verify four .cha "catur" ⟨ids "catur",ids "Iya",none⟩ = false := by decide +kernel

private def amount : SecondaryQualities.Extent.Query := ⟨"yad",.nom,.gen,.amount,.vatup⟩
private def completion : Joint := ⟨ids "yAvatiT",ids "a",some 5⟩

example :
    chain amount .gen .completesCount "yAvat" completion = true ∧
    chain {amount with target := .acc} .gen .completesCount "yAvat" completion = false ∧
    chain amount .gen .physicalFilling "yAvat" completion = false ∧
    chain amount .gen .completesCount "yAvat" {completion with gap := some 4} = false ∧
    verify {lemma := "yāvat",kind := .indefinite,lastAffix := some "matup"}
      .ithuk "yAvat" completion = false := by decide +kernel

end Panini.Whole.NominalCounts
