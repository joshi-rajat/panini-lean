import Panini.Whole.Residual
import Panini.Whole.MemberOrder
import Panini.Whole.VerseCount
import Panini.Grammar.Phonemes
import Panini.Certified.WordIdentity
import Panini.Certified.AccentRemainders
import Panini.Certified.CompoundPitch
import Panini.Certified.FinalAccent

/-!
# Gender, shortening and the two edges of a genitive compound

Take the joined reading of an ordinary residual genitive, dependent 0
and governor 1, with bare inner stems, no aluk, gati, dvigu or other
gender override. The two heads are śālā and kanthā. The first member
is an analyzed phone list with an unambiguous lexical reading. Its IAST
key and SLP1 vowel count come from the same phones. The location links
identify *which* constituent is in Uśīnara. Naming is a separate input.

The Kāśikā on 6.2.123 and 124 explicitly refers to 2.4.25 and 20.
At 125 the repeated ādi places the peak on the first constituent.
At 86 the earlier chātryādi prescription prevails even for neuter
śālā. Use the main lists of the Puṣpā edition throughout.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.47.htm

Output is a stem in SLP1 with one primary tone per vowel. Assume the
two supplied compositional stems need no further internal sandhi or
stem edits beyond neuter shortening. The lexical keys precede that
shortening. No affixal extension, external inflection, dependent tone,
competing accent outside this family or other 6.2.121–140 case is
modeled. Lexical admissibility of the genitive reading is upstream.
-/

namespace Panini.Whole.EndTone

open Batch Certified
open B028 (Gender)
open B132 (Pattern acute nuclei)
open B163 (Phone Stem)
open Grammar.Phonemes (slp)
open Integration.Nasal (spell)

inductive Head where
  | hall | town
  deriving DecidableEq

def Head.key : Head → String
  | .hall => "śālā"
  | .town => "kanthā"

def Head.lex : Head → B028.Head
  | .hall => .shala
  | .town => .kantha

inductive Region where
  | usinara | elsewhere
  deriving DecidableEq

structure Input where
  left : Stem
  head : Head
  links : Residual.Edges
  number : B063.Count := .sg
  gender : Gender := .masc
  named : Bool := false
  places : List (Nat × Region) := []

def width (i : Input) := nuclei (slp i.left)

def Valid (i : Input) := 0 < width i ∧ Residual.Connects i.links 0 1

def admitted (i : Input) :=
  decide (0 < width i) &&
    (Residual.routes i.links (spell i.left) i.head.key i.number).contains
      (.join .tatpurusa [0,1])

theorem admitted_iff (i : Input) : admitted i = true ↔ Valid i := by
  simp [admitted,Valid,Residual.routes_iff]

def analysis (i : Input) : CompoundGender.Tat :=
  {kind := .tat .ordinary, last := i.head.lex, proper := i.named,
   usinara := i.places.contains (1,.usinara)}

def LocatedName (i : Input) := i.named = true ∧ (1,Region.usinara) ∈ i.places

def forced (i : Input) :=
  CompoundGender.check (CompoundGender.tatActions .kantha) ⟨analysis i,.neuter⟩

def optional (i : Input) (g : Gender) :=
  CompoundGender.check (CompoundGender.tatActions .option) ⟨analysis i,g⟩

theorem forced_iff (i : Input) :
    forced i = true ↔ i.head = .town ∧ LocatedName i := by
  rw [forced,CompoundGender.exactKantha.iff_spec]
  cases h : i.head <;>
    simp [CompoundGender.tatSpec,CompoundGender.Condition,CompoundGender.regular,
      analysis,LocatedName,h,Head.lex]

theorem optional_iff (i : Input) (g : Gender) :
    optional i g = true ↔ i.head = .hall ∧ (g = .neuter ∨ g = .fem) := by
  rw [optional,CompoundGender.exactFive.iff_spec]
  cases h : i.head <;>
    simp [CompoundGender.tatSpec,CompoundGender.Condition,CompoundGender.regular,
      analysis,h,Head.lex]

def permit (i : Input) (g : Gender) :=
  if forced i then g == .neuter
  else if optional i .neuter then optional i g
  else CompoundGender.check LexicalNumber.copyLast
    (MemberOrder.agreement i.gender i.head.lex.lexicalGender g)

def GenderOf (i : Input) (g : Gender) :=
  (g = .neuter ∧ (i.head = .hall ∨ LocatedName i)) ∨
  (g = .fem ∧ (i.head = .hall ∨ ¬ LocatedName i))

theorem permit_iff (i : Input) (g : Gender) :
    permit i g = true ↔ GenderOf i g := by
  by_cases l : LocatedName i <;> cases h : i.head <;>
    simp [permit,forced_iff,optional_iff,MemberOrder.gender,GenderOf,h,l,
      Head.lex,B028.Head.lexicalGender]

def genders (i : Input) :=
  if admitted i then [Gender.neuter,.fem].filter (permit i) else []

-- connects: Panini.Whole.Residual | Panini.Certified.CompoundGender | genders_iff | A supported residual genitive licenses two genders for śālā but exactly the geographically appropriate gender for kanthā.
theorem genders_iff (i : Input) (g : Gender) :
    g ∈ genders i ↔ Valid i ∧ GenderOf i g := by
  have only : GenderOf i g → g = .neuter ∨ g = .fem := by
    rintro (⟨h,_⟩ | ⟨h,_⟩)
    · exact .inl h
    · exact .inr h
  simp [genders,List.mem_ite_nil_right,admitted_iff,permit_iff,and_iff_right_of_imp only]

theorem gender_witness (i : Input) : ∃ g, GenderOf i g := by
  by_cases h : LocatedName i
  · exact ⟨.neuter,.inl ⟨rfl,.inr h⟩⟩
  · exact ⟨.fem,.inr ⟨rfl,.inr h⟩⟩

structure Site where
  i : Input
  g : Gender

def formation : Pass Input Unit Site where
  accepts := Valid
  allows i _ s := s.i = i ∧ Valid i ∧ GenderOf i s.g
  run i := (genders i).map fun g => ((),⟨i,g⟩)
  checked := by
    rintro i ⟨⟩ ⟨j,g⟩
    simp only [List.mem_map,Prod.mk.injEq,Site.mk.injEq,true_and,genders_iff]
    constructor
    · rintro ⟨_,⟨v,k⟩,rfl,rfl⟩
      exact ⟨rfl,v,k⟩
    · rintro ⟨rfl,v,k⟩
      exact ⟨g,⟨v,k⟩,rfl,rfl⟩
  progress := by
    intro i
    constructor
    · intro h
      obtain ⟨g,k⟩ := gender_witness i
      exact ⟨(),⟨i,g⟩,rfl,h,k⟩
    · rintro ⟨_,_,_,v,_⟩
      exact v

/-! Preserve the entire prefix when the actual ā is shortened.
The pitch engine receives the resulting SLP1 stem and the unaltered
lexical identities of its two members. -/

def segment (p : Phone) : WordIdentity.Segment :=
  ⟨p.base, match p with
    | .listed sym => if [Sound.a,.i,.u,.«ṛ»,.«ḷ»].contains sym then 2
      else if [Sound.e,.ai,.o,.au].contains sym then 4 else 1
    | _ => 4⟩

def Head.front : Head → Stem
  | .hall => [.listed .«ś»,.aa,.listed .l]
  | .town => [.listed .k,.listed .a,.listed .n,.listed .th]

def wordGender : Gender → WordIdentity.Gender
  | .masc => .masc
  | .fem => .fem
  | .neuter => .neuter

def shortening (s : Site) : WordIdentity.EditQuery :=
  let xs := (s.i.left ++ s.i.head.front).map segment
  ⟨{stage := .stem, gender := wordGender s.g, front := xs, last := segment .aa},
   .short (xs ++ [segment (.listed .a)])⟩

def short (s : Site) :=
  WordIdentity.shortenWhen (·.gender == .neuter) (shortening s)

theorem short_iff (s : Site) : short s = true ↔ s.g = .neuter := by
  rw [short,WordIdentity.exactNeuter.iff_spec]
  have h : WordIdentity.Shortened (shortening s) :=
    ⟨.a,.inl ⟨List.mem_cons_self,rfl⟩,rfl⟩
  have st : (shortening s).stem.stage = .stem := rfl
  rw [WordIdentity.neuterSpec,and_iff_right st,and_iff_left h]
  change wordGender s.g = .neuter ↔ _
  cases s.g <;> simp [wordGender]

def actual (s : Site) :=
  slp (s.i.head.front ++ [if short s then .listed .a else .aa])

def stem (s : Site) := slp s.i.left ++ actual s

def ending : Head → Gender → String
  | .hall,.neuter => "SAla"
  | .hall,_ => "SAlA"
  | .town,.neuter => "kanTa"
  | .town,_ => "kanTA"

theorem actual_eq (s : Site) : actual s = ending s.i.head s.g := by
  simp only [actual,short_iff]
  cases s.i.head <;> cases s.g <;> rfl

theorem stem_count (s : Site) : nuclei (stem s) = width s.i + 2 := by
  rw [stem,Verse.total,actual_eq]
  have h : nuclei (ending s.i.head s.g) = 2 := by cases s.i.head <;> cases s.g <;> rfl
  rw [h]
  rfl

def atStart (i : Input) := acute 0 (width i + 1)
def atJoin (i : Input) := acute (width i) 1
def atEnd (i : Input) := acute (width i + 1) 0

def defaultQuery (s : Site) : AccentRemainders.Samasa :=
  ⟨⟨{base := stem s},atEnd s.i⟩,.elsewhere,actual s,[]⟩

-- connects: Panini.Certified.WordIdentity | Panini.Certified.AccentRemainders | baseline | Verify the general final udātta on the spelling after the gender-dependent stem edit.
theorem baseline (s : Site) : AccentRemainders.compound (defaultQuery s) = true := by
  rw [AccentRemainders.exactCompound.iff_spec]
  refine ⟨.inr rfl,?_,?_,?_⟩
  · change nuclei (stem s) ≠ 0
    rw [stem_count]
    omega
  · change nuclei (stem s) - 1 < nuclei (stem s) + 0
    rw [stem_count]
    omega
  · change atEnd s.i = acute (nuclei (stem s) - 1)
      (nuclei (stem s) + 0 - (nuclei (stem s) - 1) - 1)
    rw [stem_count]
    simp [atEnd]
    congr 1
    omega

/-! Compare both kinds of first-member prescription with the
second-member proposals. The all-low slot fillers are unread by
these four absolute assignments. -/

def frame (s : Site) : FinalAccent.Frame :=
  {left := ⟨spell s.i.left,{lexical := .low},List.replicate (width s.i - 1) {lexical := .low}⟩,
   right := ⟨s.i.head.key,{lexical := .low},[{lexical := .low}]⟩,
   kind := .tatpurusa, sourceCase := .genitive, named := s.i.named,
   gender := match s.g with
     | .masc => .masculine | .fem => .feminine | .neuter => .neuter}

def boundary (s : Site) : CompoundPitch.Boundary :=
  {x := ⟨spell s.i.left,⟨.low,.low⟩,List.replicate (width s.i - 1) ⟨.low,.low⟩⟩,
   y := ⟨s.i.head.key,⟨.low,.low⟩,[⟨.low,.low⟩]⟩,
   form := .genitive, named := s.i.named,
   gender := match s.g with
     | .masc => .masculine | .fem => .feminine | .neuter => .neuter}

def fTone : B132.Tone → FinalAccent.Pitch
  | .low => .low | .udatta => .high | .svarita => .svarita

def cTone : B132.Tone → CompoundPitch.Pitch
  | .low => .low | .udatta => .high | .svarita => .svarita

def school (s : Site) :=
  CompoundPitch.applyPitch .initial false
    (CompoundPitch.withHead CompoundPitch.chatri "śālā")
    ⟨boundary s,(atStart s.i).map cTone⟩

def townFirst (s : Site) :=
  FinalAccent.run .leftFirst FinalAccent.earlier ⟨frame s,(atStart s.i).map fTone⟩

def headFirst (s : Site) :=
  let q : FinalAccent.Query := ⟨frame s,(atJoin s.i).map fTone⟩
  FinalAccent.run .rightFirst (FinalAccent.neuter "śālā") q ||
    FinalAccent.run .rightFirst (FinalAccent.neuter "kanthā") q

def School (i : Input) :=
  spell i.left ∈ ["chātri","aili","bhāṇḍi","vyāḍi","āpiśali","ākhaṇḍi","āpāri","gaumi"]

def Local (i : Input) :=
  spell i.left ∈ ["cihaṇa","maḍara","maḍḍara","vaitula","paṭatka","caittālikarṇa","kukkuṭa","cikkaṇa"]

def Front (i : Input) (g : Gender) :=
  (i.head = .hall ∧ School i) ∨ (i.head = .town ∧ g = .neuter ∧ Local i)

private theorem school_pattern (s : Site) (h : 0 < width s.i) :
    CompoundPitch.Realizes .initial (boundary s) ((atStart s.i).map cTone) := by
  rw [CompoundPitch.realizes_iff]
  have n : width s.i + 1 = width s.i - 1 + 2 := by omega
  simp only [atStart,n,acute,B132.lows,List.replicate_zero,List.nil_append,
    List.map_cons,List.map_replicate,CompoundPitch.score,CompoundPitch.silence,
    CompoundPitch.Member.all,boundary,List.map_append]
  rw [← List.replicate_append_replicate]
  rfl

private theorem local_pattern (s : Site) (h : 0 < width s.i) :
    FinalAccent.Pattern .leftFirst (frame s) ((atStart s.i).map fTone) := by
  rw [FinalAccent.pattern_iff]
  have n : width s.i + 1 = width s.i - 1 + 2 := by omega
  simp only [atStart,n,acute,B132.lows,List.replicate_zero,List.nil_append,
    List.map_cons,List.map_replicate,FinalAccent.score,FinalAccent.mute,
    FinalAccent.Member.all,frame,List.map_append]
  rw [← List.replicate_append_replicate]
  rfl

private theorem right_pattern (s : Site) (h : 0 < width s.i) :
    FinalAccent.Pattern .rightFirst (frame s) ((atJoin s.i).map fTone) := by
  rw [FinalAccent.pattern_iff]
  cases n : width s.i with
  | zero => omega
  | succ k =>
    simp only [atJoin,acute,B132.lows,n,List.replicate_succ,List.map_cons,
      List.map_append,FinalAccent.score,FinalAccent.mute,FinalAccent.Member.all,
      frame,Nat.add_sub_cancel,List.map_replicate]
    rfl

theorem front_iff (s : Site) (h : 0 < width s.i) :
    (school s || townFirst s) = true ↔ Front s.i s.g := by
  simp only [Bool.or_eq_true,school,townFirst,CompoundPitch.exactSchool.iff_spec,
    FinalAccent.exactCihana.iff_spec,CompoundPitch.Assign,FinalAccent.Assign,
    school_pattern s h,local_pattern s h,and_true]
  cases a : s.i.head <;> cases b : s.g <;>
    simp [CompoundPitch.School,boundary,frame,Front,School,Local,a,b,Head.key]

theorem head_iff (s : Site) (h : 0 < width s.i) :
    headFirst s = true ↔ s.g = .neuter := by
  simp only [headFirst,Bool.or_eq_true,FinalAccent.exactHall.iff_spec,
    FinalAccent.exactTown.iff_spec,FinalAccent.Assign,right_pattern s h,and_true]
  cases a : s.i.head <;> cases b : s.g <;> simp [frame,Head.key,a,b]

structure Result where
  gender : Gender
  text : String
  tones : Pattern
  deriving DecidableEq

def tier (s : Site) :=
  if school s || townFirst s then atStart s.i
  else if headFirst s then atJoin s.i
  else atEnd s.i

def Pitched (i : Input) (g : Gender) (t : Pattern) :=
  (Front i g ∧ t = acute 0 (width i + 1)) ∨
  (¬ Front i g ∧ g = .neuter ∧ t = acute (width i) 1) ∨
  (¬ Front i g ∧ g ≠ .neuter ∧ t = acute (width i + 1) 0)

theorem tier_iff (s : Site) (h : 0 < width s.i) (t : Pattern) :
    t = tier s ↔ Pitched s.i s.g t := by
  unfold tier
  split
  · next u =>
    have a := (front_iff s h).mp u
    simp [Pitched,atStart,a]
  · next u =>
    have a := mt (front_iff s h).mpr u
    simp only [Pitched,a,false_and,not_false_eq_true,true_and,false_or]
    split
    · next b => simp [atJoin,(head_iff s h).mp b]
    · next b => simp [atEnd,mt (head_iff s h).mpr b]

def emit (s : Site) : Result := ⟨s.g,stem s,tier s⟩

def voice (s : Site) :=
  if decide (0 < width s.i) && AccentRemainders.compound (defaultQuery s)
  then [((),emit s)] else []

def Reading (s : Site) (o : Result) :=
  0 < width s.i ∧ o.gender = s.g ∧
    o.text = slp s.i.left ++ ending s.i.head s.g ∧ Pitched s.i s.g o.tones

theorem voice_iff (s : Site) (o : Result) : ((),o) ∈ voice s ↔ Reading s o := by
  obtain ⟨g,w,t⟩ := o
  by_cases h : 0 < width s.i
  · simp [voice,baseline,h,emit,Reading,stem,actual_eq,← tier_iff s h]
  · simp [voice,h,Reading]

def accent : Pass Site Unit Result where
  accepts s := 0 < width s.i
  allows s _ o := Reading s o
  run := voice
  checked := by rintro s ⟨⟩ o; exact voice_iff s o
  progress s := by
    constructor
    · intro h
      exact ⟨(),emit s,(voice_iff ..).mp (by simp [voice,h,baseline])⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem feeds : formation.Feeds accent := by
  rintro i _ s ⟨e,v,_⟩
  change 0 < width s.i
  rw [e]
  exact v.1

def grammar := formation.chain accent feeds
def generate (i : Input) := grammar.outputs i

def Derives (i : Input) (o : Result) :=
  Valid i ∧ GenderOf i o.gender ∧
  o.text = slp i.left ++ ending i.head o.gender ∧ Pitched i o.gender o.tones

-- connects: Panini.Certified.CompoundGender | Panini.Certified.FinalAccent | exact | From a supported genitive to the exact gender, shortened or retained stem, and winning pitch including both lexical exceptions.
theorem exact (i : Input) (o : Result) : o ∈ generate i ↔ Derives i o := by
  rw [generate,Pass.realizes]
  change (∃ p : Unit × Site × Unit,
    (p.2.1.i = i ∧ Valid i ∧ GenderOf i p.2.1.g) ∧ Reading p.2.1 o) ↔ _
  constructor
  · rintro ⟨⟨_,⟨j,g⟩,_⟩,⟨e,h,k⟩,_,q,w,t⟩
    change j = i at e
    change o.gender = g at q
    subst j g
    exact ⟨h,k,w,t⟩
  · rintro ⟨v,k,w,t⟩
    exact ⟨((),⟨i,o.gender⟩,()),⟨rfl,v,k⟩,v.1,rfl,w,t⟩

/-- Every permitted gender has an actual continuation. -/
theorem continues (i : Input) (g : Gender) (v : Valid i) (k : GenderOf i g) :
    emit ⟨i,g⟩ ∈ generate i := by
  rw [exact]
  refine ⟨v,k,?_,(tier_iff ⟨i,g⟩ v.1 _).mp rfl⟩
  simp [emit,stem,actual_eq]

theorem productive (i : Input) : generate i ≠ [] ↔ Valid i := by
  constructor
  · intro h
    obtain ⟨o,u⟩ := List.exists_mem_of_ne_nil _ h
    exact ((exact i o).mp u).1
  · intro v
    obtain ⟨g,k⟩ := gender_witness i
    exact List.ne_nil_of_mem (continues i g v k)

/-- The only branching is a filter of two genders. Each produces one
result, and no pass iterates on its own output. The phoneme, location
and dependency scans recurse structurally on their input lists. -/
theorem generated (i : Input) :
    generate i = (genders i).map fun g => emit ⟨i,g⟩ := by
  rw [generate,grammar,Pass.outputs_chain]
  have a : formation.outputs i = (genders i).map (fun g => Site.mk i g) := by
    simp [Pass.outputs,formation,Function.comp_def]
  rw [a,List.flatMap_map]
  have aux (xs : List Gender) (h : ∀ g ∈ xs, g ∈ genders i) :
      xs.flatMap (fun g => accent.outputs ⟨i,g⟩) = xs.map (fun g => emit ⟨i,g⟩) := by
    induction xs with
    | nil => rfl
    | cons g gs ih =>
      have v := ((genders_iff i g).mp (h g List.mem_cons_self)).1.1
      have one : accent.outputs ⟨i,g⟩ = [emit ⟨i,g⟩] := by
        simp [accent,Pass.outputs,voice,v,baseline]
      rw [List.flatMap_cons,one,ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
      rfl
  exact aux _ fun _ h => h

theorem bounded (i : Input) : (generate i).length ≤ 2 := by
  rw [generated,List.length_map]
  unfold genders
  split
  · exact List.length_filter_le _ _
  · decide

theorem single_peak (i : Input) (o : Result) (u : o ∈ generate i) :
    o.tones.length = nuclei o.text ∧ o.tones.count .udatta = 1 := by
  obtain ⟨_,_,w,t⟩ := (exact i o).mp u
  have len : nuclei o.text = width i + 2 := by
    rw [w]
    simpa only [stem,actual_eq] using stem_count ⟨i,o.gender⟩
  rw [len]
  have peak (l r : Nat) (a : l + (r + 1) = width i + 2) :
      (acute l r).length = width i + 2 ∧ (acute l r).count .udatta = 1 :=
    ⟨(B132.one_peak l r).1.trans a,(B132.one_peak l r).2.2⟩
  rcases t with ⟨_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> rw [h] <;> apply peak <;> omega

/-- Recover the exact source of a contour shared by different genders.
A merely optional neuter is insufficient. Its regular second-member
accent must actually have lost to the earlier first-member exception. -/
-- connects: Panini.Certified.CompoundPitch | Panini.Certified.FinalAccent | shared_iff | Precisely the chātryādi hall compounds admit one and the same contour with both neuter and feminine forms.
theorem shared_iff (i : Input) :
    (∃ a b t, (⟨.neuter,a,t⟩ : Result) ∈ generate i ∧
      (⟨.fem,b,t⟩ : Result) ∈ generate i) ↔ Valid i ∧ i.head = .hall ∧ School i := by
  constructor
  · rintro ⟨a,b,t,n,f⟩
    obtain ⟨v,ng,_,nt⟩ := (exact i _).mp n
    obtain ⟨_,fg,_,ft⟩ := (exact i _).mp f
    have hall : i.head = .hall := by
      simp [GenderOf] at ng fg
      exact ng.elim id fun l => fg.resolve_right (fun q => q l)
    refine ⟨v,hall,?_⟩
    apply Classical.byContradiction
    intro no
    simp [Pitched,Front,hall,no] at nt ft
    exact B132.different_sites (Nat.ne_of_lt (Nat.lt_succ_self _)) (nt.symm.trans ft)
  · rintro ⟨v,h,k⟩
    refine ⟨slp i.left ++ ending i.head .neuter,slp i.left ++ ending i.head .fem,
      atStart i,(exact ..).mpr ⟨v,.inl ⟨rfl,.inl h⟩,rfl,?_⟩,
      (exact ..).mpr ⟨v,.inr ⟨rfl,.inl h⟩,rfl,?_⟩⟩ <;>
      exact .inl ⟨.inl ⟨h,k⟩,rfl⟩

/-! Kāśikā examples in the stem domain. The location and edge changes
are counterfactual controls on the same phonological data. -/

private def hall : Input :=
  {left := [.listed .b,.listed .r,.aa,.listed .h,.listed .m,.listed .a,
     .listed .«ṇ»,.listed .a],head := .hall,links := Residual.family}

private def chatri : Input :=
  {hall with left := [.listed .ch,.aa,.listed .t,.listed .r,.listed .i]}

private def town : Input :=
  {left := [.listed .c,.listed .a,.listed .p,.listed .p,.listed .a],head := .town,
   named := true,places := [(1,.usinara)],links := Residual.family}

private def cihana : Input :=
  {town with left := [.listed .c,.listed .i,.listed .h,.listed .a,.listed .«ṇ»,.listed .a]}

theorem hall_contrast :
    generate hall =
      [⟨.neuter,"brAhmaRaSAla",[.low,.low,.low,.udatta,.low]⟩,
       ⟨.fem,"brAhmaRaSAlA",[.low,.low,.low,.low,.udatta]⟩] ∧
    generate chatri =
      [⟨.neuter,"CAtriSAla",[.udatta,.low,.low,.low]⟩,
       ⟨.fem,"CAtriSAlA",[.udatta,.low,.low,.low]⟩] := by decide +kernel

theorem place_contrast :
    generate town = [⟨.neuter,"cappakanTa",[.low,.low,.udatta,.low]⟩] ∧
    generate cihana = [⟨.neuter,"cihaRakanTa",[.udatta,.low,.low,.low,.low]⟩] ∧
    generate {cihana with places := [(0,.usinara),(1,.elsewhere)]} =
      [⟨.fem,"cihaRakanTA",[.low,.low,.low,.low,.udatta]⟩] ∧
    generate {cihana with named := false} =
      [⟨.fem,"cihaRakanTA",[.low,.low,.low,.low,.udatta]⟩] := by decide +kernel

theorem rejected :
    generate {town with links := [(⟨2,[.connection]⟩,0),(⟨1,[.connection]⟩,2)]} = [] ∧
    generate {hall with left := [.listed .t]} = [] := by decide +kernel

end Panini.Whole.EndTone
