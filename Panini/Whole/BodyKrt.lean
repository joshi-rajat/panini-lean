import Panini.Certified.KrtQualifications
import Panini.Certified.WordJoins
import Panini.Whole.PresentGrade
import Panini.Whole.Pass

/-!
# Two effects of the marked suffix of an object compound

At 3.2.29 nāsikā takes both roots and stana only dheṭ. The two explicit
objects at 30 and the three additions in Puṣpā take both roots. At 38
priya and vaśa go with vad. These are left members of agentive upapada
compounds, distinct from the bahuvrīhi readings of final nāsikā or stana.
We compare the special grants alone. An empty answer says nothing about
other suffixes, including the earlier general aṇ and ka, or other roots.

The dependency analysis supplies a nominal linked to an event, its role,
the predicate token, preverbs and intended interpretation. Assume simple
declinable members with ordinary internal suP loss, the relevant bhvādi
entries, a vacant sign slot and ordinary non-Vedic use. We take dheṭ as
dhe before śap. The citation a of dhama is treated as a vowel, as in
PresentGrade, and it coalesces internally before the a of śap. We keep
the actual m of mum in the SLP1 output before anusvāra or assimilation.
No 3.2.37 frozen locus form, feminine extensions, tone or outer endings.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
  (29–30 and 38, including ghaṭī, khārī and vāta under ca)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.29.htm
  (Nyāsa on dhama and Bālamanoramā on shortening before mum)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.38.htm
  (kh for mum, khac distinguished from khaś)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.67.htm
  (Kāśikā numbering, śit gives śap or a class sign)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.97.htm
-/

namespace Panini.Whole.BodyKrt
open Certified Batch Derivation
open B008 (Phone oral)

inductive Noun where
  | nose | breast | tube | fist | pot | measure | wind | dear | power
  deriving DecidableEq

def Noun.key : Noun → String
  | .nose => "nāsikā" | .breast => "stana" | .tube => "nāḍī"
  | .fist => "muṣṭi" | .pot => "ghaṭī" | .measure => "khārī"
  | .wind => "vāta" | .dear => "priya" | .power => "vaśa"

def Noun.init : Noun → String
  | .nose => "nAsik" | .breast => "stan" | .tube => "nAq"
  | .fist => "muzw" | .pot => "Gaw" | .measure => "KAr"
  | .wind => "vAt" | .dear => "priy" | .power => "vaS"

def Noun.last : Noun → Char
  | .nose => 'A' | .tube | .pot | .measure => 'I' | .fist => 'i'
  | _ => 'a'

inductive Verb where
  | blow | suck | say
  deriving DecidableEq

def Verb.key : Verb → String
  | .blow => "dhmā" | .suck => "dheṭ" | .say => "vad"

inductive Ending where
  | khash | khac
  deriving DecidableEq

def Ending.key : Ending → String
  | .khash => "khaś" | .khac => "khac"

structure Input where
  noun : Noun
  verb : Verb
  predicate : Nat
  governor : Nat
  role : AgentNouns.Link := .object
  meaning : AgentNouns.Meaning := .agent
  prep : List String := []

def frame (x : Input) : AgentNouns.Frame :=
  {base := .root x.verb.key, word := x.noun.key, prep := x.prep,
   link := x.role, meaning := x.meaning}

def probe (x : Input) (a : Ending) := AgentNouns.attach (frame x) a.key

def bodyGrant (x : Input) :=
  AgentNouns.nose (probe x .khash) || KrtQualifications.tubes (probe x .khash)

def speechGrant (x : Input) := AgentNouns.speech (probe x .khac)

def Context (x : Input) :=
  x.governor = x.predicate ∧ x.meaning = .agent ∧ x.prep = [] ∧ x.role = .object

/-- Group by the root, independently of the split between the two rules. -/
def Shared (n : Noun) :=
  n = .nose ∨ n = .tube ∨ n = .fist ∨ n = .pot ∨ n = .measure ∨ n = .wind

def Body (x : Input) :=
  (x.verb = .blow ∧ Shared x.noun) ∨
  (x.verb = .suck ∧ (Shared x.noun ∨ x.noun = .breast))

def Speech (x : Input) := x.verb = .say ∧ (x.noun = .dear ∨ x.noun = .power)

def Domain (x : Input) := Context x ∧ (Body x ∨ Speech x)

def Eligible (x : Input) (a : Ending) :=
  Context x ∧ ((Body x ∧ a = .khash) ∨ (Speech x ∧ a = .khac))

theorem takes (x : Input) (a : Ending) : AgentNouns.Takes (probe x a) a.key :=
  ⟨_,rfl,(AgentNouns.formation_iff ..).mpr rfl⟩

open AgentNouns in
-- connects: Panini.Certified.AgentNouns | Panini.Certified.KrtQualifications | body_iff | The asymmetric anatomical pairing and both roots with the extended tube group feed one marked formation.
theorem body_iff (x : Input) :
    bodyGrant x = true ↔ Object (frame x) ∧ Body x := by
  have h : Takes (probe x .khash) "khaś" := takes x .khash
  have f : (probe x .khash).f = frame x := rfl
  rw [bodyGrant,Bool.or_eq_true,exactNose.iff_spec,KrtQualifications.exactTubes.iff_spec]
  simp only [NoseSpec,KrtQualifications.Tubes,h,and_true,f,← and_or_left]
  apply and_congr_right
  intro _
  simp only [frame,Body,Shared]
  generalize x.verb = r
  generalize x.noun = n
  cases r <;> cases n <;> decide

open AgentNouns in
theorem speech_iff (x : Input) :
    speechGrant x = true ↔ Object (frame x) ∧ Speech x := by
  have h : Takes (probe x .khac) "khac" := takes x .khac
  have f : (probe x .khac).f = frame x := rfl
  simp only [speechGrant,exactSpeech.iff_spec,SpeechSpec,h,and_true,f]
  apply and_congr_right
  intro _
  simp only [frame,Speech]
  generalize x.verb = r
  generalize x.noun = n
  cases r <;> cases n <;> decide

def choose (x : Input) : Option Ending :=
  if x.governor != x.predicate then none
  else if bodyGrant x then some .khash
  else if speechGrant x then some .khac else none

theorem choose_iff (x : Input) (a : Ending) :
    choose x = some a ↔ Eligible x a := by
  have ctx : Context x ↔ x.governor = x.predicate ∧ AgentNouns.Object (frame x) := by
    simp [Context,AgentNouns.Object,AgentNouns.Plain,frame,and_assoc]
  have apart : Body x → ¬ Speech x := by
    rintro (⟨e,_⟩|⟨e,_⟩) ⟨s,_⟩ <;> simp [e] at s
  by_cases eq : x.governor = x.predicate
  · by_cases b : Body x
    · simp [choose,body_iff,speech_iff,eq,Eligible,ctx,b,apart b,eq_comm (a := a)]
    · simp [choose,body_iff,speech_iff,eq,Eligible,ctx,b,and_assoc,eq_comm (a := a)]
  · simp [choose,eq,Eligible,ctx]

structure Seed where
  noun : Noun
  verb : Verb
  ending : Ending
  deriving DecidableEq

def seed (x : Input) (a : Ending) : Seed := ⟨x.noun,x.verb,a⟩

def grant : Pass Input Ending Seed where
  accepts := Domain
  allows x a s := Eligible x a ∧ s = seed x a
  run x := (choose x).toList.map fun a => (a,seed x a)
  checked := by
    intro x a s
    simp [choose_iff,eq_comm (a := s)]
    constructor
    · rintro ⟨_,h,rfl,rfl⟩
      exact ⟨h,rfl⟩
    · exact fun ⟨h,e⟩ => ⟨a,h,rfl,e⟩
  progress := by
    intro x
    constructor
    · rintro ⟨c,b|p⟩
      · exact ⟨.khash,_,⟨c,.inl ⟨b,rfl⟩⟩,rfl⟩
      · exact ⟨.khac,_,⟨c,.inr ⟨p,rfl⟩⟩,rfl⟩
    · rintro ⟨_,_,⟨c,(⟨b,_⟩|⟨p,_⟩)⟩,_⟩
      · exact ⟨c,.inl b⟩
      · exact ⟨c,.inr p⟩

/-! Both citations produce a. The heard vowel alone loses the distinction
which licenses śap. Keep each deleted phone as one unit, including kh. -/

def kh : Phone := .c (.stop .velar .voicelessAsp)
def lastIt : Ending → Phone
  | .khash => .c .sh | .khac => .c (.stop .palatal .voiceless)

def citation (a : Ending) := [kh,oral .a,lastIt a]
def logOf (a : Ending) := Markers.parse (.affix false false) (citation a)
def lost (a : Ending) := (Markers.deleted (logOf a)).map fun p => Markers.spell [p]
def vowel (a : Ending) := Markers.spell (Markers.audible (logOf a))

def Parsed (a : Ending) :=
  Markers.spell (citation a) = a.key ∧
  ItMarkers.startSpec ItMarkers.lashakuSpec
    {domain := .affix false false,text := citation a,pos := 0,span := [kh]} ∧
  ItMarkers.finalSpec
    {domain := .affix false false,text := citation a,pos := 2,span := [lastIt a]} ∧
  ItMarkers.deletionSpec
    ⟨[.it kh [],.sound (oral .a),.it (lastIt a) []],Markers.audible (logOf a)⟩ ∧
  lost a = ["kh",if a = .khash then "ś" else "c"] ∧ vowel a = "a"

theorem parsed (a : Ending) : Parsed a := by
  refine ⟨?_,(ItMarkers.exactLashaku.iff_spec _).mp ?_,(ItMarkers.exactFinal.iff_spec _).mp ?_,
    (ItMarkers.exactDeletion.iff_spec _).mp ?_,?_,?_⟩
  all_goals cases a <;> rfl

def designation (a : Ending) (c : B063.Class) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,out := [c],
   markers := (lost a).map fun m => if m = "kh" then 'K' else m.toList.headD ' '}

def slot (s : Seed) : PastStems.Input :=
  {root := .lex s.verb.key,next := .other s.ending.key,current := none,
   sarva := Absolutives.assigns (designation s.ending .sarvadhatuka) .sarvadhatuka}

def sign (s : Seed) := PastStems.trial (slot s) .sap
def hasSign (s : Seed) := PastStems.run PastStems.sap (sign s)

-- connects: Panini.Certified.Absolutives | Panini.Certified.PastStems | sign_iff | Only the actual śit classification of the nonpersonal suffix opens the agent śap slot.
theorem sign_iff (s : Seed) : hasSign s = true ↔ s.ending = .khash := by
  have g : PastStems.Gives (sign s) .sap := (PastStems.shape_iff _ _ _ _ _).mp rfl
  rw [hasSign,PastStems.exactSap.iff_spec,PastStems.Sap,and_iff_left g]
  simp only [PastStems.Stem,PastStems.Vacant,PastStems.Agent,sign,PastStems.trial,slot,
    Absolutives.exactSarva.iff_spec,Absolutives.SarvaSpec,designation,
    (parsed s.ending).2.2.2.2.1]
  cases s.ending <;> simp

def residual (a : Ending) :=
  Absolutives.assigns (designation a .ardhadhatuka) .ardhadhatuka

theorem residual_iff (a : Ending) : residual a = true ↔ a = .khac := by
  rw [residual,Absolutives.exactRemainder.iff_spec]
  cases a <;> simp [Absolutives.RemainderSpec,designation,(parsed _).2.2.2.2.1]

/-! Shortening acts on the vowel of the first member while it is still
final. The candidate for mum extends that very result. -/

def joint (s : Seed) (out : List Char) : WordJoins.Khit :=
  {init := s.noun.init.toList,last := s.noun.last,itLetters := lost s.ending,out}

def short (n : Noun) := n.init.toList ++ [B147.shortSound n.last]

def left (s : Seed) : Option String :=
  let base := short s.noun
  if WordJoins.shortened (joint s base) && WordJoins.mum (joint s (base ++ ['m']))
  then some (String.mk (base ++ ['m'])) else none

def Left (n : Noun) (w : String) :=
  ∃ c, WordJoins.Short n.last c ∧ w = String.mk (n.init.toList ++ [c,'m'])

theorem short_iff (n : Noun) (c : Char) :
    WordJoins.Short n.last c ↔ c = B147.shortSound n.last := by
  cases n <;> simp [WordJoins.Short,Noun.last,B147.shortSound]

-- connects: Panini.Certified.ItMarkers | Panini.Certified.WordJoins | left_iff | Recover the kh marker even after its deletion and shorten the actual left edge before inserting mum.
theorem left_iff (s : Seed) (w : String) : left s = some w ↔ Left s.noun w := by
  have env (out) : WordJoins.Environment (joint s out) :=
    ⟨⟨.tatpurusa,rfl⟩,by simp [joint,(parsed s.ending).2.2.2.2.1],rfl⟩
  have h := (short_iff s.noun _).mpr rfl
  have v : WordJoins.Shortened (joint s (short s.noun)) := ⟨env _,_,h,rfl⟩
  have m : WordJoins.Mum (joint s (short s.noun ++ ['m'])) :=
    ⟨env _,.inl ⟨_,h,by simp [joint,short]⟩⟩
  simp only [left,Bool.and_eq_true,WordJoins.exactKhit.iff_spec,WordJoins.exactMum.iff_spec,
    v,m,and_self,if_true]
  simp [Left,short_iff,short,eq_comm (a := w)]

/-! Work on the right member. The initial ś of the new śap, rather
than the final ś of the original khaś, is the trigger for dhama. -/

def signLog (s : Seed) := PresentGrade.parseSign (sign s).out.slot

def thematic (s : Seed) : RootGrades.Theme :=
  ⟨if s.verb = .blow then .dhma else .other,PresentGrade.initial (signLog s),
    false,"dhama"⟩

def eContact : Sandhi.Window :=
  ⟨Sandhi.basic .e,Sandhi.basic .a,true,[Sandhi.basic .a,Sandhi.basic .y,Sandhi.basic .a]⟩

def front (s : Seed) : Option String :=
  if RootGrades.themeRun (thematic s) then
    -- dhama + a, under 6.1.97. D spells the single dh phone in SLP1.
    PresentGrade.contact "Dam" .a
  else if s.verb = .suck && Sandhi.beforeVowel Sandhi.ec eContact then some ("D" ++ "ay")
  else none

def Front (v : Verb) (p : String) :=
  (v = .blow ∧ p = "Dam") ∨ (v = .suck ∧ p = "Day")

-- connects: Panini.Certified.PastStems | Panini.Certified.RootGrades | theme_iff | Read the initial marker of the new śap from the granted slot when testing dhmā.
theorem theme_iff (s : Seed) :
    RootGrades.themeRun (thematic s) = true ↔ s.verb = .blow := by
  have sh : RootGrades.ShMarked (PresentGrade.initial (signLog s)) :=
    PresentGrade.retained.2.2.1
  rw [RootGrades.exactThemes.iff_spec]
  by_cases e : s.verb = .blow <;> simp [RootGrades.ThemeChange,thematic,e,sh]

-- connects: Panini.Certified.RootGrades | Panini.Certified.Sandhi | front_iff | Resolve the dhama substitution before the ordinary e expansion of the remaining dhe entry.
theorem front_iff (s : Seed) (p : String) : front s = some p ↔ Front s.verb p := by
  have ec : Sandhi.BeforeVowel Sandhi.ecRows eContact :=
    (Sandhi.exactExpansion.iff_spec _).mp rfl
  simp only [front,theme_iff,Bool.and_eq_true,Sandhi.exactExpansion.iff_spec,ec,and_true,
    beq_iff_eq]
  cases s.verb <;> simp [PresentGrade.contact_iff,PresentGrade.Contact,Front,eq_comm (a := p)]

/-- The retained vowel at the last internal a + a is that of khaś.
A false sign test alone does not authorize direct attachment. -/
def right (s : Seed) : Option (Bool × String) :=
  if hasSign s then
    if PresentGrade.body (signLog s) == "a" && vowel s.ending == "a" &&
        PresentGrade.coalesces .a then
      (front s).map fun p => (true,p ++ vowel s.ending)
    else none
  else if residual s.ending && s.verb == .say then some (false,"vad" ++ vowel s.ending)
  else none

def Right (s : Seed) (inserted : Bool) (w : String) :=
  (s.ending = .khash ∧ inserted = true ∧ ∃ p, Front s.verb p ∧ w = p ++ "a") ∨
  (s.ending = .khac ∧ inserted = false ∧ s.verb = .say ∧ w = "vada")

theorem right_iff (s : Seed) (b : Bool) (w : String) :
    right s = some (b,w) ↔ Right s b w := by
  have heard : PresentGrade.body (signLog s) = "a" := PresentGrade.retained.2.1
  simp only [right,sign_iff,heard,(parsed s.ending).2.2.2.2.2,Bool.and_eq_true,
    beq_iff_eq,PresentGrade.coalesces_iff,residual_iff,Option.map_eq_some',
    front_iff,Prod.mk.injEq,Right]
  cases s.ending <;> cases b <;>
    simp [front_iff,eq_comm (a := w),show "vad" ++ "a" = "vada" from rfl]
  all_goals by_cases e : s.verb = .say <;> simp [e,eq_comm (a := w)]

/-! Build the two members independently from the same authorized seed.
Record the member boundary and whether a śap was inserted. -/

def Compatible (s : Seed) :=
  (s.ending = .khash ∧ (s.verb = .blow ∨ s.verb = .suck)) ∨
  (s.ending = .khac ∧ s.verb = .say)

abbrev Trace := String × Bool × String

def Allows (s : Seed) (t : Trace) (w : String) :=
  Left s.noun t.1 ∧ Right s t.2.1 t.2.2 ∧ w = t.1 ++ t.2.2

def combine (s : Seed) : Option (Trace × String) :=
  (left s).bind fun l => (right s).bind fun z => some ((l,z.1,z.2),l ++ z.2)

theorem combine_iff (s : Seed) (t : Trace) (w : String) :
    combine s = some (t,w) ↔ Allows s t w := by
  obtain ⟨l,b,r⟩ := t
  simp only [combine,Option.bind_eq_some,Prod.exists,Option.some.injEq,Prod.mk.injEq,
    left_iff,right_iff,Allows]
  constructor
  · rintro ⟨_,h,_,_,g,⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨h,g,rfl⟩
  · exact fun ⟨h,g,e⟩ => ⟨l,h,b,r,g,⟨rfl,rfl,rfl⟩,e.symm⟩

theorem right_progress (s : Seed) : Compatible s ↔ ∃ b w, Right s b w := by
  constructor
  · rintro (⟨a,(v|v)⟩|⟨a,v⟩)
    · exact ⟨true,"Dama",.inl ⟨a,rfl,"Dam",.inl ⟨v,rfl⟩,rfl⟩⟩
    · exact ⟨true,"Daya",.inl ⟨a,rfl,"Day",.inr ⟨v,rfl⟩,rfl⟩⟩
    · exact ⟨false,"vada",.inr ⟨a,rfl,v,rfl⟩⟩
  · rintro ⟨_,_,(⟨a,_,_,(⟨v,_⟩|⟨v,_⟩),_⟩|⟨a,_,v,_⟩)⟩
    · exact .inl ⟨a,.inl v⟩
    · exact .inl ⟨a,.inr v⟩
    · exact .inr ⟨a,v⟩

def realize : Pass Seed Trace String where
  accepts := Compatible
  allows := Allows
  run s := (combine s).toList
  checked := by simp [combine_iff]
  progress := by
    intro s
    rw [right_progress]
    constructor
    · rintro ⟨b,r,h⟩
      let c := B147.shortSound s.noun.last
      let l := String.mk (s.noun.init.toList ++ [c,'m'])
      exact ⟨(l,b,r),l ++ r,⟨c,(short_iff ..).mpr rfl,rfl⟩,h,rfl⟩
    · rintro ⟨⟨_,b,r⟩,_,_,h,_⟩
      exact ⟨b,r,h⟩

theorem feeds : grant.Feeds realize := by
  rintro x a s ⟨⟨_,e⟩,rfl⟩
  rcases e with ⟨(⟨v,_⟩|⟨v,_⟩),e⟩|⟨⟨v,_⟩,e⟩
  · exact Or.inl ⟨e,.inl v⟩
  · exact Or.inl ⟨e,.inr v⟩
  · exact Or.inr ⟨e,v⟩

def grammar := grant.chain realize feeds

def Derives (x : Input) (a : Ending) (s : Seed) (t : Trace) (w : String) :=
  Eligible x a ∧ s = seed x a ∧ Left x.noun t.1 ∧
  Right (seed x a) t.2.1 t.2.2 ∧ w = t.1 ++ t.2.2

-- connects: Panini.Certified.AgentNouns | Panini.Certified.WordJoins | sound_complete | An object grant drives both first-member mum and the independently audible right member.
theorem sound_complete (x : Input) (a : Ending) (s : Seed) (t : Trace) (w : String) :
    ((a,s,t),w) ∈ grammar.run x ↔ Derives x a s t w := by
  rw [grammar.checked]
  change (Eligible x a ∧ s = seed x a) ∧ Allows s t w ↔ _
  constructor
  · rintro ⟨⟨e,rfl⟩,h,g,p⟩
    exact ⟨e,rfl,h,g,p⟩
  · rintro ⟨e,rfl,h,g,p⟩
    exact ⟨⟨e,rfl⟩,h,g,p⟩

theorem words (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ a s t, Derives x a s t w := by
  simp only [Pass.outputs,List.mem_map,Prod.exists,sound_complete]
  constructor
  · rintro ⟨a,n,v,z,y,_,h,rfl⟩
    exact ⟨a,n,v,z,y,h⟩
  · rintro ⟨a,n,v,z,y,h⟩
    exact ⟨a,n,v,z,y,w,h,rfl⟩

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] :=
  grammar.productive x

theorem continues {x : Input} {a : Ending} {s : Seed} (h : (a,s) ∈ grant.run x) :
    ∃ t w, ((a,s,t),w) ∈ grammar.run x := grant.continues realize feeds h

/-- The fixed chain examines three special grants and makes a single
sign decision. Its only iteration is over finite lists and strings. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 1 := by
  cases e : choose x with
  | none => simp [grammar,Pass.chain,grant,e]
  | some a =>
    cases h : combine (seed x a) <;> simp [grammar,Pass.chain,grant,realize,e,h]

def request (n : Noun) (v : Verb) : Input :=
  {noun := n,verb := v,predicate := 7,governor := 7}

theorem examples :
    grammar.outputs (request .nose .blow) = ["nAsikamDama"] ∧
    grammar.outputs (request .nose .suck) = ["nAsikamDaya"] ∧
    grammar.outputs (request .breast .suck) = ["stanamDaya"] ∧
    grammar.outputs (request .tube .suck) = ["nAqimDaya"] ∧
    grammar.outputs (request .fist .blow) = ["muzwimDama"] ∧
    grammar.outputs (request .pot .suck) = ["GawimDaya"] ∧
    grammar.outputs (request .dear .say) = ["priyamvada"] ∧
    grammar.outputs (request .power .say) = ["vaSamvada"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs (request .breast .blow) = [] ∧
    grammar.outputs (request .dear .suck) = [] ∧
    grammar.outputs {request .nose .blow with governor := 8} = [] ∧
    grammar.outputs {request .nose .blow with role := .means} = [] ∧
    grammar.outputs {request .tube .suck with prep := ["ā"]} = [] ∧
    grammar.outputs {request .dear .say with meaning := .action} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Interchanging the suffixes preserves both the audible a and mum.
It changes the sign decision, hence neither swapped derivation survives. -/
theorem contrast :
    vowel .khash = vowel .khac ∧
    left ⟨.nose,.blow,.khash⟩ = left ⟨.nose,.blow,.khac⟩ ∧
    right ⟨.nose,.blow,.khash⟩ = some (true,"Dama") ∧
    right ⟨.nose,.blow,.khac⟩ = none ∧
    right ⟨.power,.say,.khac⟩ = some (false,"vada") ∧
    right ⟨.power,.say,.khash⟩ = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.BodyKrt
