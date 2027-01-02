import Panini.Certified.SibilantLimits
import Panini.Certified.Consonants
import Panini.Whole.RuRoute

/-!
# Which side of the word boundary changes in 8.3?

Use the Kāśikā readings and numbering of Certified.SibilantLimits,
especially the tagged ru analysis of 5, 6 and 12, and its distinction
between the choice of ru and the treatment of a preceding vowel.
See [8.3](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/)
and the [alternatives at nṝn](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.10.htm).
The input is analysed. Lexical keys, copy links, feet, affix history
and vocative analysis are supplied. Earlier changes have already
exposed the indicated edge. A surviving n in the domain of 1 is
replaced within the word before testing the inter-word rules. Only
ru supplied by 5–12 participates in 2–4. The preceding segment is
initially oral. We stop before ru is realized and report no result
outside the selected rules. In particular this is not a general
fallback rule retaining every unsupported final nasal.
-/

namespace Panini.Whole.SibilantDomain
open Certified SibilantLimits
section NasalEdge
open Sibilants (Letter lit)

structure Junction where
  key : String
  previous : Letter
  last : Sound := .n
  rightKey : String := ""
  onset : Letter
  rest : List Letter := []
  register : Register := .ordinary
  ending : Terminal := .other
  vocSingular : Bool := false
  pada : Bool := true
  joined : Bool := true
  leftFoot : Nat := 0
  rightFoot : Nat := 0
  token : Nat := 0
  copyOf : Option Nat := none

def address (i : Junction) : Vocative :=
  ⟨i.ending,i.register,i.vocSingular,i.pada,i.last,.ru⟩

def edge (i : Junction) (out : Substitution) : Border :=
  { key := i.key, previous := i.previous, last := i.last, next := i.onset,
    nextKey := i.rightKey, following := i.rest.head?, register := i.register,
    connected := i.joined, pada := i.pada, leftFoot := i.leftFoot,
    rightFoot := i.rightFoot, self := i.token, copyOf := i.copyOf, out }

/-- One segment with a nasality feature, an optional independent sign,
then the tagged edge. No sign or feature belongs to a retained n. -/
structure Span where
  carrier : Letter
  nasal : Bool
  intervening : List Letter
  terminal : Substitution
  deriving DecidableEq

def bare (i : Junction) : Span := ⟨i.previous,false,[],.ru⟩
def marked (i : Junction) : Span := ⟨i.previous,true,[],.ru⟩
def signed (i : Junction) : Span := ⟨i.previous,false,[.anusvara],.ru⟩
def unchanged (i : Junction) : Span := ⟨i.previous,false,[],.keep .n⟩

def Direct (i : Junction) :=
  Vedic i.register ∧ i.vocSingular = true ∧ i.pada = true ∧ i.last = .n ∧
  (i.ending = .matup ∨ i.ending = .vasu)

def Final (i : Junction) (z : Sound) :=
  i.joined = true ∧ i.pada = true ∧ i.last = z

def Follows (i : Junction) := ∃ x xs, i.rest = x :: xs ∧ Am x

def Stop (i : Junction) :=
  i.key ≠ "praśān" ∧ Chav i.onset ∧ Follows i

def Verse (i : Junction) :=
  i.register = .rc ∧ LongVowel i.previous ∧ AtClass i.onset ∧ i.leftFoot = i.rightFoot

def Men (i : Junction) := i.key = "nṝn" ∧ i.onset = lit .p

/-- The ṛc case at chav adds a retention right, not a new
environment in which ru itself can be introduced. -/
def Introduces (i : Junction) :=
  (Final i .m ∧ ((i.key = "sam" ∧ i.rightKey = "suṭ" ∧ i.onset = lit .s) ∨
    (i.key = "pum" ∧ Khay i.onset ∧ Follows i))) ∨
  (Final i .n ∧ (Stop i ∨ Verse i ∨ Men i ∨
    (i.key = "svatavān" ∧ i.rightKey = "pāyu" ∧ i.onset = lit .p) ∨
    (i.key = "kān" ∧ i.rightKey = "kān" ∧ i.onset = lit .k ∧ i.copyOf = some i.token)))

def Retains (i : Junction) :=
  Final i .n ∧ ((i.register = .rc ∧ Stop i) ∨ Verse i ∨ Men i)

def Compulsory (i : Junction) := i.previous = .plain .aa ∧ AtClass i.onset

def Reading (i : Junction) (o : Span) :=
  (Direct i ∧ o = bare i) ∨
  (¬Direct i ∧ ((Introduces i ∧ (o = marked i ∨ (¬Compulsory i ∧ o = signed i))) ∨
    (Retains i ∧ o = unchanged i)))

private theorem follows (i : Junction) (z : Substitution) :
    AfterAm (edge i z) ↔ Follows i := by
  cases h : i.rest <;> simp [AfterAm,Follows,edge,h]

private theorem chav (i : Junction) (z : Substitution) :
    BeforeChav (edge i z) ↔ Stop i := by
  rw [BeforeChav,follows]
  rfl

private theorem source_domain (i : Junction) :
    SourceSpec (edge i .ru) ↔ Introduces i := by
  simp only [SourceSpec,SamSpec,PumSpec,DentalSpec,RcChavSpec,InFootSpec,MenSpec,
    SvatavanSpec,RepeatedSpec,EitherN,chav,follows]
  simp only [edge,AtEdge,Introduces,Final,Verse,Men,true_or,true_and,and_true,
    or_true,and_assoc]
  have drop (P Q R : Prop) : (P ∨ Q ∧ P ∨ R) ↔ P ∨ R :=
    ⟨fun h => h.elim Or.inl (fun k => k.imp_left And.right),fun h => h.imp_right Or.inr⟩
  simp only [← and_or_left,drop,or_assoc]
  simp only [and_or_left,or_assoc]

/-- Select the changed edge once. On this arm the general chav
test already includes ṛc. The register matters on the other arm. -/
def replace (i : Junction) :=
  let q := edge i .ru
  sam q || pum q || dental q || inFoot q || men q || svatavan q || repeated q

theorem replace_iff (i : Junction) : replace i = true ↔ Introduces i := by
  simp only [replace,Bool.or_eq_true,exactSam.iff_spec,exactPum.iff_spec,
    exactDental.iff_spec,exactFoot.iff_spec,exactMen.iff_spec,
    exactSvatavan.iff_spec,exactRepeated.iff_spec,SamSpec,PumSpec,DentalSpec,
    InFootSpec,MenSpec,SvatavanSpec,RepeatedSpec,EitherN,chav,follows]
  simp [edge,AtEdge,Introduces,Final,Verse,Men,and_assoc,and_or_left,or_assoc]

def keep (i : Junction) :=
  let q := edge i (.keep .n)
  rcChav q || inFoot q || men q

theorem keep_iff (i : Junction) : keep i = true ↔ Retains i := by
  simp only [keep,Bool.or_eq_true,exactRcChav.iff_spec,exactFoot.iff_spec,exactMen.iff_spec,
    RcChavSpec,InFootSpec,MenSpec,EitherN,chav]
  simp [edge,AtEdge,Retains,Final,Verse,Men,and_assoc,or_assoc,and_or_left]

def nasalOut (i : Junction) (b : Bool) : Nasal :=
  {border := edge i .ru,out := (i.previous,b)}

def treatments (i : Junction) : List Span :=
  if force (edge i .ru) then
    if fixedNasal (nasalOut i true) then [marked i] else []
  else
    (if nasalChoice (nasalOut i true) then [marked i] else []) ++
    (if insertSign ⟨nasalOut i false,[i.previous,.anusvara]⟩ then [signed i] else [])

private theorem mem_if {α : Type} (x y : α) (b : Bool) :
    x ∈ (if b then [y] else []) ↔ b = true ∧ x = y := by
  cases b <;> simp

theorem treatments_iff (i : Junction) (o : Span) :
    o ∈ treatments i ↔ Introduces i ∧ (o = marked i ∨ (¬Compulsory i ∧ o = signed i)) := by
  have f : ForceSpec (edge i .ru) ↔ Compulsory i := Iff.rfl
  unfold treatments
  split <;> rename_i h <;>
    simp only [force_iff,f] at h <;>
    simp [List.mem_append,mem_if,exactFixedNasal.iff_spec,exactNasalChoice.iff_spec,
      exactSign.iff_spec,FixedNasalSpec,InsertSignSpec,NasalChoiceSpec,nasalOut,
      f,h,source_domain,show (edge i .ru).previous = i.previous from rfl,and_or_left]

def replacements (i : Junction) : List Substitution :=
  (if replace i then [.ru] else []) ++ (if keep i then [.keep .n] else [])

def realize (i : Junction) : Substitution → List Span
  | .ru => treatments i
  | .keep .n => [unchanged i]
  | .keep _ => []

def run (i : Junction) : List Span :=
  if call (address i) then [bare i]
  else (replacements i).flatMap (realize i)

theorem replacements_iff (i : Junction) (z : Substitution) :
    z ∈ replacements i ↔
      (Introduces i ∧ z = .ru) ∨ (Retains i ∧ z = .keep .n) := by
  simp [replacements,mem_if,replace_iff,keep_iff]

/-- Every selected contact replacement survives, including an unchanged
n alongside the mandatory nasalization of ā on the ru arm. -/
theorem survives (i : Junction) (z : Substitution) :
    z ∈ replacements i ↔ ∃ o ∈ (replacements i).flatMap (realize i), o.terminal = z := by
  simp only [List.mem_flatMap,replacements_iff]
  constructor
  · rintro (⟨h,rfl⟩|⟨h,rfl⟩)
    · exact ⟨marked i,⟨.ru,.inl ⟨h,rfl⟩,(treatments_iff i _).mpr ⟨h,.inl rfl⟩⟩,rfl⟩
    · exact ⟨unchanged i,⟨.keep .n,.inr ⟨h,rfl⟩,List.mem_singleton_self _⟩,rfl⟩
  · rintro ⟨o,⟨_,h,hout⟩,rfl⟩
    rcases h with ⟨hi,rfl⟩|⟨hi,rfl⟩
    · obtain ⟨_,rfl|⟨_,rfl⟩⟩ := (treatments_iff i o).mp hout <;> exact .inl ⟨hi,rfl⟩
    · have : o = unchanged i := List.mem_singleton.mp hout
      exact .inr ⟨hi,this ▸ rfl⟩

private theorem direct_iff (i : Junction) : call (address i) = true ↔ Direct i := by
  simp [exactCall.iff_spec,CallSpec,address,Direct]

theorem sound_complete (i : Junction) (o : Span) : o ∈ run i ↔ Reading i o := by
  unfold run
  split <;> rename_i h <;> simp only [direct_iff] at h
  · simp [Reading,h]
  simp only [List.mem_flatMap,replacements_iff,Reading,h,false_and,false_or,not_false_eq_true,true_and]
  constructor
  · rintro ⟨_,⟨a,rfl⟩|⟨a,rfl⟩,k⟩
    · exact .inl ((treatments_iff i o).mp k)
    · exact .inr ⟨a,List.mem_singleton.mp k⟩
  · rintro (a|⟨a,rfl⟩)
    · exact ⟨.ru,.inl ⟨a.1,rfl⟩,(treatments_iff i _).mpr a⟩
    · exact ⟨.keep .n,.inr ⟨a,rfl⟩,List.mem_singleton_self _⟩

private theorem disjoint (x : Letter) (h : AtClass x) :
    ¬ Khay x ∧ ¬ Chav x ∧ x ≠ lit .s ∧ x ≠ lit .p ∧ x ≠ lit .k := by
  have hk : ¬ Khay x := by
    obtain ⟨sym,ha,ma⟩ := h
    rintro ⟨other,hb,mb⟩
    have e := Option.some.inj (ha.symm.trans hb)
    subst other
    revert ma mb
    cases sym <;> decide
  refine ⟨hk,?_,?_,?_,?_⟩
  · rintro ⟨sym,ha,ma⟩
    refine hk ⟨sym,ha,?_⟩
    revert ma
    cases sym <;> decide
  all_goals rintro rfl; exact absurd h (by simp [AtClass,Sibilants.Among,Sibilants.base,
    Sibilants.vowels,lit,Batch.B126.Phone.radical])

/-- An obligatory feature is not an obligatory replacement. The only
contact at which 3 can take effect is the optional verse-foot route. -/
theorem forced_domain (i : Junction) (f : Compulsory i) :
    Introduces i ↔ Final i .n ∧ Verse i := by
  obtain ⟨k,c,s,p,g⟩ := disjoint i.onset f.2
  simp [Introduces,Stop,Men,k,c,s,p,g]

theorem forced_outputs (i : Junction) (h : marked i ∈ run i) (f : Compulsory i) :
    ∀ o, o ∈ run i ↔ o = marked i ∨ o = unchanged i := by
  have a : ¬Direct i ∧ Introduces i := by
    simpa [Reading,marked,bare,unchanged] using (sound_complete i _).mp h
  obtain ⟨e,v⟩ := (forced_domain i f).mp a.2
  have r : Retains i := ⟨e,.inr (.inl v)⟩
  intro o
  simp [sound_complete,Reading,a.1,a.2,r,f]

private def devan : Junction :=
  {key := "devān",previous := .plain .aa,onset := lit .a,register := .rc}
private def nrn : Junction :=
  {key := "nṝn",previous := .plain .rr,onset := lit .p}

theorem nasal_examples :
    run devan = [marked devan,unchanged devan] ∧
    run {devan with rightFoot := 1} = [] ∧
    run nrn = [marked nrn,signed nrn,unchanged nrn] ∧
    run {nrn with onset := lit .bh} = [] := by decide

theorem sources :
    let samSu : Junction :=
      {key := "sam",last := .m,previous := lit .a,
       onset := lit .s,rightKey := "suṭ"}
    let pumKa : Junction :=
      {key := "pum",last := .m,previous := lit .u,
       onset := lit .k,rest := [.plain .aa]}
    let payu : Junction := {devan with key := "svatavān",rightKey := "pāyu",onset := lit .p}
    let marutvan : Junction :=
      {devan with
       key := "marutvan",previous := lit .a,
       ending := .matup,vocSingular := true,onset := lit .t,rest := [lit .a]}
    run samSu = [marked samSu,signed samSu] ∧ run {samSu with rightKey := "sup"} = [] ∧
    run pumKa = [marked pumKa,signed pumKa] ∧ run {pumKa with rest := []} = [] ∧
    run payu = [marked payu,signed payu] ∧ run {payu with rightKey := "pāhi"} = [] ∧
    run marutvan = [bare marutvan] ∧
    run {marutvan with joined := false} = [bare marutvan] := by decide

end NasalEdge

/-!
## The two directions of an s contact

Now take a visible s (including a restored one) either immediately
before a cut or at the beginning of the unit after it. In the latter
case it is nonfinal. The rest of each window survives. Compare
[the sthala contact](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.96.htm)
and [the Nyāsa on pada-final s](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.105.htm).
We take the union of the specific grants in 96–97 and 99–105,
including alternatives across teachers. This is before considering
the more general preceding-pada rule of 106 or further restrictions.
For the named sth- and st- items we require the visible following th
or t as well as the lexical key. A missing foot does not count as
a shared foot. We then realize the immediate following stop under
[8.4.41](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.41.htm).
-/
section SContact
open Retroflexion (Letter lit Site Pair Governs)

structure Cut where
  before : List Letter
  focus : Letter := lit .s
  next : Letter
  rest : List Letter := []
  connected : Bool := true
  finalS : Bool := false
  first : String := ""
  second : String := ""
  compound : Bool := false
  naming : Bool := false
  star : Bool := false
  register : Register := .ordinary
  foot : Option (Nat × Nat) := none
  right : NextT := .other
  finite : Bool := false
  iterated : Bool := false

def site (i : Cut) (z : Sound) : Site :=
  {before := i.before,focus := i.focus,after := i.next :: i.rest,
   inSamhita := i.connected,padaFinal := i.finalS,out := i.before ++ lit z :: i.next :: i.rest}

def tEdge (i : Cut) (z : Sound) : Edge :=
  ⟨site i z,i.right,i.finite,i.first,i.iterated,i.register,i.foot⟩

def members (i : Cut) (z : Sound) : Pair :=
  {site := site i z,first := i.first,second := i.second,compound := i.compound,
   lastOfFirst := i.before.getLast?.getD .other}

def hymnUnit (key : String) : UnitKind :=
  if key == "stuta" then .stuta else if key == "stoma" then .stoma else .other

def initial (i : Cut) (z : Sound) :=
  let pair := members i z
  let name : Proper := ⟨site i z,i.naming,i.star⟩
  let song : Sequence := ⟨site i z,hymnUnit i.second,0,i.register⟩
  (i.next == lit .th && (place pair || stand pair)) ||
    (if i.star then starS name else nameS name) || (i.next == lit .t && hymnForms song)

def terminal (i : Cut) (z : Sound) :=
  let e := tEdge i z
  secondaryT e || heat e || metrical e || yajusT e

def qualifying (i : Cut) (z : Sound) := initial i z || terminal i z

def Sth (i : Cut) :=
  i.next = lit .th ∧ i.compound = true ∧
    ((i.second = "sthala" ∧
      (i.first = "vi" ∨ i.first = "ku" ∨ i.first = "śami" ∨ i.first = "pari")) ∨
     (i.second = "stha" ∧ i.first ∈ stances))

def InName (i : Cut) :=
  i.naming = true ∧ i.next = lit .e ∧ i.before.getLast? ≠ some (lit .g) ∧
  Governs i.before.reverse

def InHymn (i : Cut) :=
  i.next = lit .t ∧ Vedic i.register ∧ Governs i.before.reverse ∧
  (i.second = "stuta" ∨ i.second = "stoma")

def Text (i : Cut) :=
  Governs i.before.reverse ∧
  (i.right = .yusmad ∨ i.right = .tatParticle ∨ i.right = .tatPronoun ∨ i.right = .tataksus)

def LeftS (i : Cut) :=
  i.finalS = true ∧ i.next = lit .t ∧
    ((i.right = .taddhita ∧ i.finite = false ∧ ShortIn i.before.reverse) ∨
     (i.first = "nis" ∧ i.right = .tap ∧ i.iterated = false) ∨
     (Text i ∧ ((∃ n, i.foot = some (n,n)) ∨ i.register = .yajus)))

def Sharp (i : Cut) :=
  i.connected = true ∧ i.focus = lit .s ∧
  ((i.finalS = false ∧ (Sth i ∨ InName i ∨ InHymn i)) ∨ LeftS i)

def Dental (i : Cut) :=
  i.connected = true ∧ i.focus = lit .s ∧
  ((i.finalS = false ∧ ((InName i ∧ i.star = true) ∨ InHymn i)) ∨
   (i.finalS = true ∧ i.next = lit .t ∧ Text i ∧ i.register = .yajus))

private theorem unit_iff (key : String) :
    hymnUnit key = .stuta ∨ hymnUnit key = .stoma ↔ key = "stuta" ∨ key = "stoma" := by
  by_cases h : key = "stuta" <;> by_cases k : key = "stoma" <;> simp [hymnUnit,h,k]

private theorem zero_iff (xs : List Letter) : Prior xs 0 ↔ Governs xs := by
  simp [Prior,Governs]

private theorem written (i : Cut) (z x : Sound) :
    Retroflexion.Result (site i z) x ↔ z = x := by
  simp [Retroflexion.Result,site,lit,eq_comm]

private theorem initial_iff (i : Cut) (z : Sound) :
    initial i z = true ↔ (i.connected = true ∧ i.focus = lit .s ∧ i.finalS = false) ∧
      (((Sth i ∨ InName i ∨ InHymn i) ∧ z = .«ṣ») ∨
       (((InName i ∧ i.star = true) ∨ InHymn i) ∧ z = .s)) := by
  have granted : Retroflexion.Input (site i z) .s ↔
      i.connected = true ∧ i.focus = lit .s ∧ i.finalS = false := by
    simp [site,Retroflexion.Input,and_left_comm,and_assoc,and_comm]
  cases hs : i.star <;>
    simp only [initial,hs,Bool.false_eq_true,if_false,if_true] <;>
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,exactPlace.iff_spec,
    exactStand.iff_spec,exactNameS.iff_spec,exactStarS.iff_spec,exactHymnForms.iff_spec,
    PlaceSpec,StandSpec,NameSSpec,StarSSpec,HymnFormsSpec,EContactSpec,ConnectedVedic,
    Retroflexion.Both,written,granted,Retroflexion.Joined,
    Retroflexion.Adjacent,members,unit_iff,zero_iff] <;>
    by_cases v : i.connected = true ∧ i.focus = lit .s ∧ i.finalS = false <;>
    simp only [v,false_and,true_and,and_false,and_true,false_or,or_false] <;>
    by_cases j : z = .«ṣ» <;> by_cases k : z = .s <;>
    simp [hs,Sth,InName,InHymn,site,j,k,← and_or_left,or_assoc,zero_iff,and_assoc]

private theorem terminal_iff (i : Cut) (z : Sound) :
    terminal i z = true ↔ i.connected = true ∧ i.focus = lit .s ∧
      ((LeftS i ∧ z = .«ṣ») ∨
       (i.finalS = true ∧ i.next = lit .t ∧ Text i ∧ i.register = .yajus ∧ z = .s)) := by
  simp only [terminal,Bool.or_eq_true,exactSecondaryT.iff_spec,exactHeat.iff_spec,
    exactMetrical.iff_spec,exactYajusT.iff_spec,SecondaryTSpec,HeatSpec,MetricalSpec,
    YajusTSpec,FinalST,TWords,Retroflexion.Both,written,tEdge]
  by_cases j : z = .«ṣ» <;> by_cases k : z = .s <;>
    simp [LeftS,Text,site,j,k,or_assoc,and_assoc,← and_or_left] <;>
    exact fun _ => and_left_comm

theorem sharp_iff (i : Cut) : qualifying i .«ṣ» = true ↔ Sharp i := by
  simp [qualifying,initial_iff,terminal_iff,Sharp,and_or_left,and_assoc]

theorem dental_iff (i : Cut) : qualifying i .s = true ↔ Dental i := by
  simp [qualifying,initial_iff,terminal_iff,Dental,and_or_left,and_assoc]


/-- Only in the final-s analysis does the stop lie across a cut
from the newly selected sibilant. -/
def followsS (i : Cut) (z src dst : Sound) :=
  Consonants.runRetro ⟨src,z,true,if i.finalS then .pada .other else .internal,false,dst⟩

def followingStop (i : Cut) (z : Sound) :=
  if i.next == lit .t && followsS i z .t .«ṭ» then lit .«ṭ»
  else if i.next == lit .th && followsS i z .th .«ṭh» then lit .«ṭh»
  else i.next

def paired (x : Letter) :=
  if x = lit .t then lit .«ṭ» else if x = lit .th then lit .«ṭh» else x

theorem following_stop (i : Cut) :
    followingStop i .«ṣ» = paired i.next ∧ followingStop i .s = i.next := by
  cases h : i.finalS <;>
    simp [followingStop,followsS,paired,h,Consonants.exactRetroflex.iff_spec,
      Consonants.retroSpec,Consonants.veto42,Consonants.veto43,Consonants.matchesRow,List.zip]

def surface (i : Cut) (z : Sound) :=
  i.before ++ lit z :: followingStop i z :: i.rest

def windows (i : Cut) : List (List Letter) :=
  (if qualifying i .«ṣ» then [surface i .«ṣ»] else []) ++
  (if qualifying i .s then [surface i .s] else [])

def retroflexed (i : Cut) := i.before ++ lit .«ṣ» :: paired i.next :: i.rest
def retained (i : Cut) := i.before ++ lit .s :: i.next :: i.rest

def Window (i : Cut) (xs : List Letter) :=
  (Sharp i ∧ xs = retroflexed i) ∨ (Dental i ∧ xs = retained i)

-- connects: Panini.Certified.SibilantLimits | Panini.Certified.Consonants | windows_iff | A final or initial s may license a retroflex stop only through the selected sibilant.
theorem windows_iff (i : Cut) (xs : List Letter) : xs ∈ windows i ↔ Window i xs := by
  obtain ⟨sharp,dental⟩ := following_stop i
  simp [windows,mem_if,sharp_iff,dental_iff,Window,surface,sharp,dental,retroflexed,retained]

theorem also_sharp (i : Cut) : Dental i → Sharp i := by
  rintro ⟨conn,focus,domain⟩
  refine ⟨conn,focus,?_⟩
  rcases domain with ⟨side,⟨name,_⟩|song⟩ | ⟨side,onset,text,reg⟩
  · exact .inl ⟨side,.inr (.inl name)⟩
  · exact .inl ⟨side,.inr (.inr song)⟩
  · exact .inr ⟨side,onset,.inr (.inr ⟨text,.inr reg⟩)⟩

/-- Inversion at the full unchanged spelling. Even when the two
metrical rules overlap there is just one copy of each reading. -/
theorem alternatives (i : Cut) :
    retained i ∈ windows i ↔ windows i = [retroflexed i,retained i] := by
  constructor
  · intro h
    have d : Dental i := by
      simpa [Window,retained,retroflexed,lit] using (windows_iff i _).mp h
    obtain ⟨sharp,dental⟩ := following_stop i
    simp [windows,sharp_iff,dental_iff,d,also_sharp i d,surface,sharp,dental,retroflexed,retained]
  · intro h
    simp [h]

private def sarpis : Cut :=
  {before := [lit .i],next := lit .t,right := .taddhita,finalS := true}

private def agni : Cut :=
  {sarpis with right := .yusmad,foot := some (2,2),register := .rc,rest := [lit .v,lit .a,lit .m]}

theorem final_examples :
    windows sarpis = [[lit .i,lit .«ṣ»,lit .«ṭ»]] ∧
    windows {sarpis with finite := true} = [] ∧
    windows {sarpis with before := [.simple .ii]} = [] ∧
    windows agni = [[lit .i,lit .«ṣ»,lit .«ṭ»,lit .v,lit .a,lit .m]] ∧
    windows {agni with foot := some (2,3)} = [] ∧
    windows {agni with register := .yajus} = [retroflexed agni,retained agni] ∧
    windows {agni with foot := none,register := .yajus} = [retroflexed agni,retained agni] ∧
    windows {agni with finalS := false} = [] := by decide

private def field : Cut :=
  {before := [lit .i],next := lit .th,first := "śami",second := "sthala",compound := true}
private def rohini : Cut :=
  {before := [.simple .ii],next := lit .e,naming := true,star := true}
private def stoma : Cut :=
  {before := [lit .o],next := lit .t,rest := [lit .o,lit .m,lit .a],
   first := "go",second := "stoma",register := .yajus}

theorem initial_examples :
    windows field = [[lit .i,lit .«ṣ»,lit .«ṭh»]] ∧
    windows {field with first := "śamī",before := [.simple .ii]} = [] ∧
    windows {field with compound := false} = [] ∧
    windows {field with first := "divi",second := "stha"} = [retroflexed field] ∧
    windows rohini = [retroflexed rohini,retained rohini] ∧
    windows {rohini with star := false} = [retroflexed rohini] ∧
    windows {rohini with before := [lit .g]} = [] ∧
    windows stoma = [[lit .o,lit .«ṣ»,lit .«ṭ»,lit .o,lit .m,lit .a],
      [lit .o,lit .s,lit .t,lit .o,lit .m,lit .a]] ∧
    windows {stoma with register := .ordinary} = [] ∧
    windows {stoma with connected := false} = [] := by decide

end SContact

/-!
## When Vedic visarga loses its option

Begin at a visible final phone, allowing either ru or ordinary r.
The same actual onset must first give visarga under 15 and then
belong to ku or pu within khar. As in Certified.SibilantLimits and
[the Kāśikā on kṛ](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.50.htm),
50 and 51 require s where applicable. We resolve just their
competition with 49. Other special environments, including 52–54,
and the allophonic realization of a retained visarga are outside
this comparison. The output is the replacement at the cut.
-/
section VisargaEdge
open Batch
open Sibilants (Letter lit)

structure Utterance where
  first : String
  following : String
  onset : B126.Phone
  finalPhone : B191.Phone := .ru
  register : Register := .rc
  root : String := ""
  origin : CaseOf := .other
  above : Bool := false
  repeatedPart : Bool := false
  connected : Bool := true

def becomesH (i : Utterance) :=
  Pause.visargaRun ⟨[],i.finalPhone,Ru.atSite (some i.onset),['ḥ']⟩

def recital (i : Utterance) (x : Letter) : Recital :=
  {c := {Sibilants.propose .visarga (.plain i.onset) x with connected := i.connected},
   first := i.first,following := i.following,root := i.root,origin := i.origin,
   register := i.register,above := i.above,repeatedPart := i.repeatedPart}

def requireS (i : Utterance) :=
  beforeKr (recital i (lit .s)) || pariAbove (recital i (lit .s))

def recite (i : Utterance) : List Letter :=
  if becomesH i then
    if requireS i then [lit .s]
    else [lit .s,.visarga].filter fun x => hymn (recital i x)
  else []

def Mouth (i : Utterance) :=
  i.connected = true ∧ Sibilants.Stop (.plain i.onset) ∧ Vedic i.register

def Special (i : Utterance) :=
  (i.first ≠ "aditi" ∧ i.root = "kṛ" ∧
    i.following ∈ ["kaḥ","karat","karati","kṛdhi","kṛta"]) ∨
  (i.origin = .ablative ∧ i.following = "pari" ∧ i.above = true)

def Recited (i : Utterance) (x : Letter) :=
  (i.finalPhone = .r ∨ i.finalPhone = .ru) ∧ Mouth i ∧
  ((Special i ∧ x = lit .s) ∨
    (¬Special i ∧ i.following ≠ "pra" ∧ i.repeatedPart = false ∧
      (x = lit .s ∨ x = .visarga)))

private theorem must_iff (i : Utterance) : requireS i = true ↔ Mouth i ∧ Special i := by
  simp [requireS,exactBeforeKr.iff_spec,exactPariAbove.iff_spec,BeforeKrSpec,
    PariAboveSpec,VedicContact,recital,Sibilants.AfterH,Sibilants.FromH,
    Sibilants.propose,Sibilants.Output,Mouth,Special,and_assoc,and_or_left]

private theorem general_iff (i : Utterance) (x : Letter) :
    hymn (recital i x) = true ↔ Mouth i ∧ i.following ≠ "pra" ∧ i.repeatedPart = false ∧
      (x = lit .s ∨ x = .visarga) := by
  simp [exactHymn.iff_spec,HymnSpec,VedicContact,recital,Sibilants.AfterH,Sibilants.FromH,
    Sibilants.propose,EitherS,Sibilants.Output,Sibilants.Same,Mouth,and_assoc]

private theorem hard_onset (i : Utterance) (h : Mouth i) :
    Pause.Environment (Ru.atSite (some i.onset)) := by
  have s := h.2.1
  simp only [Sibilants.Stop,Sibilants.Back,Sibilants.Lip,lit,Letter.plain.injEq] at s
  rcases s with (u|u)|(u|u) <;> rw [u] <;>
    exact .inr (.inl ⟨_,rfl,.inl ⟨_,_,rfl⟩⟩)

-- connects: Panini.Certified.Pause | Panini.Certified.SibilantLimits | recite_iff | The same onset licenses the intervening visarga and selects the Vedic readings before kṛ or pari.
theorem recite_iff (i : Utterance) (x : Letter) : x ∈ recite i ↔ Recited i x := by
  by_cases m : Mouth i
  · by_cases s : Special i <;>
      simp [recite,Recited,must_iff,general_iff,becomesH,Pause.exactVisarga.iff_spec,
        Pause.Visarga,hard_onset i m,m,s,List.mem_filter]
  · simp [recite,Recited,must_iff,general_iff,m]

private def karat : Utterance :=
  {first := "viśvatas",following := "karat",onset := .p .k,root := "kṛ"}
private def pari : Utterance :=
  {first := "div",following := "pari",onset := .p .p,origin := .ablative,above := true}

theorem visarga_examples :
    recite karat = [lit .s] ∧ recite {karat with first := "aditi"} = [lit .s,.visarga] ∧
    recite {karat with root := ""} = [lit .s,.visarga] ∧
    recite pari = [lit .s] ∧ recite {pari with above := false} = [lit .s,.visarga] ∧
    recite {pari with origin := .other} = [lit .s,.visarga] ∧
    recite {pari with finalPhone := .s} = [] ∧ recite {pari with onset := .p .b} = [] ∧
    recite {pari with register := .ordinary} = [] ∧ recite {pari with following := "pra"} = [] := by
  decide

end VisargaEdge
end Panini.Whole.SibilantDomain
