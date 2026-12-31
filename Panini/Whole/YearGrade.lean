import Panini.Whole.DefaultAn
import Panini.Whole.TimeUnit
import Panini.Whole.Shares
import Panini.Whole.DutyName
import Panini.Whole.FieldUse
import Panini.Whole.VrddhiStem
import Panini.Certified.ClusterChanges
import Panini.Certified.Bases

/-!
# Which year does the numeral describe, and where is its vṛddhi?

TimeUnit stops with unspelled year plans and assumes the dvigu. Here
the cardinal must match the duration and the ordered words must form
one co-predication in the taddhita sense. We follow all the plans,
including *both* lost histories. A projected job can be in the future
without futurity being the meaning conveyed by the affix.

* Kāśikā on the dvigu and the four duration readings
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.51.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.80.htm
* Kāśikā on 5.1.87–88 lists dvisaṃvatsarīṇa, dvisāṃvatsarika, the
  corresponding tri forms, dvivarṣīṇa, dvivārṣika and dvivarṣa, with
  traivarṣika for the future. At 89 use the Nyāsa restriction of
  compulsory luk to an elapsed period with a sentient referent.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.87.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.88.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.89.htm
* Kāśikā 7.3.15 includes bhāvī with saṃvatsara. At 16 compare
  traivarṣika grain with a dvivārṣika man engaged for future work.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.15.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.16.htm
* Expansion, bha loss and internal ṇatva
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm

Ordinary temporal use, fresh dvi or tri with varṣa or saṃvatsara.
We take the compound branch and the independent loss of its internal
case endings. Inputs are parsed referent and unit identities, the
extent in years, the governing case shared by the two words, and a
duration reading. The delay before performance is contextual. The
predicted extensions concern other combinations of those readings.
No completion sense, other time units, feminine formation, pitch,
inflection or external junction. SLP1 throughout the sound calculation,
including M for the anusvāra of saṃvatsara. The output is a stem.
-/

namespace Panini.Whole.YearGrade

open Certified
open Batch.B099 (Span Plan)
open Batch.B020 (Case)
open VrddhiBases (Text Member Word render)

inductive Number where
  | two | three
  deriving DecidableEq

inductive Year where
  | varsa | samvatsara
  deriving DecidableEq

structure Input where
  numeral : Number
  years : Nat
  year : Year
  reading : Span
  source : Case := .acc
  firstUnit : Nat := 1
  lastUnit : Nat := 1
  counted : Nat := 0
  period : Nat := 0
  delay : Nat := 0

def amount : Number → Nat
  | .two => 2
  | .three => 3

def word : Number → Comparisons.CountWord
  | .two => .dvi
  | .three => .tri

def yearName : Year → String
  | .varsa => "varṣa"
  | .samvatsara => "saṃvatsara"

def source (x : Input) : DefaultAn.Source :=
  let first : CaseCompounds.Member :=
    {key := Shares.cardinal (amount x.numeral), unitId := x.firstUnit,
     vibhakti := x.source, object := x.counted, ground := 0,
     senses := if Comparisons.target (word x.numeral) x.years then [.numeral] else []}
  let last : CaseCompounds.Member :=
    {key := yearName x.year, unitId := x.lastUnit, vibhakti := x.source,
     object := x.period, ground := 1}
  .counted first last 0

def Linked (x : Input) :=
  x.firstUnit = x.lastUnit ∧ x.counted = x.period ∧ x.years = amount x.numeral

def Domain (x : Input) := Linked x ∧ x.source = .acc

theorem linked_iff (x : Input) : DefaultAn.supported (source x) = true ↔ Linked x := by
  have check : Comparisons.target (word x.numeral) x.years = true ↔
      x.years = amount x.numeral := by
    rw [Comparisons.target_iff]
    cases h : x.numeral <;> simp [Comparisons.matchesCount,word,amount]
  rw [DefaultAn.supported_iff]
  simp [DefaultAn.Supported,source,CaseCompounds.InFrame,Linked,check,
    List.mem_ite_nil_right,eq_comm (a := x.period)]

def role : Case → Batch.B099.Vibhakti
  | .acc => .acc
  | .ins => .instr
  | .gen => .gen
  | .nom => .nom
  | _ => .other

def time (x : Input) : TimeUnit.Input :=
  {head := match x.year with
     | .varsa => .varsa
     | .samvatsara => .vatsara (some "sam")
   number := some (Shares.cardinal (amount x.numeral))
   frame := .during x.reading
   source := role x.source}

def select (x : Input) :=
  if DefaultAn.supported (source x) then TimeUnit.plans (time x) else []

def Person (s : Span) := ∃ age, s = .elapsed age true

def Lost (p : Plan) := p = .luk .kha ∨ p = .luk .thanj
def Overt (p : Plan) := p = .overt .kha ∨ p = .overt .thanj

def Offered (x : Input) (p : Plan) :=
  (x.year = .varsa ∧ Lost p) ∨
  ((x.year = .samvatsara ∨ ¬ Person x.reading) ∧ Overt p)

private theorem governed (x : Input) :
    TimeUnit.Governed (time x) ↔ x.source = .acc := by
  cases h : x.source <;> simp [TimeUnit.Governed,time,h,role]

-- connects: Panini.Whole.DefaultAn | Panini.Whole.TimeUnit | selection_iff | The linked, numerically supported dvigu supplies the counted year to the real duration and loss competition.
theorem selection_iff (x : Input) (p : Plan) :
    p ∈ select x ↔ Domain x ∧ Offered x p := by
  have sentient : TimeUnit.Alive (time x).frame ↔ Person x.reading := by
    simp [TimeUnit.Alive,time,Person,Bool.exists_bool,or_comm]
  rw [select,List.mem_ite_nil_right,linked_iff,TimeUnit.plans_iff,governed,
      ← and_assoc,← show Domain x = (Linked x ∧ x.source = .acc) from rfl]
  apply and_congr_right
  intro _
  unfold TimeUnit.Licensed
  simp only [sentient]
  cases h : x.year <;>
    simp [Offered,h,time,TimeUnit.Extra,MeasuresOfTime.Time.EitherLoss,
      MeasuresOfTime.Time.EitherSuffix,Lost,Overt]

/-! The overt and lost cases share a citation. The initial aspirate
is retained for the substitution of 7.1.2 or 7.3.50. Only the terminal
ñ of ṭhañ is a marker here. The projections below are used exclusively
on the four alternatives established in selection_iff. -/

inductive Affix where
  | kha | thanj
  deriving DecidableEq

def affix : Plan → Affix
  | .overt .thanj | .luk .thanj => .thanj
  | _ => .kha

def missing : Plan → Bool
  | .luk _ => true
  | _ => false

def citation : Affix → Text
  | .kha => ['K','a']
  | .thanj => ['W','a','Y']

def marks (a : Affix) := (KinName.release (citation a)).2

def original : Affix → Elision.Form
  | .kha => ⟨.kh,[.a]⟩
  | .thanj => ⟨.«ṭh»,[.a]⟩

def event (a : Affix) (lost : Bool) : Technical.Test :=
  ⟨⟨some (.affix 0 [] [],original a), if lost then [] else [(original a).sounds],
    if lost then .named .luk else .plain⟩,.suffix [0],.anga,0⟩

theorem blocked (a : Affix) (b : Bool) :
    Technical.prevent (event a b) = true ↔ b = true := by
  rw [Technical.exactBlocking.iff_spec]
  cases b
  · simp [event,Technical.blocked,Technical.forbidden]
  · refine iff_of_true ⟨⟨⟨⟨_,rfl⟩,?_⟩,⟨[0],rfl,List.mem_cons_self⟩⟩,rfl,⟨.luk,rfl⟩⟩ rfl
    simp [Technical.unheard,event]

def first : Number → Member
  | .two => ⟨['d','v'],.i,[]⟩
  | .three => ⟨['t','r'],.i,[]⟩

def last : Year → Member
  | .varsa => ⟨['v'],.a,"rza".toList⟩
  | .samvatsara => ⟨['s'],.a,"Mvatsara".toList⟩

theorem cardinal (n : Number) :
    String.mk (Word (first n)) = Shares.cardinal (amount n) := by cases n <;> rfl

def facts (x : Input) : List VrddhiBases.Fact :=
  (if DefaultAn.supported (source x) then [.numeralLeft] else []) ++
  (if x.reading = .future then [.futureSuffix] else []) ++
  (if x.delay = 0 then [] else [.futureEvent])

def candidate (x : Input) (a : Affix) : VrddhiBases.Query :=
  ⟨first x.numeral,last x.year,⟨.taddhita,marks a,String.mk (citation a)⟩,facts x,
    ⟨false,true,Word (first x.numeral),render true (last x.year)⟩⟩

def shift (x : Input) (a : Affix) :=
  VrddhiBases.numeralsRun (candidate x a) || VrddhiBases.yearsRun (candidate x a)

def Future (x : Input) := x.year = .varsa ∧ x.reading = .future

theorem shift_iff (x : Input) (h : Linked x) (a : Affix) :
    shift x a = true ↔ a = .thanj ∧ ¬ Future x := by
  have target : VrddhiBases.Target (candidate x a) false true :=
    (VrddhiBases.form_iff _ _ _).mp rfl
  have marked : VrddhiBases.Marked (candidate x a).affix ↔ a = .thanj := by
    cases a <;> simp [candidate,VrddhiBases.Marked,VrddhiBases.Ny,marks,citation,
      KinName.release] <;> decide
  have right : VrddhiBases.name (candidate x a).r =
      if x.year = .varsa then "varza" else "saMvatsara" := by
    cases y : x.year <;> simp [candidate,y] <;> rfl
  simp only [shift,Bool.or_eq_true,VrddhiBases.exactNumerals.iff_spec,
    VrddhiBases.exactYears.iff_spec,VrddhiBases.Numerals,VrddhiBases.Years,
    target,marked,right,and_true,← and_or_left]
  by_cases y : x.year = .varsa <;> by_cases f : x.reading = .future <;>
    by_cases d : x.delay = 0 <;>
    simp [candidate,facts,linked_iff,h,y,f,d,Future]

def ordinary (x : Input) (a : Affix) : VerbAlternation.Site :=
  let m := first x.numeral
  {left := m.onset, trial := VrddhiBases.sound m.vowel, right := m.rest ++ Word (last x.year),
   a := {cls := .taddhita, text := (KinName.release (citation a)).1,
         marks := if (marks a).contains 'Y' then [.ny] else []},
   out := render true m ++ Word (last x.year)}

theorem ordinary_iff (x : Input) (a : Affix) :
    VerbAlternation.initialRun (ordinary x a) = true ↔ a = .thanj := by
  rw [VerbAlternation.exactInitial.iff_spec]
  have sign : VerbAlternation.Marked (ordinary x a).a ↔ a = .thanj := by
    cases a <;> simp [VerbAlternation.Marked,ordinary,marks,citation,KinName.release] <;> decide
  have shape : VerbAlternation.First (ordinary x a) := by
    rw [VerbAlternation.First,← VerbAlternation.raiseSite_iff]
    cases n : x.numeral <;> cases y : x.year <;> simp only [ordinary,n,y] <;>
      exact ⟨by simp [first] <;> decide,rfl⟩
  exact ⟨fun t => sign.mp t.2.1,fun s => ⟨rfl,sign.mpr s,shape⟩⟩

inductive Site where
  | left | right | neither
  deriving DecidableEq

def place (x : Input) (a : Affix) : Site :=
  if shift x a then .right
  else if VerbAlternation.initialRun (ordinary x a) then .left
  else .neither

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.VrddhiBases | placement | The ordinary marked-affix grant reaches the numeral only in future varṣa. The two right-member rules displace it everywhere else.
theorem placement (x : Input) (h : Linked x) :
    place x .kha = .neither ∧
    place x .thanj = (if x.year = .varsa ∧ x.reading = .future then .left else .right) := by
  by_cases f : Future x <;> simp [place,shift_iff x h,ordinary_iff,← show
    Future x = (x.year = .varsa ∧ x.reading = .future) from rfl,f]

/-! Both expansions encounter a base still ending in short a. Only
after that decision do we inspect the new onset, remove final a at
the bha boundary, and read the newly exposed consonant before īn. -/

def expand (a : Affix) (base : Text) : Text :=
  match a with
  | .kha => FieldUse.expose .kha
  | .thanj =>
    (DutyName.segment (.other (base.getLast?.getD ' ')) (KinName.release (citation a)).1).2

def body : Affix → Text
  | .kha => ['I','n','a']
  | .thanj => ['i','k','a']

theorem expansion (a : Affix) (u : Text) : expand a (u ++ ['a']) = body a := by
  cases a
  · exact ((FieldUse.expose_iff .kha _).mpr
      (Or.inl ⟨rfl,by simp [FieldUse.change],['a'],Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩)).symm
  · have ik := (DutyName.segment_iff (.other 'a') ['W','a'] .ik ['i','k','a']).mpr
      (by simp [DutyName.Segment,RootGrades.SubstituteK,VrddhiBases.ThaReplacement])
    have l : (u ++ ['a']).getLast? = some 'a' := by simp
    simp only [expand,l,Option.getD_some]
    exact congrArg Prod.snd ik

/-- The classification edge needs the radical of a long vowel, including
the ī of īn. Its left context uses underlying m for M. The surface text
for deletion and ṇatva still retains both M and vowel length. -/
def radical (c : Char) : Sound :=
  ((Grammar.Phonemes.readChar? c).map Batch.B163.Phone.base).getD .m

def edge (a : Affix) (base e : Text) : Bases.Edge :=
  ⟨base.map radical,
   some {family := .afterSupThroughKap (String.mk (citation a)),
         onset := radical (e.headD ' '),
         markers := (marks a).filterMap Grammar.Phonemes.readSound?},.bha⟩

def removeA (a : Affix) (base e : Text) :=
  if Bases.classify Bases.bha (edge a base e) then VrddhiStem.clip base e else base

theorem contact (a : Affix) (u : Text) :
    removeA a (u ++ ['a']) (expand a (u ++ ['a'])) = u := by
  rw [expansion,removeA,if_pos]
  · symm
    apply (VrddhiStem.contact_iff ..).mp
    exact Or.inl ⟨by simp [VrddhiStem.Cut],by simp⟩
  · rw [Bases.exactBha.iff_spec]
    cases a <;> exact ⟨_,rfl,⟨Or.inr ⟨_,rfl⟩,rfl⟩,by decide,Or.inr (by decide),rfl⟩

def trigger (u : Text) : ClusterChanges.Letter :=
  match u.getLast? with
  | some 'r' => ClusterChanges.lit .r
  | some 'z' => ClusterChanges.lit .«ṣ»
  | _ => .other

def dental (u : Text) : ClusterChanges.Local :=
  ⟨ClusterChanges.propose (trigger u) [.plain .ii],0,0⟩

def pronounce (u e : Text) :=
  match e with
  | 'I' :: 'n' :: tail =>
    if ClusterChanges.separated (dental u) then 'I' :: 'R' :: tail else e
  | _ => e

theorem retroflex (u : Text) (h : u.getLast? = some 'z' ∨ u.getLast? = some 'r') :
    pronounce u (body .kha) = ['I','R','a'] := by
  have ok : ClusterChanges.separated (dental u) = true := by
    rw [ClusterChanges.exactSeparated.iff_spec]
    refine ⟨⟨rfl,?_,?_,rfl⟩,rfl,by simp [dental,ClusterChanges.propose],rfl⟩
    · rcases h with e|e <;>
        simp [dental,ClusterChanges.propose,trigger,e,ClusterChanges.Cause,
          ClusterChanges.base,ClusterChanges.lit,Batch.B126.Phone.radical]
    · simp only [dental,ClusterChanges.propose,List.map_cons,List.map_nil,
        List.forall_mem_singleton,← ClusterChanges.clear_iff]
      decide
  simp [pronounce,body,ok]

def grade (n : Number) (y : Year) (s : Site) : Text :=
  render (s == .left) (first n) ++ render (s == .right) (last y)

/-- The independent spelling separates the initial cluster of the
cardinal, its first vowel, and the year without final a. -/
def onset : Number → Text
  | .two => ['d','v']
  | .three => ['t','r']

def trunk (n : Number) (y : Year) (s : Site) :=
  onset n ++ [if s = .left then 'E' else 'i'] ++
    (if y = .varsa then ['v'] else ['s']) ++ [if s = .right then 'A' else 'a'] ++
    (if y = .varsa then ['r','z'] else "Mvatsar".toList)

theorem grade_eq (n : Number) (y : Year) (s : Site) :
    grade n y s = trunk n y s ++ ['a'] := by cases n <;> cases y <;> cases s <;> rfl

def finish (n : Number) (y : Year) (s : Site) (a : Affix) :=
  let base := grade n y s
  let suffix := expand a base
  let u := removeA a base suffix
  u ++ pronounce u suffix

-- connects: Panini.Whole.VrddhiStem | Panini.Certified.ClusterChanges | finish_eq | After a-loss ṣ or r triggers ṇ across the exposed long ī of kha. The ik substitute has no n site.
-- connects: Panini.Whole.DutyName | Panini.Whole.FieldUse | finish_eq | The intact year final selects ik on ṭhañ while the separate kha expansion supplies the īn that participates in ṇatva.
theorem finish_eq (n : Number) (y : Year) (s : Site) (a : Affix) :
    finish n y s a = trunk n y s ++
      (if a = .kha then ['I','R','a'] else ['i','k','a']) := by
  have final : (trunk n y s).getLast? = some 'z' ∨ (trunk n y s).getLast? = some 'r' := by
    cases y <;> simp [trunk,List.getLast?_append]
  unfold finish
  dsimp only
  rw [grade_eq,contact,expansion]
  cases a
  · rw [retroflex _ final]; rfl
  · rfl

def stem (x : Input) (p : Plan) :=
  let a := affix p
  if Technical.prevent (event a (missing p)) then grade x.numeral x.year .neither
  else finish x.numeral x.year (place x a) a

def silentWord (x : Input) := trunk x.numeral x.year .neither ++ ['a']
def longWord (x : Input) := trunk x.numeral x.year .neither ++ ['I','R','a']
def strongWord (x : Input) (s : Site) := trunk x.numeral x.year s ++ ['i','k','a']

def MarkedWord (x : Input) (w : Text) :=
  (Future x ∧ w = strongWord x .left) ∨ (¬ Future x ∧ w = strongWord x .right)

def Spelled (x : Input) (p : Plan) (w : Text) :=
  (Lost p ∧ w = silentWord x) ∨ (p = .overt .kha ∧ w = longWord x) ∨
    (p = .overt .thanj ∧ MarkedWord x w)

theorem spells_iff (x : Input) (h : Linked x) (p : Plan) (hp : Offered x p) (w : Text) :
    w = stem x p ↔ Spelled x p w := by
  have init := (placement x h).1
  have second := (placement x h).2
  change place x .thanj = (if x.year = .varsa ∧ x.reading = .future then .left else .right)
    at second
  rcases hp with ⟨_,rfl|rfl⟩ | ⟨_,rfl|rfl⟩ <;>
    simp [Spelled,Lost,stem,affix,missing,blocked,grade_eq,init,second,finish_eq,
      silentWord,longWord,MarkedWord,strongWord,Future]
  split <;> simp_all

def run (x : Input) := (select x).map (fun p => (p,stem x p))

def History (x : Input) (p : Plan) (w : Text) :=
  Domain x ∧ Offered x p ∧ Spelled x p w

-- connects: Panini.Whole.TimeUnit | Panini.Certified.VrddhiBases | sound_complete | The selected year, predicate and surviving suffix choose the eligible site and the resulting stem.
-- connects: Panini.Certified.Technical | Panini.Certified.VrddhiBases | sound_complete | Luk of the actual affix blocks its aṅga operation before either year grade can act.
theorem sound_complete (x : Input) (p : Plan) (w : Text) :
    (p,w) ∈ run x ↔ History x p w := by
  simp only [run,List.mem_map,Prod.mk.injEq,selection_iff]
  constructor
  · rintro ⟨q,⟨h,k⟩,rfl,rfl⟩
    exact ⟨h,k,(spells_iff x h.1 q k _).mp rfl⟩
  · rintro ⟨h,k,e⟩
    exact ⟨p,⟨h,k⟩,rfl,((spells_iff x h.1 p k w).mpr e).symm⟩

theorem continues {x : Input} {p : Plan} (h : p ∈ select x) :
    ∃ w, (p,w) ∈ run x ∧ History x p w := by
  have k : (p,stem x p) ∈ run x := List.mem_map.mpr ⟨p,h,rfl⟩
  exact ⟨_,k,(sound_complete ..).mp k⟩

theorem progress (x : Input) : Domain x ↔ run x ≠ [] := by
  simp [Domain,run,select,linked_iff,TimeUnit.productive,governed,List.map_eq_nil_iff]

def grammar : Pass Input Plan Text where
  accepts := Domain
  allows := History
  run := run
  checked := sound_complete
  progress := by
    intro x
    constructor
    · intro h
      obtain ⟨⟨p,w⟩,m⟩ := List.exists_mem_of_ne_nil _ ((progress x).mp h)
      exact ⟨p,w,(sound_complete ..).mp m⟩
    · rintro ⟨_,_,h,_⟩
      exact h

/-- Three possible surface shapes. Only a varṣa expression can have
the bare shape. Elapsed sentient varṣa has no other shape. -/
def Language (x : Input) (w : Text) :=
  Domain x ∧ ((x.year = .varsa ∧ w = silentWord x) ∨
    ((x.year = .samvatsara ∨ ¬ Person x.reading) ∧
      (w = longWord x ∨ MarkedWord x w)))

theorem words_iff (x : Input) (w : Text) :
    w ∈ grammar.outputs x ↔ Language x w := by
  rw [Pass.realizes]
  change (∃ p, History x p w) ↔ _
  constructor
  · rintro ⟨p,d,h,g⟩
    refine ⟨d,?_⟩
    rcases h with ⟨y,rfl|rfl⟩|⟨y,rfl|rfl⟩ <;> simp [Spelled,Lost] at g
    · exact .inl ⟨y,g⟩
    · exact .inl ⟨y,g⟩
    · exact .inr ⟨y,.inl g⟩
    · exact .inr ⟨y,.inr g⟩
  · rintro ⟨d,⟨y,g⟩|⟨y,g|g⟩⟩
    · exact ⟨.luk .kha,d,.inl ⟨y,.inl rfl⟩,.inl ⟨.inl rfl,g⟩⟩
    · exact ⟨.overt .kha,d,.inr ⟨y,.inl rfl⟩,.inr (.inl ⟨rfl,g⟩)⟩
    · exact ⟨.overt .thanj,d,.inr ⟨y,.inr rfl⟩,.inr (.inr ⟨rfl,g⟩)⟩

/-- The grammar has no recursive search. A single gate precedes
TimeUnit's finite search and one fixed sequence of edits per history. -/
theorem bound (x : Input) : (run x).length ≤ 4 := by
  rw [run,List.length_map,select]
  split
  · exact (TimeUnit.capacity _).1
  · decide

theorem future_iff (x : Input) :
    strongWord x .left ∈ grammar.outputs x ↔ Domain x ∧ Future x := by
  have different : strongWord x .left ≠ silentWord x ∧
      strongWord x .left ≠ longWord x ∧ strongWord x .left ≠ strongWord x .right := by
    unfold strongWord silentWord longWord
    cases x.numeral <;> cases x.year <;> decide
  rw [words_iff,Language]
  simp only [MarkedWord,different.1,different.2.1,different.2.2,and_false,
    or_false,false_or,and_true]
  refine and_congr_right fun _ => ⟨And.right,fun f => ⟨.inr ?_,f⟩⟩
  simp [Person,f.2]

/-- Even the full technical history is invariant under postponing
the work. Changing the suffix meaning instead can move the grade. -/
theorem timing (x : Input) (delay : Nat) (p : Plan) (w : Text) :
    (p,w) ∈ run {x with delay} ↔ (p,w) ∈ run x := by
  rw [sound_complete,sound_complete]
  rfl

theorem merged (x : Input) :
    ((.luk .kha,silentWord x) ∈ run x ∧ (.luk .thanj,silentWord x) ∈ run x) ↔
      Domain x ∧ x.year = .varsa := by
  simp [sound_complete,History,Offered,Lost,Overt,Spelled]

def hired : Input := {numeral := .two,years := 2,year := .varsa,reading := .hired,delay := 12}
def grain : Input := {numeral := .three,years := 3,year := .varsa,reading := .future}
def child : Input := {hired with reading := .elapsed true true,delay := 0}
def calendar : Input := {grain with year := .samvatsara}
def spellings (x : Input) := (grammar.outputs x).map String.mk

theorem examples :
    spellings hired = ["dvivarzIRa","dvivArzika","dvivarza","dvivarza"] ∧
    spellings grain = ["trivarzIRa","trEvarzika","trivarza","trivarza"] ∧
    spellings calendar = ["trisaMvatsarIRa","trisAMvatsarika"] ∧
    spellings child = ["dvivarza","dvivarza"] := by decide

theorem controls :
    "dvEvarzika" ∉ spellings hired ∧ "trivArzika" ∉ spellings grain ∧
    "trEsaMvatsarika" ∉ spellings calendar ∧ "dvivArzika" ∉ spellings child ∧
    "dvivarzIna" ∉ spellings hired ∧ run {hired with source := .ins} = [] ∧
    run {hired with years := 3} = [] ∧ run {hired with period := 7} = [] ∧
    run {hired with lastUnit := 8} = [] := by decide

end Panini.Whole.YearGrade
