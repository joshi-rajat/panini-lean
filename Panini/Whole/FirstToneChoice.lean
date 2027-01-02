import Panini.Whole.FirstTone

/-!
# Choosing the primary contour of an analysed compound

Compare the Kāśikā readings in Certified.FirstAccent (6.2.5–10, 12–14,
21–32, 34–35) with the default of Certified.AccentRemainders (6.1.223).
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.34.htm

We start after formation, in the supplied order. Inputs include the sense,
derivational parts, kind, gender and lexical pitch of each analysed reading.
Case and number come from the internal suP positions. Unjoined stem phones
supply both lexical keys and vowel counts, including the pre-junction ending
of the second member in 29. This restricts the spelling to the phone
inventory in Grammar.Phonemes. No segmental changes, external inflection,
dependent pitches or inference from an unanalysed string.

FirstTone studies several formation routes, YoungTone derives the lexical
pitch of kumāra, and SchoolTone treats pupil names. Here even multi-member
dvandvas and binary tatpuruṣas share one final-accent competition. We use
the broad school on kumāra. Pratyenas requires displacement, a guild allows
both sites. In 30–31 a final high can re-enter even with successful retention.
For 34 the whole series must qualify. Where it does, retaining every earlier
pitch already includes every numeral. Otherwise only the earlier numerals
can contribute in 35.

The default is relative to these grounds alone. In particular 32 tests the
specific restoration, without computing the earlier locative and intervening
kṛt proposals. The interpretation assumes consistent lexical analyses and
no other competing rules. Overlapping optional grounds contribute their
alternatives once per site. No cross-family priorities are inferred.
-/

namespace Panini.Whole.FirstToneChoice

open Certified Batch Grammar.Phonemes
open FirstAccent

structure Word where
  stem : B163.Stem
  tones : Contour
  sup : B018.Sup := 0
  clan : Clan := .other
  warrior : Bool := false
  consecratedLineage : Bool := false
  numeral : Bool := false

def Word.key (w : Word) := Integration.Nasal.spell w.stem

def Word.member (w : Word) : Member :=
  { key := w.key, tones := w.tones, clan := w.clan, warrior := w.warrior,
    consecratedLineage := w.consecratedLineage, numeral := w.numeral
    number := match B018.numberAt w.sup.val with
      | .eka => .sg | .dvi => .du | .bahu => .pl }

def Word.ending (w : Word) : Ending :=
  match w.stem.getLast?.map B163.Phone.base with
  | some .a => .a | some .i => .i | some .u => .u
  | some .«ṛ» => .vocalicR | some .«ḷ» => .vocalicL
  | some .e => .e | some .o => .o | some .ai => .ai | some .au => .au
  | _ => .consonant

def Word.sourceCase (w : Word) : Case :=
  match (B018.caseAt w.sup).val with
  | 0 => .nominative | 1 => .accusative | 2 => .instrumental
  | 3 => .dative | 4 => .ablative | 5 => .genitive | _ => .locative

structure Input where
  first : Word
  middle : List Word := []
  last : Word
  kind : Kind := .dependent
  gender : B134.Gender := .masculine
  roles : List Role := []
  senses : List Sense := []
  heads : List Head := []
  modifies : Target := .other
  secondDvigu : Bool := false
  parts : List Part := []

def frame (i : Input) : Compound :=
  { first := i.first.key, second := i.last.key, kind := i.kind, gender := i.gender,
    roles := i.roles, senses := i.senses, heads := i.heads, modifies := i.modifies,
    parts := i.parts, secondDvigu := i.secondDvigu, ending := i.last.ending,
    sourceCase := i.first.sourceCase }

def earlier (i : Input) := i.first :: i.middle
def members (i : Input) := (earlier i).map Word.member
def old (i : Input) := (members i).flatMap Member.tones
def counted (i : Input) := (members i).flatMap numeralLine
def width (i : Input) := i.last.tones.length
def total (i : Input) := (old i).length + width i
def whole (i : Input) := slp ((earlier i).flatMap Word.stem ++ i.last.stem)

def aligned (w : Word) :=
  decide (0 < w.tones.length) && w.tones.length == B132.nuclei (slp w.stem) &&
    decide ((w.tones.filter Option.isSome).length ≤ 1)

def Aligned (w : Word) :=
  0 < w.tones.length ∧ w.tones.length = B132.nuclei (slp w.stem) ∧
    (w.tones.filter Option.isSome).length ≤ 1

def valid (i : Input) :=
  (i.kind == .dvandva || (tat (frame i) && i.middle.isEmpty)) &&
    (earlier i).all aligned && aligned i.last

def Domain (i : Input) :=
  ((i.kind = .dvandva ∨ (Tat (frame i) ∧ i.middle = [])) ∧
    (∀ w ∈ earlier i, Aligned w)) ∧ Aligned i.last

theorem valid_iff (i : Input) : valid i = true ↔ Domain i := by
  have a (w : Word) : aligned w = true ↔ Aligned w := by simp [aligned,Aligned,and_assoc]
  simp [valid,Domain,tat_iff,a]

theorem both_positive (i : Input) (h : Domain i) :
    0 < (old i).length ∧ 0 < width i := by
  have pos := (h.1.2 i.first (by simp [earlier])).1
  refine ⟨?_,h.2.1⟩
  simp only [old,members,earlier,List.map_cons,List.flatMap_cons,List.length_append]
  exact Nat.add_pos_left pos _

private theorem before_count (ws : List Word) (h : ∀ w ∈ ws, Aligned w) :
    B132.nuclei (slp (ws.flatMap Word.stem)) =
      ((ws.map Word.member).flatMap Member.tones).length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have head := (h w (by simp)).2.1
    have tail := ih (fun v hv => h v (by simp [hv]))
    simp [Word.member,B132.nuclei,slp,List.filter_append] at head tail ⊢
    rw [head,tail]

theorem seats (i : Input) (h : Domain i) : B132.nuclei (whole i) = total i := by
  unfold total old members width
  rw [← before_count _ h.1.2,h.2.2.1]
  simp [whole,B132.nuclei,slp,List.filter_append]

theorem counted_length (i : Input) : (counted i).length = (old i).length := by
  unfold counted old
  induction members i with
  | nil => rfl
  | cons m ms ih =>
    cases hn : m.numeral <;> simp [numeralLine,hn,ih]

inductive Site where
  | preserved | numerals | initial | final
  deriving DecidableEq

def realize (i : Input) : Site → Contour
  | .preserved => old i ++ List.replicate (width i) none
  | .numerals => counted i ++ List.replicate (width i) none
  | .initial => high :: List.replicate (total i - 1) none
  | .final => List.replicate (total i - 1) none ++ [high]

def ContourAt (i : Input) (z : Contour) : Site → Prop
  | .preserved => Preserved (old i) (width i) z
  | .numerals => Preserved (counted i) (width i) z
  | .initial => AtStart (old i) (width i) z
  | .final => AtEnd (old i) (width i) z

theorem realize_iff (i : Input) (s : Site) (z : Contour) :
    realize i s = z ↔ ContourAt i z s := by
  cases s <;> simp [realize,ContourAt,Preserved,AtStart,AtEnd,low_iff,total,eq_comm]

def background (i : Input) : AccentRemainders.Samasa :=
  ⟨⟨{base := whole i},(realize i .final).map FirstTone.encode⟩,
    .elsewhere,slp i.last.stem,i.last.tones.map FirstTone.encode⟩

theorem background_ok (i : Input) (h : Domain i) :
    AccentRemainders.compound (background i) = true := by
  have pos : 0 < total i := Nat.add_pos_right _ (both_positive i h).2
  rw [AccentRemainders.exactCompound.iff_spec]
  refine ⟨.inr rfl,?_,?_⟩
  · change B132.nuclei (whole i) ≠ 0
    rw [seats i h]
    omega
  · have empty : B132.nuclei "" = 0 := rfl
    have tail : total i - (total i - 1) - 1 = 0 := by omega
    simp [AccentBases.Peak,AccentBases.size,background,seats i h,empty,realize,
      FirstTone.encode,B132.acute,B132.lows,high,tail]
    omega

/-! ## Which readings entitle the first member to keep its pitch?

All these prescriptions propose the same contour. We factor the common
event out of their specifications before deciding on an output site. -/

def contextual (q : Query) :=
  FirstAccent.run inheritance .retain q || FirstAccent.run impediment .retain q ||
  FirstAccent.run pretext .retain q || FirstAccent.run windbreak .retain q ||
  FirstAccent.run fresh .retain q || FirstAccent.run className .retain q ||
  FirstAccent.run nestedMeasure .retain q || FirstAccent.run trade .retain q ||
  FirstAccent.run neuter .retain q || FirstAccent.run supposition .retain q ||
  FirstAccent.run former .retain q || FirstAccent.run near .retain q

def Contextual (c : Compound) :=
  Tat c ∧ (
    (c.second = "dāyāda" ∧ .inheritance ∈ c.roles) ∨
    ((c.second = "cira" ∨ c.second = "kṛcchra") ∧ .impededActivity ∈ c.roles) ∨
    (c.second = "pada" ∧ .pretext ∈ c.senses) ∨
    (c.second = "nivāta" ∧ .windShelter ∈ c.senses) ∨
    (c.second = "śārada" ∧ .seasonal ∉ c.senses) ∨
    ((c.second = "adhvaryu" ∨ c.second = "kaṣāya") ∧ .className ∈ c.senses) ∨
    (c.secondDvigu = true ∧ .measure ∈ c.senses) ∨
    (c.second = "vāṇija" ∧ (.destination ∈ c.roles ∨ .merchandise ∈ c.roles)) ∨
    ((c.second = "mātra" ∨ c.second = "upajñā" ∨ c.second = "upakrama" ∨
      c.second = "chāyā") ∧ c.gender = .neuter) ∨
    ((c.second = "āśaṅka" ∨ c.second = "ābādha" ∨ c.second = "nedīyas") ∧
      .conjecture ∈ c.senses) ∨
    (c.second = "pūrva" ∧ .formerly ∈ c.senses) ∨
    ((c.second = "savidha" ∨ c.second = "sanīḍa" ∨ c.second = "samaryāda" ∨
      c.second = "saveśa" ∨ c.second = "sadeśa") ∧ .proximity ∈ c.senses))

theorem contextual_iff (q : Query) :
    contextual q = true ↔ Contextual q.c ∧ Event .retain q := by
  simp only [contextual,Bool.or_eq_true,exactInheritance.iff_spec,exactImpediment.iff_spec,
    exactPretext.iff_spec,exactWindbreak.iff_spec,exactFresh.iff_spec,exactClassName.iff_spec,
    exactNestedMeasure.iff_spec,exactTrade.iff_spec,exactNeuter.iff_spec,
    exactSupposition.iff_spec,exactFormer.iff_spec,exactNear.iff_spec,
    Inheritance,Impediment,Pretext,Windbreak,Fresh,ClassName,NestedMeasure,Trade,
    Neuter,Supposition,Former,Near,Contextual,and_or_left,or_and_right,and_assoc,or_assoc]

def ordinaryKeep (q : Query) :=
  contextual q || FirstAccent.run quality .retain q || FirstAccent.run activity .retain q ||
    FirstAccent.run youth .retain q || FirstAccent.run reckoning .retain q ||
    FirstAccent.run nonTemporal .retain q

def Grounds (c : Compound) :=
  Contextual c ∨
  (c.kind = .dependent ∧ c.first ∈ vispasta ∧ .quality ∈ c.heads ∧ c.modifies = .property) ∨
  (Karm c ∧ .action ∈ c.roles ∧ (c.second = "avama" ∨ .substitute "śra" ∈ c.parts ∨
    .substitute "jya" ∈ c.parts ∨ .substitute "kan" ∈ c.parts ∨ .base "pāpa" ∈ c.parts)) ∨
  (Karm c ∧ c.first = "kumāra") ∨ Reckoning c ∨
  (c.sourceCase = .locative ∧ .time ∉ c.roles ∧
    (c.second = "siddha" ∨ c.second = "śuṣka" ∨ c.second = "pakva" ∨ c.second = "bandha"))

theorem ordinaryKeep_iff (q : Query) :
    ordinaryKeep q = true ↔ Grounds q.c ∧ Event .retain q := by
  simp only [ordinaryKeep,Bool.or_eq_true,contextual_iff,exactQuality.iff_spec,
    exactActivity.iff_spec,exactYouth.iff_spec,exactMeasureBase.iff_spec,
    exactNonTemporal.iff_spec,Quality,Activity,Youth,MeasureBase,NonTemporal,
    Grounds,vispasta,List.mem_cons,List.not_mem_nil,or_false,or_and_right,and_assoc,or_assoc]

def query (i : Input) (s : Site) : Query :=
  ⟨frame i,old i,width i,realize i s⟩

def Marked (i : Input) := ∃ t : B134.Pitch, some t ∈ old i

def varies (i : Input) :=
  FirstAccent.run many .vary (query i .final) ||
  FirstAccent.run spans .vary (query i .final)

def Flexible (i : Input) :=
  ((Reckoning (frame i) ∧ i.first.key = "bahu") ∨
   (Dvigu (frame i) ∧ (i.last.key = "diṣṭi" ∨ i.last.key = "vitasti"))) ∧ Marked i

theorem varies_iff (i : Input) : varies i = true ↔ Flexible i := by
  have endSite : AtEnd (old i) (width i) (realize i .final) :=
    (realize_iff i .final _).mp rfl
  simp only [varies,Bool.or_eq_true,exactMany.iff_spec,exactSpans.iff_spec,
    Many,Spans,query,Event,Realizes,endSite,or_true,and_true,Flexible,Marked,or_and_right,
    and_assoc]
  rfl

def forced (i : Input) := FirstAccent.run pratyenas .initial (query i .initial)
def mayRaise (i : Input) := FirstAccent.run guild .initialOrRetain (query i .initial)

def Forced (i : Input) :=
  Karm (frame i) ∧ i.first.key = "kumāra" ∧ i.last.key = "pratyenas" ∧ Marked i

def MayRaise (i : Input) :=
  Karm (frame i) ∧ i.first.key = "kumāra" ∧ .guild ∈ i.heads ∧ Marked i

theorem forced_iff (i : Input) : forced i = true ↔ Forced i := by
  have start : AtStart (old i) (width i) (realize i .initial) :=
    (realize_iff i .initial _).mp rfl
  simp only [forced,exactPratyenas.iff_spec,Pratyenas,query,Event,Realizes,start,and_true]
  rfl

theorem mayRaise_iff (i : Input) : mayRaise i = true ↔ MayRaise i := by
  have start : AtStart (old i) (width i) (realize i .initial) :=
    (realize_iff i .initial _).mp rfl
  simp only [mayRaise,exactGuild.iff_spec,Guild,query,Event,Realizes,start, true_or,and_true]
  rfl

def series (i : Input) (s : Site) : Series :=
  { kind := i.kind, first := i.first.member, middle := i.middle.map Word.member,
    last := i.last.member, out := realize i s }

def royal (i : Input) := keepSeries princely (series i .preserved)
def numeric (i : Input) := numberSeries (series i .numerals)

def Royal (i : Input) :=
  i.kind = .dvandva ∧ (∀ m ∈ members i ++ [i.last.member],
    m.number = .pl ∧ m.warrior = true ∧ m.consecratedLineage = true ∧
      (m.clan = .andhaka ∨ m.clan = .vrsni)) ∧ Marked i

def Numeric (i : Input) :=
  i.kind = .dvandva ∧ ∃ m ∈ members i, m.numeral = true ∧
    ∃ t : B134.Pitch, some t ∈ m.tones

theorem royal_iff (i : Input) : royal i = true ↔ Royal i := by
  rw [royal,exactPrinces.iff_spec,Princes,SeriesEvent]
  have pres : Preserved (old i) (width i) (realize i .preserved) :=
    (realize_iff i .preserved _).mp rfl
  have mark : (∃ m ∈ members i, ∃ t : B134.Pitch, some t ∈ m.tones) ↔ Marked i := by
    constructor
    · rintro ⟨m,hm,t,ht⟩
      exact ⟨t,List.mem_flatMap.mpr ⟨m,hm,ht⟩⟩
    · rintro ⟨t,ht⟩
      obtain ⟨m,hm,h⟩ := List.mem_flatMap.mp ht
      exact ⟨m,hm,t,h⟩
  unfold Royal
  exact and_congr_right fun _ => and_congr_right fun _ =>
    (and_iff_left pres).trans mark

theorem numeric_iff (i : Input) : numeric i = true ↔ Numeric i := by
  rw [numeric,exactNumerals.iff_spec,Numerals]
  have pres : Preserved (counted i) (width i) (realize i .numerals) :=
    (realize_iff i .numerals _).mp rfl
  exact and_congr_right (fun _ => and_iff_left pres)

/-! ## Competition and progress

The probes use the actual retained, initial and final contours. A
special rule that licenses the ordinary final pitch on one branch
must not lose that branch to the general preservation probe. -/

def retain (i : Input) :=
  if i.kind == .dvandva then royal i else ordinaryKeep (query i .preserved)

def Claim (i : Input) :=
  Royal i ∨ (i.kind ≠ .dvandva ∧ Grounds (frame i) ∧ Marked i)

theorem retain_iff (i : Input) : retain i = true ↔ Claim i := by
  have pres : Preserved (old i) (width i) (realize i .preserved) :=
    (realize_iff i .preserved _).mp rfl
  by_cases h : i.kind = .dvandva
  · simp [retain,h,royal_iff,Claim]
  · have no : ¬Royal i := fun r => h r.1
    simp [retain,h,ordinaryKeep_iff,Claim,no,Event,Realizes,query,pres,Marked]

def select (i : Input) : Site → Bool
  | .preserved => (retain i || varies i) && !forced i
  | .numerals => numeric i && !royal i
  | .initial => forced i || mayRaise i
  | .final => (varies i || !(retain i || numeric i)) &&
      AccentRemainders.compound (background i)

def Permitted (i : Input) : Site → Prop
  | .preserved => (Claim i ∨ Flexible i) ∧ ¬Forced i
  | .numerals => Numeric i ∧ ¬Royal i
  | .initial => Forced i ∨ MayRaise i
  | .final => Flexible i ∨ ¬(Claim i ∨ Numeric i)

theorem select_iff (i : Input) (h : Domain i) (s : Site) :
    select i s = true ↔ Permitted i s := by
  cases s <;>
    simp only [select,Permitted, Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      Bool.eq_false_iff,Ne,retain_iff,varies_iff,forced_iff,numeric_iff,royal_iff,
      mayRaise_iff,background_ok i h,and_true]

def sites : List Site := [.initial,.preserved,.numerals,.final]

def run (i : Input) : List (Site × Contour) :=
  if valid i then (sites.filter (select i)).map fun s => (s,realize i s)
  else []

def Allows (i : Input) (s : Site) (z : Contour) :=
  Domain i ∧ Permitted i s ∧ ContourAt i z s

-- connects: Panini.Certified.FirstAccent | Panini.Certified.AccentRemainders | exact_run | Retentions, partial retentions and initial shifts compete with the high at the last vowel of all joined stems.
theorem exact_run (i : Input) (s : Site) (z : Contour) :
    (s,z) ∈ run i ↔ Allows i s z := by
  have listed : s ∈ sites := by cases s <;> decide
  by_cases h : Domain i
  · rw [run,if_pos ((valid_iff i).mpr h)]
    simp only [List.mem_map,List.mem_filter,select_iff i h,Prod.mk.injEq,realize_iff,Allows,h,true_and]
    constructor
    · rintro ⟨_,⟨_,hs⟩,rfl,hz⟩
      exact ⟨hs,hz⟩
    · exact fun ⟨hs,hz⟩ => ⟨s,⟨listed,hs⟩,rfl,hz⟩
  · simp [run,valid_iff,h,Allows]

theorem available (i : Input) : ∃ s, Permitted i s := by
  by_cases f : Forced i
  · exact ⟨.initial,.inl f⟩
  by_cases c : Claim i
  · exact ⟨.preserved,.inl c,f⟩
  by_cases n : Numeric i
  · exact ⟨.numerals,n,fun r => c (.inl r)⟩
  exact ⟨.final,.inr (not_or.mpr ⟨c,n⟩)⟩

theorem progress (i : Input) : Domain i ↔ ∃ s z, Allows i s z := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := available i
    exact ⟨s,realize i s,h,hs,(realize_iff ..).mp rfl⟩
  · rintro ⟨_,_,h,_,_⟩
    exact h

def pass : Pass Input Site Contour := ⟨Domain,Allows,run,exact_run,progress⟩

theorem length_preserved (i : Input) (s : Site) (z : Contour) (h : (s,z) ∈ run i) :
    z.length = B132.nuclei (whole i) := by
  obtain ⟨dom,_,hz⟩ := (exact_run ..).mp h
  have pos : 0 < total i := Nat.add_pos_right _ (both_positive i dom).2
  rw [← (realize_iff ..).mpr hz,seats i dom]
  unfold total at pos
  cases s <;> simp [realize,counted_length,total] <;> omega

/-! ## Recovering variation from the sound alone

Forget which branch was taken. The optional return to the end necessarily
produces a different contour. The guild option has a different consequence
if the supplied lexical pitch is already on the first vowel. -/

theorem audible_iff (i : Input) (z : Contour) :
    z ∈ pass.outputs i ↔ Domain i ∧ ∃ s, Permitted i s ∧ realize i s = z := by
  rw [pass.realizes]
  change (∃ s, Allows i s z) ↔ _
  simp only [Allows,realize_iff,exists_and_left]

private theorem final_disjoint (i : Input) (h : Domain i) (s : Site)
    (ne : s ≠ .final) : realize i s ≠ realize i .final := by
  obtain ⟨a,b⟩ := both_positive i h
  have atEnd : AtEnd (old i) (width i) (realize i .final) :=
    (realize_iff i .final _).mp rfl
  cases s with
  | final => exact (ne rfl).elim
  | preserved =>
    exact fun e => distinct_sites _ _ _ b ((realize_iff i .preserved _).mp e) atEnd
  | numerals =>
    have h' : AtEnd (counted i) (width i) (realize i .final) := by
      unfold AtEnd
      rw [counted_length]
      exact atEnd
    exact fun e => distinct_sites _ _ _ b ((realize_iff i .numerals _).mp e) h'
  | initial =>
    have p : 0 < total i - 1 := by unfold total; omega
    cases he : total i - 1 with
    | zero => omega
    | succ j => simp [realize,he,List.replicate_succ,high]

theorem final_iff (i : Input) :
    realize i .final ∈ pass.outputs i ↔ Domain i ∧ (Flexible i ∨ ¬(Claim i ∨ Numeric i)) := by
  rw [audible_iff]
  refine and_congr_right fun h => ⟨?_,fun p => ⟨.final,p,rfl⟩⟩
  rintro ⟨s,hs,e⟩
  have eq : s = .final := by
    exact Classical.byContradiction fun ne => final_disjoint i h s ne e
  subst s
  exact hs

theorem initial_coincides (i : Input) (h : Domain i) :
    realize i .initial = realize i .preserved ↔
      old i = high :: List.replicate ((old i).length - 1) none := by
  have pos := (both_positive i h).1
  have shape : total i - 1 = (old i).length - 1 + width i := by unfold total; omega
  rw [realize,realize,shape,← List.replicate_append_replicate]
  change ((high :: List.replicate ((old i).length - 1) none) ++
    List.replicate (width i) none = old i ++ List.replicate (width i) none) ↔ _
  exact ⟨fun e => (List.append_cancel_right e).symm,
    fun e => congrArg (· ++ List.replicate (width i) none) e.symm⟩

private theorem youth_claim (i : Input) (h : Forced i ∨ MayRaise i) : Claim i := by
  have common : Karm (frame i) ∧ i.first.key = "kumāra" ∧ Marked i := by
    rcases h with h|h <;> exact ⟨h.1,h.2.1,h.2.2.2⟩
  obtain ⟨kind,key,mark⟩ := common
  have hne : i.kind ≠ .dvandva := by
    intro e
    simp [Karm,frame,e] at kind
  exact .inr ⟨hne,.inr (.inr (.inr (.inl ⟨kind,key⟩))),mark⟩

private theorem flexible_keeps (i : Input) (h : Flexible i) : ¬Forced i := by
  intro forced'
  rcases h.1 with ⟨_,k⟩ | ⟨_,k⟩
  · simp [forced'.2.1] at k
  · simp [forced'.2.2.1] at k

def GuildContrast (i : Input) :=
  MayRaise i ∧ ¬Forced i ∧ old i ≠ high :: List.replicate ((old i).length - 1) none

/-- With neither source of genuine variation, any two admitted sites
sound alike. This includes the partial numeral case, where the retained
pitch need not be the pitch of the first member. -/
private theorem rigid (i : Input) (h : Domain i) (f : ¬Flexible i) (g : ¬GuildContrast i) :
    ∃ z, ∀ s, Permitted i s → realize i s = z := by
  by_cases c : Claim i
  · have n : ¬(Numeric i ∧ ¬Royal i) := by
      rintro ⟨num,no⟩
      exact c.elim no (fun t => t.1 num.1)
    by_cases p : Forced i
    · refine ⟨realize i .initial,?_⟩
      intro s hs
      cases s <;> simp [Permitted,c,f,n,p] at hs ⊢
    · refine ⟨realize i .preserved,?_⟩
      intro s hs
      cases s <;> simp [Permitted,c,f,n,p] at hs ⊢
      apply (initial_coincides i h).mpr
      exact Classical.byContradiction fun ne => g ⟨hs,p,ne⟩
  · have no : ¬(Forced i ∨ MayRaise i) := fun k => c (youth_claim i k)
    by_cases n : Numeric i
    · refine ⟨realize i .numerals,?_⟩
      intro s hs
      cases s <;> simp [Permitted,c,f,no,n] at hs ⊢
    · refine ⟨realize i .final,?_⟩
      intro s hs
      cases s <;> simp [Permitted,c,f,no,n] at hs ⊢

theorem two_contours_iff (i : Input) :
    (∃ x ∈ pass.outputs i, ∃ y ∈ pass.outputs i, x ≠ y) ↔
      Domain i ∧ (Flexible i ∨ GuildContrast i) := by
  simp only [audible_iff]
  constructor
  · rintro ⟨_,⟨h,s,hs,rfl⟩,_,⟨_,t,ht,rfl⟩,ne⟩
    refine ⟨h,?_⟩
    apply Classical.byContradiction
    intro neither
    obtain ⟨a,b⟩ := not_or.mp neither
    obtain ⟨_,uniq⟩ := rigid i h a b
    exact ne ((uniq s hs).trans (uniq t ht).symm)
  · rintro ⟨h,f|g⟩
    · exact ⟨_,⟨h,.preserved,⟨.inr f,flexible_keeps i f⟩,rfl⟩,
        _,⟨h,.final,.inl f,rfl⟩,final_disjoint i h .preserved (by decide)⟩
    · exact ⟨_,⟨h,.initial,.inr g.1,rfl⟩,
        _,⟨h,.preserved,⟨.inl (youth_claim i (.inr g.1)),g.2.1⟩,rfl⟩,
        fun eq => g.2.2 ((initial_coincides i h).mp eq)⟩

section Examples
open Sound
local instance : Coe Sound B163.Phone := ⟨B163.Phone.listed⟩

/- The example keys, feature contrasts and first pitches below follow
the witnesses of Certified.FirstAccent. We use low filler for a final
member whose lexical accent is replaced. Changed features, mixed lists
and misaligned vowel tiers are controls, without claims of attestation. -/

private def pair (x : B163.Stem) (tones : Contour) (y : B163.Stem) : Input :=
  { first := { stem := x, tones }
    last := { stem := y, tones := List.replicate (B132.nuclei (slp y)) none } }

private def heir := pair [v,i,d,y,.aa] [none,high] [d,.aa,y,.aa,d,a]
private def shelter := pair [k,u,«ṭ»,.ii] [none,high] [n,i,v,.aa,t,a]
private def inheritanceCase : Input := {heir with roles := [.inheritance]}

theorem sense_controls :
    run inheritanceCase = [(.preserved,[none,high,none,none,none])] ∧
    run heir = [(.final,[none,none,none,none,high])] ∧
    run {inheritanceCase with first := {heir.first with tones := [none,none]}} =
      [(.final,[none,none,none,none,high])] ∧
    run {shelter with senses := [.windShelter]} = [(.preserved,[none,high,none,none,none])] ∧
    run {shelter with senses := [.proximity]} = [(.final,[none,none,none,none,high])] ∧
    run {inheritanceCase with first := {heir.first with tones := [high]}} = [] := by decide

theorem activity_and_name_controls :
    run {pair [g,a,m,a,n,a] [high,none,none] [c,i,r,a] with roles := [.impededActivity]} =
      [(.preserved,[high,none,none,none,none])] ∧
    run {pair [m,.uu,t,r,a] [high,none] [p,a,d,a] with senses := [.pretext]} =
      [(.preserved,[high,none,none,none])] ∧
    run (pair [r,a,j,j,u] [high,none] [«ś»,.aa,r,a,d,a]) =
      [(.preserved,[high,none,none,none,none])] ∧
    run {pair [r,a,j,j,u] [high,none] [«ś»,.aa,r,a,d,a] with senses := [.seasonal]} =
      [(.final,[none,none,none,none,high])] ∧
    run {pair [k,a,«ṭh»,a] [none,high] [a,dh,v,a,r,y,u] with
      kind := .apposition, senses := [.className]} =
      [(.preserved,[none,high,none,none,none])] := by decide

private def nested : Input :=
  {pair [p,r,.aa,c,y,a] [high,none] [s,a,p,t,a,«ś»,a,m,a] with
    secondDvigu := true, senses := [.measure]}

theorem structure_controls :
    run nested = [(.preserved,[high,none,none,none,none,none])] ∧
    run {nested with secondDvigu := false} = [(.final,[none,none,none,none,none,high])] ∧
    run {first := {stem := [m,a,d,r,a], tones := [none,high], sup := 18},
         last := {stem := [v,.aa,«ṇ»,i,j,a], tones := [none,none,none]},
         roles := [.destination]} = [(.preserved,[none,high,none,none,none])] ∧
    run {pair [i,«ṣ»,u] [high,none] [ch,.aa,y,.aa] with gender := .neuter} =
      [(.preserved,[high,none,none,none])] := by decide

theorem temporal_and_spatial_controls :
    run {pair [g,a,m,a,n,a] [high,none,none] [.aa,b,.aa,dh,a] with senses := [.conjecture]} =
      [(.preserved,[high,none,none,none,none,none])] ∧
    run {pair [.aa,«ḍh»,y,a] [none,high] [p,.uu,r,v,a] with senses := [.formerly]} =
      [(.preserved,[none,high,none,none])] ∧
    run {pair [m,a,d,r,a] [none,high] [s,a,m,a,r,y,.aa,d,a] with senses := [.proximity]} =
      [(.preserved,[none,high,none,none,none,none])] := by decide

private def qualityCase : Input :=
  {pair [v,y,a,k,t,a] [falling,none] [k,a,«ṭ»,u,k,a] with
    heads := [.quality], modifies := .property}

private def going : Input :=
  {pair [g,a,m,a,n,a] [high,none,none] [«ś»,r,e,y,a,s] with
    kind := .apposition, roles := [.action], parts := [.substitute "śra"]}

private def pot : Input :=
  { first := {stem := [k,u,m,bh,.ii], tones := [none,high], sup := 18}
    last := {stem := [p,a,k,v,a], tones := [high,none]} }

theorem analysis_controls :
    run qualityCase = [(.preserved,[falling,none,none,none,none])] ∧
    run {qualityCase with modifies := .bearer} = [(.final,[none,none,none,none,high])] ∧
    run going = [(.preserved,[high,none,none,none,none])] ∧
    run {going with parts := [.base "śra"]} = [(.final,[none,none,none,none,high])] ∧
    run pot = [(.preserved,[none,high,none,none])] ∧
    run {pot with roles := [.time]} = [(.final,[none,none,none,high])] ∧
    run {pot with first := {pot.first with sup := 15}} =
      [(.final,[none,none,none,high])] := by constructor <;> decide

private def young : Input :=
  {pair [k,u,m,.aa,r,a] [none,none,high] [c,.aa,t,a,k,a] with
    kind := .apposition, heads := [.guild]}

theorem guild_controls :
    run young = [(.initial,[high,none,none,none,none,none]),
                 (.preserved,[none,none,high,none,none,none])] ∧
    run {young with heads := []} = [(.preserved,[none,none,high,none,none,none])] ∧
    run {young with heads := [], last := {young.last with stem := [p,r,a,t,y,e,n,a,s]}} =
      [(.initial,[high,none,none,none,none,none])] ∧
    run {young with kind := .dependent} = [(.final,[none,none,none,none,none,high])] := by
  decide

private def five : Word := {stem := [p,a,«ñ»,c,a], tones := [high,none], numeral := true}
private def much : Word := {stem := [b,a,h,u], tones := [none,high]}
private def span : Input :=
  {first := five, last := {stem := [v,i,t,a,s,t,i], tones := [none,high,none]}, kind := .numeral}
private def vessel : Input :=
  {span with first := much, last := {span.last with stem := [k,a,p,.aa,l,a]}}

/-- The two different causes of variation may overlap. The list still
contains just one retained and one final contour. Bahu alone does not
give a choice when the head is outside the class of 29. -/
theorem measure_controls :
    run {span with last := {span.last with stem := [a,r,a,t,n,i]}} =
      [(.preserved,[high,none,none,none,none])] ∧
    run span = [(.preserved,[high,none,none,none,none]),(.final,[none,none,none,none,high])] ∧
    run vessel = [(.preserved,[none,high,none,none,none]),(.final,[none,none,none,none,high])] ∧
    run {span with first := much} = run vessel ∧
    run {vessel with last := {stem := [a,«ś»,v,a],tones := [high,none]}} =
      [(.final,[none,none,none,high])] := by decide

private def prince (stem : B163.Stem) : Word :=
  {stem, tones := [none,none,high], sup := 2, clan := .vrsni,
    warrior := true, consecratedLineage := true}

private def middlePrince := prince [c,ai,t,r,a,k,a]
private def trio : Input :=
  { first := prince [«ś»,v,.aa,ph,a,l,k,a], middle := [middlePrince],
    last := prince [r,o,dh,a,k,a], kind := .dvandva }

private def one : Word := {stem := [e,k,a], tones := [high,none], numeral := true}
private def eleven : Input :=
  {first := one, last := {stem := [d,a,«ś»,a], tones := [high,none], numeral := true},
    kind := .dvandva}

theorem series_controls :
    run trio = [(.preserved,[none,none,high,none,none,high,none,none,none])] ∧
    run {trio with middle := [{middlePrince with sup := 0}]} =
      [(.final,[none,none,none,none,none,none,none,none,high])] ∧
    run {trio with last := {trio.last with warrior := false}} =
      [(.final,[none,none,none,none,none,none,none,none,high])] ∧
    run eleven = [(.numerals,[high,none,none,none])] ∧
    run {eleven with first := {one with numeral := false}} =
      [(.final,[none,none,none,high])] ∧
    run {trio with middle := [one]} =
      [(.numerals,[none,none,none,high,none,none,none,none])] ∧
    run {trio with kind := .dependent} = [] := by constructor <;> decide

end Examples
end Panini.Whole.FirstToneChoice
