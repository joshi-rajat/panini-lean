import Panini.Certified.SecondaryQualities
import Panini.Certified.MeasuresOfTime
import Panini.Certified.TemporalScope
import Panini.Certified.EndingChanges
import Panini.Certified.VrddhiBases
import Panini.Certified.RootGrades

/-!
# From a governed nominal to the body of the taddhita

Two parts of 5.1 share ṭhañ and several competing suffixes. Starting
with a connected paraphrase, we retain the actual choice through luk,
replacement of the base in the sixty-night grain name, and the changes
to suffix-initial ṭh, ch and kh. The output gives the host and suffix
body separately in SLP1, before grade, host-final changes, junction,
accent and inflection. The lexical keys for selection are IAST. The
supplied SLP1 is the entire analyzed stem, including compound members.
We assume ordinary stem endings outside the two uṇādi is/us analyses.

For 38–44 and 50–51 we compare the defaults with the uncompounded
niṣkādi rule and the ordinary numeral grant. Apart from ṣaṣṭi in
niṣkādi, use simple cardinals with no significant ti, śat or vatu and
no other lexical exceptions, as with pañcan and saptan in B097. For
compounds we use the general luk of 28 outside its special exceptions.
Goods and their construal are supplied, including loads without an
overt bhāra. For 90–94 include both kinds of sixty-night input, Vedic
vatsara with any prefix history, and both kinds of brahmacarya. The
ordinary core time formations of 79–89 are treated in Whole.TimeUnit.

Readings and examples follow the local documentation in
`Certified.Exchange`, `Certified.MeasuresOfTime`, `Batch.B097` and
`Batch.B099`, especially the Kāśikā on 5.1 and Nyāsa on 90 and 94.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.90.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.51.htm
-/

namespace Panini.Whole.TradeMeasure
open Batch Certified
open SecondaryQualities.Defaults (carry exactThanj)

inductive Suffix where
  | thak | thanj | than | kan | yat | cha | kha | an | anj
  deriving DecidableEq

def Suffix.code : Suffix → B096.Affix
  | .thak => .thak | .thanj => .thanj | .than => .than
  | .kan => .kan false | .yat => .yat | .cha => .cha
  | .kha => .kha | .an => .an | .anj => .anj

def Suffix.name : Suffix → String
  | .thak => "ṭhak" | .thanj => "ṭhañ" | .than => "ṭhan"
  | .kan => "kan" | .yat => "yat" | .cha => "cha"
  | .kha => "kha" | .an => "aṇ" | .anj => "añ"

def alphabet : List Suffix := [.thak,.thanj,.than,.kan,.yat,.cha,.kha,.an,.anj]

theorem covered (s : Suffix) : s ∈ alphabet := by cases s <;> decide

theorem code_iff (a b : Suffix) : a.code = b.code ↔ a = b := by
  cases a <;> cases b <;> decide

def outer (n : Nat) := carry ⟨5,1,n,[],[.thanj]⟩

theorem outer_iff (n : Nat) : outer n = true ↔ 18 < n ∧ n < 115 := by
  simp [outer,exactThanj.iff_spec]

section Commerce
open Exchange

structure Support where
  key : String
  text : String
  source : B097.Vibhakti
  reading : Relation
  kind : B096.Class := .ordinary
  form : Form := .direct
  goods : Goods := .other
  naming : Bool := false

def useAt (x : Support) : Use :=
  match x.reading with
  | .acts _ => .transport
  | .known => .known
  | .lord => .ruler
  | _ => .cause

theorem inner (x : Support) : Arhiya (useAt x) := by
  rw [← inner_iff]
  unfold useAt
  cases x.reading <;> rfl

def stock (x : Support) (s : Suffix) : Lexical :=
  {base := x.key,form := x.form,use := useAt x,proposal := s.code,
   number := if x.kind = .numeral then some .other else none}

def prior (x : Support) : Suffix :=
  if licenses coins (stock x .thak) then .thak
  else if licenses numberMenu (stock x .kan) then .kan
  else if innerDefault (stock x .thak,x.kind) then .thak else .thanj

def Earlier (x : Support) (s : Suffix) :=
  (x.form = .direct ∧ Niska x.key ∧ s = .thak) ∨
  (¬ (x.form = .direct ∧ Niska x.key) ∧
   ((x.kind = .numeral ∧ s = .kan) ∨
    (x.kind = .ordinary ∧ s = .thak) ∨
    ((x.kind = .measure ∨ x.kind = .gopuccha) ∧ s = .thanj)))

theorem prior_iff (x : Support) (s : Suffix) : s = prior x ↔ Earlier x s := by
  classical
  have c : licenses coins (stock x .thak) = true ↔ x.form = .direct ∧ Niska x.key := by
    simp [exactCoins.iff_spec,Local,stock,inner,Suffix.code]
  have n : licenses numberMenu (stock x .kan) = true ↔ x.kind = .numeral := by
    by_cases h : x.kind = .numeral <;>
      simp [exactNumber.iff_spec,Local,stock,inner,Suffix.code,h]
  have d : innerDefault (stock x .thak,x.kind) = true ↔ x.kind = .ordinary := by
    cases k : x.kind <;> simp [exactInner.iff_spec,stock,inner,Suffix.code,k]
  by_cases e : x.form = .direct ∧ Niska x.key
  · simp [prior,c,e,Earlier,e.1,e.2]
  · simp only [prior,c,n,d,e,if_false,Earlier,← and_assoc (a := x.form = .direct)]
    cases x.kind <;> simp [e]

def trade (x : Support) (s : Suffix) : Trade :=
  {base := x.key,source := x.source,relation := x.reading,classOf := x.kind,form := x.form,
    prior := .given (prior x).code false,result := .visible s.code}

def Cause (x : Support) :=
  x.source = .gen ∧ (x.reading = .indicates .connection ∨ x.reading = .indicates .portent)

def Convey (x : Support) :=
  x.source = .acc ∧ (x.reading = .acts .take ∨ x.reading = .acts .carry ∨
    x.reading = .acts .bringAbout)

def Cargo (x : Support) : Prop :=
  match x.goods with
  | .compound w => x.key = "bhāra" ∧ CaneGroup w
  | .treatedAsLoad => CaneGroup x.key
  | .other => False

def inherited (x : Support) (s : Suffix) :=
  let q := trade x s
  run sign current q || loadRun (q,x.goods)

theorem inherited_iff (x : Support) (s : Suffix) :
    inherited x s = true ↔
    (Cause x ∨ (Convey x ∧ Named x.form ∧ Cargo x)) ∧ Earlier x s := by
  have g : Load (trade x s) x.goods ↔ Cargo x := by cases k : x.goods <;> simp [Cargo,k,Load,trade]
  simp only [inherited,Bool.or_eq_true,exactSign.iff_spec,exactLoad.iff_spec,g]
  simp [trade,Sign,Cause,Transport,Convey,Inherited,code_iff,prior_iff,and_assoc,or_and_right]

/-! Compare specific prescriptions against the entire inherited menu.
A candidate denied by the winning prescription cannot use the earlier
default as a second attempt. -/

def specific (x : Support) (s : Suffix) :=
  let q := trade x s
  signYat ⟨q,x.text⟩ ||
    run sign (named ["putra"] [.visible .cha,.visible .yat]) q ||
    run sign earth q || run ruler earth q || run known earth q ||
    run known (named ["loka","sarvaloka"] [.visible .thanj]) q ||
    run transport carrierMenu q

def Land (x : Support) (s : Suffix) :=
  Named x.form ∧ ((x.key = "sarvabhūmi" ∧ s = .an) ∨ (x.key = "pṛthivī" ∧ s = .anj))

def Specific (x : Support) (s : Suffix) :=
  (Cause x ∧ x.kind ≠ .numeral ∧ x.kind ≠ .measure ∧
    ¬ (Named x.form ∧ Horse x.key) ∧
    ((Named x.form ∧ x.key = "go") ∨ twoVowels x.text) ∧ s = .yat) ∨
  (Cause x ∧ Named x.form ∧ x.key = "putra" ∧ (s = .cha ∨ s = .yat)) ∨
  (Cause x ∧ Land x s) ∨
  (x.source = .gen ∧ x.reading = .lord ∧ Land x s) ∨
  (x.source = .loc ∧ x.reading = .known ∧ Land x s) ∨
  (x.source = .loc ∧ x.reading = .known ∧ Named x.form ∧
    (x.key = "loka" ∨ x.key = "sarvaloka") ∧ s = .thanj) ∨
  (Convey x ∧ Named x.form ∧
    ((x.key = "vasna" ∧ s = .than) ∨ (x.key = "dravya" ∧ s = .kan)))

theorem specific_iff (x : Support) (s : Suffix) : specific x s = true ↔ Specific x s := by
  simp only [specific,Bool.or_eq_true,exactTwoVowels.iff_spec,exactSon.iff_spec,
    exactEarth.iff_spec,exactRuler.iff_spec,exactFame.iff_spec,exactWorld.iff_spec,
    exactCapital.iff_spec,SignYat,Earth,Sign,Transport,trade,Trace.visible.injEq,
    Specific,Land,Cause,Convey,or_assoc]
  cases s <;> simp [Suffix.code]

def choose (x : Support) :=
  let winners := alphabet.filter (specific x)
  if winners.isEmpty then alphabet.filter (inherited x) else winners

def Selected (x : Support) (s : Suffix) :=
  Specific x s ∨ ((¬ ∃ r, Specific x r) ∧
    (Cause x ∨ (Convey x ∧ Named x.form ∧ Cargo x)) ∧ Earlier x s)

theorem choose_iff (x : Support) (s : Suffix) : s ∈ choose x ↔ Selected x s := by
  have hit (a : Suffix) : a ∈ alphabet.filter (specific x) ↔ Specific x a := by
    simp [covered,specific_iff]
  have none : (alphabet.filter (specific x)).isEmpty = true ↔ ¬ ∃ r, Specific x r := by
    simp [← hit]
  by_cases h : ∃ r, Specific x r
  · simp [choose,none,h,hit,Selected]
  · have u : ¬ Specific x s := fun z => h ⟨s,z⟩
    simp [choose,none,h,u,Selected,covered,inherited_iff]

def lose (x : Support) (s : Suffix) :=
  processLoss (fun q => q.form.eligible) false
    ⟨x.form,x.key,useAt x,s.name,.luk s.name,x.naming⟩

def Silent (x : Support) := x.naming = false ∧ Compound x.form

theorem lose_iff (x : Support) (s : Suffix) : lose x s = true ↔ Silent x := by
  simp [lose,exactLoss.iff_spec,LossScope,inner,Silent]

end Commerce

section Periods
open MeasuresOfTime.Time

structure Period where
  head : Head
  text : String
  source : B099.Vibhakti
  reading : Sense
  temporal : Bool := true
  origin : Origin := .direct
  vedic : Bool := false

def directed (x : Period) (n : Nat) :=
  CompoundGender.check TemporalScope.temporal ⟨⟨n,.ordinary,x.temporal⟩,.needTime true⟩

theorem directed_iff (x : Period) (n : Nat) (h : 90 ≤ n) (k : n ≤ 94) :
    directed x n = true ↔ x.temporal = true := by
  have m : n ∈ List.range' 79 16 := by rw [List.mem_range'_1]; omega
  simp [directed,TemporalScope.exactTime.iff_spec,TemporalScope.Temporal,m]

def ask (x : Period) (n : Nat) (a : B099.Plan) : Query :=
  ⟨x.head,x.source,x.reading,a,directed x n,x.origin,x.vedic⟩

def season (x : Period) (s : Suffix) :=
  (s == .kan && cropRun (ask x 90 (.numeralOnly 60 .kan))) ||
  (s == .cha && offer vedicYears ⟨.cha,[]⟩ (ask x 91 (.overt .cha))) ||
  (s == .kha && offer vedicPair ⟨.kha,[.cha]⟩ (ask x 92 (.overt .kha))) ||
  (s == .thanj &&
    ((outer 93 && taskRun (ask x 93 (.overt .thanj))) ||
     (outer 94 && vowRun (ask x 94 (.overt .thanj)))))

def Grain (x : Period) :=
  x.head = .ratri ∧ (x.origin = .dvigu "ṣaṣṭi" ∨ x.origin = .numeral "ṣaṣṭi") ∧
  x.source = .instr ∧ x.reading = .ripens .traditionalVariety

def YearUse (x : Period) :=
  x.vedic = true ∧
    ((x.source = .instr ∧ x.reading = .core .accomplished) ∨
     (x.source = .acc ∧ ∃ t, x.reading = .core (.during t)))

def TaskOrVow (x : Period) :=
  (x.source = .instr ∧ ∃ t, x.reading = .task t) ∨
  (x.source = .acc ∧ x.reading = .brahmacarya .student .gen true) ∨
  (x.source = .nom ∧ ∃ b, x.reading = .brahmacarya .vow .gen b)

def Seasonal (x : Period) (s : Suffix) :=
  x.temporal = true ∧
  ((s = .kan ∧ Grain x) ∨
   (s = .cha ∧ YearUse x ∧ ∃ p, x.head = .vatsara p) ∨
   (s = .kha ∧ YearUse x ∧
     (x.head = .vatsara (some "sam") ∨ x.head = .vatsara (some "pari"))) ∨
   (s = .thanj ∧ TaskOrVow x))

private theorem during_iff (s : Sense) :
    (s = .core (.during .commissioned) ∨ s = .core (.during .hired) ∨
      (∃ a b, s = .core (.during (.elapsed a b))) ∨ s = .core (.during .future)) ↔
    ∃ t, s = .core (.during t) := by
  constructor
  · rintro (rfl | rfl | ⟨_,_,rfl⟩ | rfl) <;> exact ⟨_,rfl⟩
  · rintro ⟨t,rfl⟩
    cases t <;> simp

private theorem task_iff (s : Sense) :
    (s = .task .conquerable ∨ s = .task .obtainable ∨
      s = .task .toBeDone ∨ s = .task .easy) ↔ ∃ t, s = .task t := by
  constructor
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_,rfl⟩
  · rintro ⟨t,rfl⟩
    cases t <;> simp

-- connects: Panini.Certified.TemporalScope | Panini.Certified.MeasuresOfTime | season_iff | Analyzed time sense is required through both brahmacarya paraphrases and the loss of the night member in the grain name.
theorem season_iff (x : Period) (s : Suffix) : season x s = true ↔ Seasonal x s := by
  simp only [season,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,outer_iff,
    exactGrain.iff_spec,exactVedicYear.iff_spec,exactVedicPair.iff_spec,
    exactTask.iff_spec,exactVow.iff_spec,Vow,Core,Complete,Duration,ask,
    directed_iff x 90 (by decide) (by decide),directed_iff x 91 (by decide) (by decide),
    directed_iff x 92 (by decide) (by decide),directed_iff x 93 (by decide) (by decide),
    directed_iff x 94 (by decide) (by decide),during_iff,task_iff]
  cases s <;> simp [Seasonal,Grain,YearUse,TaskOrVow,and_assoc,and_left_comm,and_comm,
    and_or_left,or_and_right]

def periodChoices (x : Period) := alphabet.filter (season x)

theorem period_iff (x : Period) (s : Suffix) : s ∈ periodChoices x ↔ Seasonal x s := by
  simp [periodChoices,covered,season_iff]

end Periods

/-! ## Sound changes shared across the two sets of constructions

The remaining body is supplied by the identity of the selected
suffix. Ṭhak, ṭhañ and ṭhan expose the same consonant. Check its
exception against the predeletion host. -/

def body : Suffix → List Char
  | .thak | .thanj | .than => ['W','a']
  | .cha => ['C','a']
  | .kha => ['K','a']
  | .kan => ['k','a']
  | .yat => ['y','a']
  | .an | .anj => ['a']

def velar (t : String) (s : Suffix) :=
  RootGrades.thaRun ⟨.other (t.data.getLast?.getD ' '),body s,['k','a']⟩

def normal (s : Suffix) := VrddhiBases.thaRun ⟨.affix,body s,['i','k','a']⟩

def expands (s : Suffix) (c : Char) :=
  EndingChanges.initialRun ⟨.otherAffix,body s,[],['I',c,'a']⟩

def audible (t : String) (s : Suffix) : String :=
  if velar t s then "ka"
  else if normal s then "ika"
  else if expands s 'y' then "Iya"
  else if expands s 'n' then "Ina"
  else String.mk (body s)

def KEnd (t : String) : Prop :=
  t.data.getLast? = some 'u' ∨ t.data.getLast? = some 'U' ∨
  t.data.getLast? = some 'f' ∨ t.data.getLast? = some 'F' ∨
  t.data.getLast? = some 'x' ∨ t.data.getLast? = some 't' ∨ t.data.getLast? = some 'X'

def Tha (s : Suffix) := s = .thak ∨ s = .thanj ∨ s = .than

theorem velar_iff (t : String) (s : Suffix) : velar t s = true ↔ KEnd t ∧ Tha s := by
  rw [velar,RootGrades.exactTha.iff_spec]
  cases h : t.data.getLast? with
  | none => simp [RootGrades.SubstituteK,KEnd,h]
  | some c => cases s <;> simp [RootGrades.SubstituteK,KEnd,h,Tha,body]

theorem normal_iff (s : Suffix) : normal s = true ↔ Tha s := by
  rw [normal,VrddhiBases.exactTha.iff_spec]
  cases s <;> simp [VrddhiBases.ThaReplacement,Tha,body]

theorem expands_iff (s : Suffix) :
    (expands s 'y' = true ↔ s = .cha) ∧ (expands s 'n' = true ↔ s = .kha) := by
  simp only [expands,EndingChanges.exactInitial.iff_spec]
  cases s <;> simp [EndingChanges.InitialChange,body,exists_or]

def Exponent (t : String) (s : Suffix) (w : String) :=
  (Tha s ∧ ((KEnd t ∧ w = "ka") ∨ (¬ KEnd t ∧ w = "ika"))) ∨
  (s = .cha ∧ w = "Iya") ∨ (s = .kha ∧ w = "Ina") ∨
  (s = .kan ∧ w = "ka") ∨ (s = .yat ∧ w = "ya") ∨
  ((s = .an ∨ s = .anj) ∧ w = "a")

-- connects: Panini.Certified.RootGrades | Panini.Certified.VrddhiBases | audible_iff | The ending of the actual host displaces ik by k only on the three ṭh suffixes.
theorem audible_iff (t : String) (s : Suffix) (w : String) :
    w = audible t s ↔ Exponent t s w := by
  classical
  simp only [audible,velar_iff,normal_iff,(expands_iff s).1,(expands_iff s).2]
  cases s <;> by_cases h : KEnd t <;> simp [h,Tha,Exponent,body] <;> rfl

inductive Request where
  | commerce (x : Support)
  | period (x : Period)

def choices : Request → List Suffix
  | .commerce x => choose x
  | .period x => periodChoices x

def retained : Request → Suffix → String
  | .commerce x,_ => x.text
  | .period x,s => if s = .kan then "zazwi" else x.text

def deleted : Request → Suffix → Bool
  | .commerce x,s => lose x s
  | .period _,_ => false

def run (r : Request) : List (Suffix × String × String) :=
  (choices r).map fun s =>
    let t := retained r s
    (s,t,if deleted r s then "" else audible t s)

def Analysis : Request → Suffix → String → String → Prop
  | .commerce x,s,t,w => Selected x s ∧ t = x.text ∧
      ((Silent x ∧ w = "") ∨ (¬ Silent x ∧ Exponent t s w))
  | .period x,s,t,w => Seasonal x s ∧
      ((Grain x ∧ t = "zazwi") ∨ (¬ Grain x ∧ t = x.text)) ∧ Exponent t s w

private theorem grain_iff (x : Period) (s : Suffix) (ok : Seasonal x s) :
    Grain x ↔ s = .kan := by
  rcases ok.2 with ⟨rfl,g⟩ | ⟨rfl,y,_⟩ | ⟨rfl,y,_⟩ | ⟨rfl,t⟩
  · exact iff_of_true g rfl
  · have k := y.2
    simp only [Grain]
    rcases k with ⟨_,e⟩ | ⟨_,_,e⟩ <;> simp [e]
  · have k := y.2
    simp only [Grain]
    rcases k with ⟨_,e⟩ | ⟨_,_,e⟩ <;> simp [e]
  · rcases t with ⟨_,_,e⟩ | ⟨_,e⟩ | ⟨_,_,e⟩ <;> simp [Grain,e]

-- connects: Panini.Certified.Exchange | Panini.Certified.RootGrades | sound_complete | Resolve competing grants and numeral-compound luk before testing whether a surviving ṭh gets its short k replacement.
-- connects: Panini.Certified.MeasuresOfTime | Panini.Certified.EndingChanges | sound_complete | The temporal grant exposes ch or kh on Vedic vatsara while the crop grant removes the night member and exposes neither.
theorem sound_complete (r : Request) (s : Suffix) (t w : String) :
    (s,t,w) ∈ run r ↔ Analysis r s t w := by
  classical
  simp only [run,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,k,rfl,rfl,rfl⟩
    cases r with
    | commerce x =>
      refine ⟨(choose_iff ..).mp k,rfl,?_⟩
      by_cases d : Silent x <;> simp [deleted,lose_iff,d,← audible_iff]
    | period x =>
      have ok := (period_iff ..).mp k
      refine ⟨ok,?_,(audible_iff ..).mp rfl⟩
      by_cases g : Grain x <;> simp [retained,← grain_iff x _ ok,g]
  · cases r with
    | commerce x =>
      rintro ⟨k,rfl,step⟩
      refine ⟨_,(choose_iff ..).mpr k,rfl,rfl,?_⟩
      rcases step with ⟨d,rfl⟩ | ⟨d,e⟩
      · simp [deleted,lose_iff,d]
      · simp [deleted,lose_iff,d,retained,← (audible_iff ..).mpr e]
    | period x =>
      rintro ⟨k,host,e⟩
      have b : retained (.period x) s = t := by
        rcases host with ⟨g,rfl⟩ | ⟨g,rfl⟩ <;> simp [retained,← grain_iff x _ k,g]
      refine ⟨_,(period_iff ..).mpr k,rfl,b,?_⟩
      simp [deleted,b,← (audible_iff ..).mpr e]

/-- A zero body has an identifiable cause. No temporal derivative and
no failed affix selection can be confused with an elided suffix. -/
theorem silent_iff (r : Request) (s : Suffix) (t : String) :
    (s,t,"") ∈ run r ↔
      ∃ x, r = .commerce x ∧ Selected x s ∧ t = x.text ∧ Silent x := by
  have n : ¬ Exponent t s "" := by simp [Exponent]
  rw [sound_complete]
  cases r <;> simp [Analysis,n]

/-- In this temporal comparison, an audible ka together with the
retained sixty recovers the actual grain reading. A competing ṭhañ
may also give ka after uk or t, but cannot leave this same host. -/
theorem grain_inverse (x : Period) :
    (∃ s, (s,"zazwi","ka") ∈ run (.period x)) ↔ x.temporal = true ∧ Grain x := by
  have n : ¬ KEnd "zazwi" := by unfold KEnd; decide
  constructor
  · rintro ⟨s,k⟩
    obtain ⟨h,_,e⟩ := (sound_complete ..).mp k
    refine ⟨h.1,(grain_iff _ _ h).mpr ?_⟩
    simpa [Exponent,n] using e
  · rintro ⟨h,g⟩
    exact ⟨.kan,(sound_complete ..).mpr
      ⟨⟨h,.inl ⟨rfl,g⟩⟩,.inl ⟨g,rfl⟩,by simp [Exponent]⟩⟩

/-! ## Positive, negative and overlapping readings

The examples follow the contrasts in B097, B099 and the individual
certificates. Each pair of strings is a host and its suffix body. -/

private def sign (w t : String) (k : B096.Class := .ordinary) : Support :=
  {key := w,text := t,source := .gen,reading := .indicates .portent,kind := k}

example :
    run (.commerce (sign "putra" "putra")) = [(.yat,"putra","ya"),(.cha,"putra","Iya")] ∧
    run (.commerce (sign "dhana" "Dana")) = [(.yat,"Dana","ya")] ∧
    run (.commerce (sign "aśva" "aSva")) = [(.thak,"aSva","ika")] ∧
    run (.commerce (sign "vasu" "vasu")) = [(.thak,"vasu","ka")] ∧
    run (.commerce (sign "pañcan" "paYcan" .numeral)) = [(.kan,"paYcan","ka")] ∧
    run (.commerce (sign "prastha" "prasTa" .measure)) = [(.thanj,"prasTa","ika")] ∧
    run (.commerce {sign "dhana" "Dana" with reading := .indicates .other}) = [] := by decide

private def land (r : Exchange.Relation) (c : B097.Vibhakti) : Support :=
  {sign "pṛthivī" "pfTivI" with source := c,reading := r}

example :
    run (.commerce (sign "sarvabhūmi" "sarvaBUmi")) = [(.an,"sarvaBUmi","a")] ∧
    run (.commerce (land .lord .gen)) = [(.anj,"pfTivI","a")] ∧
    run (.commerce (land .known .loc)) = [(.anj,"pfTivI","a")] ∧
    run (.commerce (land .known .gen)) = [] ∧
    run (.commerce {sign "loka" "loka" with source := .loc,reading := .known}) =
      [(.thanj,"loka","ika")] := by decide

private def cargo (w t : String) (g : Exchange.Goods := .other) : Support :=
  {key := w,text := t,source := .acc,reading := .acts .carry,goods := g}

example :
    run (.commerce (cargo "bhāra" "vaMSaBAra" (.compound "vaṃśa"))) =
      [(.thak,"vaMSaBAra","ika")] ∧
    run (.commerce (cargo "ikṣu" "ikzu" .treatedAsLoad)) = [(.thak,"ikzu","ka")] ∧
    run (.commerce (cargo "ikṣu" "ikzu")) = [] ∧
    run (.commerce (cargo "vasna" "vasna")) = [(.than,"vasna","ika")] ∧
    run (.commerce (cargo "dravya" "dravya")) = [(.kan,"dravya","ka")] := by decide

private def counted : Support :=
  {sign "prastha" "dviprasTa" .measure with form := .dvigu "dvi"}

example :
    run (.commerce counted) = [(.thanj,"dviprasTa","")] ∧
    run (.commerce {counted with naming := true}) = [(.thanj,"dviprasTa","ika")] := by decide

private def nights : Period :=
  {head := .ratri,text := "zazwirAtra",source := .instr,
   reading := .ripens .traditionalVariety,origin := .numeral "ṣaṣṭi"}

example :
    run (.period nights) = [(.kan,"zazwi","ka")] ∧
    run (.period {nights with reading := .ripens .mudga}) = [] ∧
    run (.period {nights with reading := .task .easy}) = [(.thanj,"zazwirAtra","ika")] ∧
    run (.commerce (sign "ṣaṣṭi" "zazwi" .numeral)) = [(.thak,"zazwi","ika")] := by decide

private def year : Period :=
  {head := .vatsara (some "pari"),text := "parivatsara",source := .acc,
   reading := .core (.during .future),vedic := true}

example :
    run (.period year) = [(.cha,"parivatsara","Iya"),(.kha,"parivatsara","Ina")] ∧
    run (.period {year with head := .vatsara (some "id"),text := "idvatsara"}) =
      [(.cha,"idvatsara","Iya")] ∧
    run (.period {year with temporal := false}) = [] ∧
    run (.period {year with source := .instr}) = [] := by decide

private def student : Period :=
  {head := .masa,text := "mAsa",source := .acc,reading := .brahmacarya .student .gen true}

example :
    run (.period student) = [(.thanj,"mAsa","ika")] ∧
    run (.period {student with reading := .brahmacarya .student .gen false}) = [] ∧
    run (.period {student with reading := .brahmacarya .vow .gen false,source := .nom}) =
      [(.thanj,"mAsa","ika")] ∧
    run (.period {student with reading := .task .obtainable}) = [] := by decide

end Panini.Whole.TradeMeasure
