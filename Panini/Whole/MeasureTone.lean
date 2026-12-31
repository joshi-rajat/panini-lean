import Panini.Whole.GenitiveJoin
import Panini.Whole.FirstTone
import Panini.Certified.CaseCompounds
import Panini.Certified.RecurringActs
import Panini.Certified.RootFormation
import Panini.Derivation.WordAccent
import Panini.Batch.B008

/-!
# A standard of depth, a salt ration and a commendation (6.2.4)

Kāśikā and Nyāsa at 6.2.4 call the examples genitive compounds and
explain both left accents. The amount can be delimited by a ration,
even though a ration is not an extension in space. Contrast the two
parama counterexamples. FirstTone excludes 6.2.4–14, AgentTone uses
the genitive for titles with a supplied pitch, and GodsTone investigates
different grounds. Here the two retained peaks come from the *inner*
derivation. The competition ends in a pitch attached to each actual
vowel of the compound stem.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.184.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.60.htm
  (Kāśikā's internal number 2.1.61, sat–mahat–parama)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.223.htm

Assume interpreted referents, dependencies, ordinary loss of internal
suP and the cited stem allomorphs. The ar- of ṛ and the uṇādi kvan
analysis of aśva are lexical premises. We test the instrumental
derivative of ṛ under the present heading of the local certificate.
The parama reading is restricted to praise, with the incoming example
tier of FirstAccent.exactQuantity. The second member's old tier is
discarded on *both* paths and represented by empty marks of the right
width. No case assignment, free paraphrase, ordinary genitives outside
the two quantity readings, other accent grounds, external inflection
or dependent pitches. The negative examples reject only these paths.
-/

namespace Panini.Whole.MeasureTone
open Batch Certified
open FirstAccent (Contour high)
open Derivation.WordAccent (Reading width erase aligned contour attach)
open Integration.Nasal (spell)
open Grammar.Phonemes (slp)

inductive Origin where
  | motion (time : RecurringActs.Time) (role : B043.Role)
  | horse
  | parama
  deriving DecidableEq

inductive Head where
  | depth | salt
  deriving DecidableEq

def leftStem : Origin → B163.Stem
  | .motion .. => [.listed .a,.listed .r,.listed .i,.listed .t,.listed .r,.listed .a]
  | .horse => [.listed .a,.listed .«ś»,.listed .v,.listed .a]
  | .parama => [.listed .p,.listed .a,.listed .r,.listed .a,.listed .m,.listed .a]

def rightStem : Head → B163.Stem
  | .depth => [.listed .g,.aa,.listed .dh,.listed .a]
  | .salt => [.listed .l,.listed .a,.listed .v,.listed .a,.listed .«ṇ»,.listed .a]

/- The i of itra belongs to the affix. Recover its high from the actual
marked suffix, leaving one low nucleus in lexical ar-. -/
def itra : RootFormation.Accent :=
  ⟨[.vowel 'i',.consonant 't',.consonant 'r',.vowel 'a'],false,false⟩

def krt (t : RecurringActs.Time) (r : B043.Role) :=
  let letters := itra.sounds.map fun
    | .vowel c | .consonant c => c
  RecurringActs.attach {root := "ṛ", time := t, meaning := r} (String.mk letters)

def grant : Origin → Bool
  | .motion t r => RecurringActs.tools (krt t r)
  | _ => true

def Lexical : Origin → Prop
  | .motion t r => t = .present ∧ r = .instrument
  | _ => True

theorem grant_iff (o : Origin) : grant o = true ↔ Lexical o := by
  cases o with
  | motion t r =>
    have takes : RecurringActs.Takes (krt t r) "itra" :=
      ⟨_,rfl,(RecurringActs.formation_iff ..).mpr rfl⟩
    rw [grant,RecurringActs.exactTools.iff_spec,RecurringActs.ToolsSpec]
    exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,.inl rfl,takes⟩⟩
  | _ => simp [grant,Lexical]

def tier (xs : List B032.Marked) : Contour :=
  xs.filterMap fun
    | (.consonant _,_) => none
    | (.vowel _,a) => some (if a == some .udatta then high else none)

def kvan := B008.analyse (.affix false false)
  [.c (.stop .velar .voiceless),.c .v,B008.oral .a,.c (.stop .dental .nasal)]

def horseProbe : AccentBases.Ask :=
  let marks := kvan.filterMap fun
    | .marker (.c (.stop .dental .nasal)) => some 'n'
    | _ => none
  ⟨{base := "aS", ending := "va", markers := marks,
      elided := (kvan.flatMap B008.Piece.overt).isEmpty},B132.acute 0 1⟩

def incoming : Origin → Contour
  | .motion .. => none :: tier ((RootFormation.marked .udatta itra).headD [])
  | .horse =>
    if AccentBases.nasal horseProbe then
      horseProbe.out.map (fun a => if a == .udatta then high else none)
    else [none,high]
  | .parama => [none,none,high]

/-- Independently reported locations of the incoming accents. -/
def lexicalPitch : Origin → Contour
  | .motion .. => [none,high,none]
  | .horse => [high,none]
  | .parama => [none,none,high]

-- connects: Panini.Certified.RootFormation | Panini.Certified.AccentBases | pitch_source | The first vowel of itra is medial in aritra, while the retained va of kvan leaves its n marker available to move the peak to the beginning of aśva.
theorem pitch_source (o : Origin) : incoming o = lexicalPitch o := by
  cases o with
  | motion t r =>
    let result : List B032.Marked :=
      [(.vowel 'i',some .udatta),(.consonant 't',none),(.consonant 'r',none),(.vowel 'a',none)]
    have ok : RootFormation.acuteReading ⟨itra,result⟩ := .inr ⟨[],'i',_,rfl,rfl⟩
    have found := (RootFormation.exactAcute.iff_spec _).mpr ok
    rw [RootFormation.run_iff] at found
    have singleton : RootFormation.marked .udatta itra = [result] := by
      simp only [RootFormation.marked,List.mem_singleton] at found ⊢
      rw [found]
    rw [incoming,singleton]
    rfl
  | horse =>
    have effective : AccentBases.nasal horseProbe = true := by
      rw [AccentBases.exactNasals.iff_spec]
      exact ⟨rfl,.inr (by change 'n' ∈ ['n']; simp),by decide,rfl⟩
    rw [incoming,if_pos effective]
    rfl
  | parama => rfl

/- The graph distinguishes token identity, denoted object, semantic
unit and ground of attribution. A span is defined by the given length
standard, a portion by the allotment to a particular recipient. -/
structure Token where
  id : Nat
  sup : B018.Sup
  ref : Nat
  ground : Nat
  group : Nat := 0

inductive Fact where
  | span (depth ruler : Nat)
  | ration (salt recipient : Nat)
  deriving DecidableEq

structure Input where
  origin : Origin
  head : Head
  x : Token
  y : Token
  links : List (Nat × Nat) := []
  facts : List Fact := []
  commendation : List Nat := []

def standard (i : Input) :=
  match i.origin,i.head with
  | .motion ..,.depth => i.facts.contains (.span i.y.ref i.x.ref)
  | .horse,.salt => i.facts.contains (.ration i.y.ref i.x.ref)
  | _,_ => false

def Delimits (i : Input) :=
  ((∃ t r, i.origin = .motion t r) ∧ i.head = .depth ∧
    .span i.y.ref i.x.ref ∈ i.facts) ∨
  (i.origin = .horse ∧ i.head = .salt ∧ .ration i.y.ref i.x.ref ∈ i.facts)

theorem standard_iff (i : Input) : standard i = true ↔ Delimits i := by
  cases h : i.origin <;> cases e : i.head <;> simp [standard,Delimits,h,e]

def genitive (i : Input) : CompoundLimits.Gen :=
  let x : Coordination.Word := ⟨i.x.id,spell (leftStem i.origin),
    if B018.caseAt i.x.sup == 5 then some .gen else none⟩
  let y : Coordination.Word := ⟨i.y.id,spell (rightStem i.head),
    if B018.caseAt i.y.sup == 0 then some .nom else none⟩
  {pair := ⟨x,y,i.links⟩,dependentRef := i.x.ref, headRef := i.y.ref}

def measures (i : Input) :=
  grant i.origin && standard i &&
    (GenitiveJoin.plans (genitive i)).contains (GenitiveJoin.joined (genitive i))

def Measured (i : Input) :=
  Lexical i.origin ∧ Delimits i ∧ B018.caseAt i.x.sup = 5 ∧ B018.caseAt i.y.sup = 0 ∧
  i.x.id ≠ i.y.id ∧ i.y.ref ≠ i.x.ref ∧
  ((i.x.id,i.y.id) ∈ i.links ∨ (i.y.id,i.x.id) ∈ i.links)

-- connects: Panini.Certified.RecurringActs | Panini.Whole.GenitiveJoin | measures_iff | The ṛ instrument must first admit itra, and even a matching standard cannot enter this path with a coreferential genitive.
theorem measures_iff (i : Input) : measures i = true ↔ Measured i := by
  simp only [measures,Bool.and_eq_true,grant_iff,standard_iff,
    List.contains_iff_mem,GenitiveJoin.join_iff]
  by_cases hx : B018.caseAt i.x.sup = 5 <;> by_cases hy : B018.caseAt i.y.sup = 0 <;>
    simp [genitive,CompoundLimits.Source,Coordination.Supported,
      GenitiveJoin.Barred,CompoundLimits.Restricted,GenitiveJoin.Present,
      GenitiveJoin.Place,GenitiveJoin.Withheld,Measured,hx,hy,and_assoc,and_left_comm,and_comm]

def praiseQuery (i : Input) : CaseCompounds.Query :=
  {left :=
      {key := spell (leftStem i.origin),unitId := i.x.group,vibhakti := .nom,
       object := i.x.ref,ground := i.x.ground,
       senses := i.commendation.map CaseCompounds.Sense.praise}
   right :=
      {key := spell (rightStem i.head),unitId := i.y.group,vibhakti := .nom,
       object := i.y.ref,ground := i.y.ground}
   result := .tatpurusa .left .right}

def praises (i : Input) :=
  i.x.id != i.y.id && B018.caseAt i.x.sup == 0 && B018.caseAt i.y.sup == 0 &&
    CaseCompounds.run .shared CaseCompounds.praiseFirst (praiseQuery i)

def Praised (i : Input) :=
  i.x.id ≠ i.y.id ∧ B018.caseAt i.x.sup = 0 ∧ B018.caseAt i.y.sup = 0 ∧
  i.x.group = i.y.group ∧ i.y.ref = i.x.ref ∧ i.x.ground ≠ i.y.ground ∧
  i.origin = .parama ∧ i.y.ground ∈ i.commendation

private theorem praiseSlots (x y : CaseCompounds.Member) :
    CaseCompounds.Licenses .shared CaseCompounds.PraiseFirst
        ⟨x,y,{},.tatpurusa .left .right⟩ ↔
      x.unitId = y.unitId ∧ CaseCompounds.InFrame .shared x y ∧
        CaseCompounds.PraiseFirst {} x y := by
  constructor
  · rintro ⟨a,b,_,u,f,p,h|⟨h,_⟩⟩
    · cases h
      exact ⟨u,f,p⟩
    · contradiction
  · rintro ⟨u,f,p⟩
    exact ⟨.left,.right,by decide,u,f,p,.inl rfl⟩

theorem praises_iff (i : Input) : praises i = true ↔ Praised i := by
  have allowed : (spell (leftStem i.origin) = "sat" ∨
      spell (leftStem i.origin) = "mahat" ∨ spell (leftStem i.origin) = "parama" ∨
      spell (leftStem i.origin) = "uttama" ∨ spell (leftStem i.origin) = "utkṛṣṭa") ↔
      i.origin = .parama := by
    cases i.origin <;> simp only [leftStem,reduceCtorEq] <;> decide
  rw [praises,Bool.and_eq_true,CaseCompounds.exactPraiseFirst.iff_spec,praiseQuery,praiseSlots]
  simp [CaseCompounds.PraiseFirst,CaseCompounds.Named,CaseCompounds.InFrame,
    CaseCompounds.Praises,CaseCompounds.NonClass,Praised,allowed,
    and_assoc,and_left_comm,and_comm]

theorem exclusive (i : Input) (h : Measured i) : ¬ Praised i := by
  intro e
  exact h.2.2.2.2.2.1 e.2.2.2.2.1

/-! The output of formation carries both occurrences and the selected
reading. It is the sole source of the measure sense at the accent step. -/

def members (i : Input) (p : Contour) : FirstTone.Input :=
  { a := {id := i.x.id, stem := leftStem i.origin, sup := i.x.sup,
          tones := p, ref := i.x.ref, unitId := i.x.group, ground := i.x.ground}
    b := {id := i.y.id, stem := rightStem i.head, sup := i.y.sup,
          tones := List.replicate (width (rightStem i.head)) none,
          ref := i.y.ref, unitId := i.y.group, ground := i.y.ground}
    dependencies := i.links }

abbrev Site := Bool × FirstTone.Input

def prepare (i : Input) : List (Unit × Site) :=
  let p := members i (incoming i.origin)
  if measures i then [((),true,p)]
  else if praises i then [((),false,p)]
  else []

def Built (i : Input) (s : Site) :=
  (if s.1 then Measured i else Praised i) ∧ s.2 = members i (lexicalPitch i.origin)

def Domain (i : Input) := Measured i ∨ Praised i

-- connects: Panini.Whole.GenitiveJoin | Panini.Certified.CaseCompounds | prepare_iff | Genitive and commendatory apposition require opposite reference relations and produce different accent environments.
theorem prepare_iff (i : Input) (s : Site) : ((),s) ∈ prepare i ↔ Built i s := by
  obtain ⟨b,p⟩ := s
  by_cases h : Measured i
  · cases b <;> simp [prepare,pitch_source,measures_iff,Built,h,exclusive i h]
  · cases b <;> by_cases hp : Praised i <;>
      simp [prepare,pitch_source,measures_iff,praises_iff,Built,h,hp]

def formation : Pass Input Unit Site where
  accepts := Domain
  allows i _ := Built i
  run := prepare
  checked := by intro i u s; cases u; exact prepare_iff i s
  progress := by
    intro i
    constructor
    · rintro (h|h)
      · exact ⟨(),(true,_),h,rfl⟩
      · exact ⟨(),(false,_),h,rfl⟩
    · rintro ⟨_,⟨b,p⟩,h,_⟩
      cases b
      · exact .inr h
      · exact .inl h

/-! Resolve the final default on the same phones, then recover the
accented reading with WordAccent's strict one-mark-per-vowel check. -/

def request (s : Site) : FirstAccent.Query :=
  ⟨{first := s.2.a.key,second := s.2.b.key,
    kind := if s.1 then .dependent else .apposition,
    sourceCase := if s.1 then .genitive else .nominative,
    senses := if s.1 then [.measure] else []},
    s.2.a.tones,s.2.b.count,FirstTone.saved s.2⟩

def keep (s : Site) := FirstAccent.run FirstAccent.quantity .retain (request s)

def Retain (s : Site) :=
  s.1 = true ∧ (s.2.b.key = "gādha" ∨ s.2.b.key = "lavaṇa") ∧
  ∃ t, some t ∈ s.2.a.tones

theorem keep_iff (s : Site) : keep s = true ↔ Retain s := by
  rcases s with ⟨b,p⟩
  rw [keep,FirstAccent.exactQuantity.iff_spec]
  cases b <;> simp [FirstAccent.Quantity,FirstAccent.Tat,request,Retain,
    FirstAccent.Event,FirstAccent.Realizes,FirstTone.saved_iff]

def body (p : FirstTone.Input) := p.a.stem ++ p.b.stem

def check (p : FirstTone.Input) :=
  FirstTone.aligned p.a && FirstTone.aligned p.b &&
    AccentRemainders.compound (FirstTone.general p (FirstTone.normal p))

theorem check_iff (p : FirstTone.Input) : check p = true ↔ FirstTone.Ready p := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,FirstTone.aligned_iff,FirstTone.aligned_iff]
  exact ⟨And.left,fun h => ⟨h,(FirstTone.general_iff p h _).mpr
    ((FirstTone.last_iff p h _).mpr rfl)⟩⟩

def selected (s : Site) :=
  (if keep s then FirstTone.saved s.2 else FirstTone.normal s.2).map FirstTone.encode

def Inherited (p : FirstTone.Input) (ts : B132.Pattern) :=
  ts = p.a.tones.map FirstTone.encode ++ B132.lows (width p.b.stem)

def Final (p : FirstTone.Input) (ts : B132.Pattern) :=
  ts = B132.acute (width (body p) - 1) 0

def Scored (s : Site) (ts : B132.Pattern) :=
  (Retain s ∧ Inherited s.2 ts) ∨ (¬ Retain s ∧ Final s.2 ts)

theorem selected_iff (s : Site) (ts : B132.Pattern) :
    ts = selected s ↔ Scored s ts := by
  by_cases e : Retain s <;>
    simp [selected,keep_iff,Scored,e,Final,Inherited,FirstTone.normal,FirstTone.saved,
      FirstTone.Member.count,FirstTone.total,body,Derivation.WordAccent.nuclei_count,
      List.map_replicate,FirstTone.encode,high,B132.acute,B132.lows]

theorem fits (s : Site) (h : FirstTone.Ready s.2) :
    (selected s).length = width (body s.2) := by
  have a := h.1.2.1
  have b := h.2.1
  have eq : FirstTone.total s.2 = width (body s.2) :=
    Derivation.WordAccent.nuclei_count _
  rw [← eq,FirstTone.total_count]
  unfold selected
  split <;> simp only [FirstTone.saved,FirstTone.normal,List.length_map,List.length_append,
    List.length_replicate,List.length_cons,List.length_nil,FirstTone.total_count] <;> omega

def render (s : Site) : List (Unit × Reading) :=
  if check s.2 then ((attach (body s.2) (selected s)).toList.map (fun w => ((),w)))
  else []

def Spoken (s : Site) (w : Reading) :=
  FirstTone.Ready s.2 ∧ erase w = body s.2 ∧ aligned w ∧ Scored s (contour w)

-- connects: Panini.Certified.FirstAccent | Panini.Derivation.WordAccent | render_iff | A qualified 6.2.4 proposal displaces the tested compound final high and reaches exactly the corresponding overt vowels.
theorem render_iff (s : Site) (w : Reading) : ((),w) ∈ render s ↔ Spoken s w := by
  by_cases h : FirstTone.Ready s.2
  · simp [render,check_iff,h,Spoken,Derivation.WordAccent.attach_iff,selected_iff,
      and_assoc,and_left_comm,and_comm]
  · simp [render,check_iff,h,Spoken]

def speech : Pass Site Unit Reading where
  accepts s := FirstTone.Ready s.2
  allows s _ := Spoken s
  run := render
  checked := by intro s u w; cases u; exact render_iff s w
  progress := by
    intro s
    constructor
    · intro h
      obtain ⟨w,hw⟩ := (Derivation.WordAccent.attach_domain _ _).mpr (fits s h)
      obtain ⟨e,c,a⟩ := (Derivation.WordAccent.attach_iff ..).mp hw
      exact ⟨(),w,h,e,a,(selected_iff ..).mp c⟩
    · rintro ⟨_,_,h,_⟩
      exact h

def pair (i : Input) := members i (lexicalPitch i.origin)

theorem ready (i : Input) : FirstTone.Ready (pair i) := by
  simp only [FirstTone.Ready,FirstTone.Aligned,FirstTone.Member.count,pair,members]
  cases i.origin <;> cases i.head <;>
    simp only [leftStem,rightStem,lexicalPitch] <;> decide

theorem survives (i : Input) (b : Bool) :
    Retain (b,pair i) ↔ b = true := by
  have h : (pair i).b.key = "gādha" ∨ (pair i).b.key = "lavaṇa" := by
    change spell (rightStem i.head) = "gādha" ∨ spell (rightStem i.head) = "lavaṇa"
    cases i.head <;> decide
  have e : high ∈ (pair i).a.tones := by
    change high ∈ lexicalPitch i.origin
    cases i.origin <;> simp [lexicalPitch]
  exact ⟨And.left,fun u => ⟨u,h,.udatta,e⟩⟩

theorem safe : formation.Feeds speech := by
  rintro i _ ⟨b,p⟩ h
  change Built i (b,p) at h
  have e : p = pair i := h.2
  subst p
  exact ready i

def grammar := formation.chain speech safe

theorem continues (i : Input) (s : Site) (h : ((),s) ∈ prepare i) :
    ∃ u w, (((),s,u),w) ∈ grammar.run i :=
  Pass.continues formation speech safe h

theorem progress (i : Input) : Domain i ↔ grammar.run i ≠ [] :=
  grammar.productive i

/-- This criterion speaks only about input evidence, the two stems and
the phones heard. It does not ask which path the program selected. -/
def Correct (i : Input) (w : Reading) :=
  erase w = leftStem i.origin ++ rightStem i.head ∧ aligned w ∧
    ((Measured i ∧ contour w = (lexicalPitch i.origin).map FirstTone.encode ++
       B132.lows (width (rightStem i.head))) ∨
     (Praised i ∧ contour w =
       B132.acute (width (leftStem i.origin ++ rightStem i.head) - 1) 0))

-- connects: Panini.Certified.RecurringActs | Panini.Certified.FirstAccent | sound_complete | The ṛ instrument's itra passes its medial high to a genitive standard of depth. The nominal praise analysis instead demands a final high.
-- connects: Panini.Whole.GenitiveJoin | Panini.Whole.FirstTone | sound_complete | Only a joined, non-coreferential genitive with the corresponding span or ration displaces the ordinary final accent in this fragment.
theorem sound_complete (i : Input) (w : Reading) :
    w ∈ grammar.outputs i ↔ Correct i w := by
  rw [Pass.realizes]
  change (∃ t : Unit × Site × Unit, Built i t.2.1 ∧ Spoken t.2.1 w) ↔ _
  constructor
  · rintro ⟨⟨_,⟨b,p⟩,_⟩,h,h'⟩
    have e : p = pair i := h.2
    subst p
    refine ⟨h'.2.1,h'.2.2.1,?_⟩
    have q := h'.2.2.2
    simp only [Scored,survives] at q
    cases b
    · exact .inr ⟨h.1,(q.resolve_left (fun k => Bool.false_ne_true k.1)).2⟩
    · exact .inl ⟨h.1,(q.resolve_right (fun k => k.1 rfl)).2⟩
  · rintro ⟨e,a,⟨m,t⟩|⟨p,t⟩⟩
    · exact ⟨((),(true,pair i),()),⟨m,rfl⟩,ready i,e,a,
        .inl ⟨(survives i true).mpr rfl,t⟩⟩
    · exact ⟨((),(false,pair i),()),⟨p,rfl⟩,ready i,e,a,
        .inr ⟨mt (survives i false).mp Bool.false_ne_true,t⟩⟩

/-- Two total passes. Each yields zero or one record. The evidence
lists, the two vowel tiers and the overt word are traversed finitely. -/
theorem bound (i : Input) : (grammar.outputs i).length ≤ 1 := by
  have one (s : Site) : (speech.outputs s).length ≤ 1 := by
    change ((render s).map Prod.snd).length ≤ 1
    unfold render
    split
    · cases attach (body s.2) (selected s) <;> simp
    · simp
  rw [grammar,Pass.outputs_chain]
  change (((prepare i).map Prod.snd).flatMap speech.outputs).length ≤ 1
  unfold prepare
  dsimp only
  split
  · simpa using one (true,members i (incoming i.origin))
  · split
    · simpa using one (false,members i (incoming i.origin))
    · simp

def oar : Input :=
  { origin := .motion .present .instrument, head := .depth,
    x := ⟨1,15,10,11,0⟩, y := ⟨2,0,20,22,0⟩, links := [(2,1)],
    facts := [.span 20 10] }

def ration : Input := {oar with origin := .horse, head := .salt, facts := [.ration 20 10]}

def praise (h : Head) : Input :=
  {origin := .parama, head := h, x := ⟨1,0,20,11,0⟩, y := ⟨2,0,20,22,0⟩,
   commendation := [22]}

def heard (i : Input) :=
  (grammar.outputs i).map fun w => (spell (erase w),contour w)

/-- Kāśikā's four examples stripped of external -m. The accent marks
are predictions from its stated sources and the ordinary final rule. -/
theorem contrast :
    heard oar = [("aritragādha",B132.acute 1 3)] ∧
    heard ration = [("aśvalavaṇa",B132.acute 0 4)] ∧
    heard (praise .depth) = [("paramagādha",B132.acute 4 0)] ∧
    heard (praise .salt) = [("paramalavaṇa",B132.acute 5 0)] := by decide

theorem controls :
    heard {oar with origin := .motion .present .agent} = [] ∧
    heard {oar with x := {oar.x with sup := 9}} = [] ∧
    heard {oar with facts := [.span 10 20]} = [] ∧
    heard {ration with links := [(2,3)]} = [] ∧
    heard {ration with y := {ration.y with ref := 10}, facts := [.ration 10 10]} = [] ∧
    heard {praise .depth with commendation := [11]} = [] := by decide

end Panini.Whole.MeasureTone
