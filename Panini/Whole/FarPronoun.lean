import Panini.Whole.ShortName
import Panini.Whole.TimeWord
import Panini.Whole.NeuterEnd
import Panini.Whole.Surface
import Panini.Certified.PronounScope
import Panini.Certified.VerbAlternation
import Panini.Certified.Technical

/-!
# Which silent ending of adas can still change d?

Ordinary principal adas, direct singulars in the masculine and neuter.
Case and gender are given. For the masculine nominative also consider
the request to mark a known kind with an unknown detail. It must pass
ShortName's 5.3.73 test and yield internal akac. We recover the insertion
from the stem produced. The other cells are simplex only. Count is ordinary
cardinal number. There is no address, feminine derivation, compound,
Vedic alternative, accent or external sandhi. SLP1 O is a single au.
The comparison stops at pause in IAST.

ProtectedForms takes dual and plural nominatives. CaseChoice takes
instrumental idam. Here the *two* silent singular endings have opposite
effects on 7.2.106. The stem-final s of a neuter and the ending s in
the optional masculine alternative reach the same pausal treatment.

Kāśikā 5.3.73 and Bālamanoramā on the placement of akac
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.73.htm
Kāśikā and Nyāsa 7.1.23 put luk before the competing tyadādi operation
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.23.htm
Kāśikā 7.2.106–107 gives asau, asukaḥ and asakau. The vārttika
couples u after s to suppression of au. See also the stepwise analysis
of the two contacts and the still operative su after ordinary loss.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
https://ashtadhyayi.com/sutraani/7/2/107
Kāśikā 8.2.80 gives amum and contrasts adaḥ. Use the interpretation
requiring prior tyadādi replacement, as in ConsonantChoice. The
application of 5.3.73 to this particular detail request is our analysis.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.80.htm
-/

namespace Panini.Whole.FarPronoun

open Batch Certified
open Grammar.Paradigm (Gender)
open VerbAlternation (Inflection first)

abbrev Tape := List Char

inductive Direct where
  | nom | acc
  deriving DecidableEq

def row : Direct → B063.Case
  | .nom => .nom | .acc => .acc

inductive Reading where
  | basic (g : Gender) (c : Direct)
  | detail (kindKnown detailKnown : Bool)
  deriving DecidableEq

def gender : Reading → Gender
  | .basic g _ => g | .detail .. => .masc

def cas : Reading → Direct
  | .basic _ c => c | .detail .. => .nom

structure Input where
  reading : Reading
  count : Nat
  role : PronounScope.Role := .direct

def Intended : Reading → Prop
  | .basic .. => True
  | .detail k d => k = true ∧ d = false

def Domain (x : Input) := x.role = .direct ∧ x.count = 1 ∧ Intended x.reading

def request (k d : Bool) : ShortName.Input :=
  {first := "adas", host := .pronoun, intent := .speech (.knowledge k d)}

def Origin (r : Reading) (w : Tape) : Prop :=
  match r with
  | .basic .. => w = "adas".toList
  | .detail k d => ShortName.Derivation (request k d) .akac w

def support : Reading → List Tape
  | .basic .. => ["adas".toList]
  | .detail k d => (ShortName.derive (request k d)).filterMap fun
      | (.akac,w) => some w
      | _ => none

def headForm : Reading → Tape
  | .basic .. => "adas".toList
  | .detail .. => "adakas".toList

theorem support_iff (r : Reading) (w : Tape) : w ∈ support r ↔ Origin r w := by
  cases r with
  | basic => simp [Origin,support]
  | detail k d =>
    simp only [Origin,← ShortName.derive_iff,support,List.mem_filterMap,Prod.exists]
    constructor
    · rintro ⟨e,b,h,p⟩
      cases e <;> simp at p
      exact p ▸ h
    · exact fun h => ⟨.akac,w,h,rfl⟩

instance (r : Reading) : Decidable (Intended r) := by
  cases r <;> simp only [Intended] <;> infer_instance

theorem support_eq (r : Reading) :
    support r = if Intended r then [headForm r] else [] := by
  cases r with
  | basic => rfl
  | detail k d =>
    cases k <;> cases d <;> rfl

def ending (c : Direct) := Nominal.notationOf (Nominal.recorded (row c) .sg)

def attach (x : Input) (w : Tape) :=
  let c := cas x.reading
  Nominal.acceptsNumber (row c) x.count .sg &&
    Feminines.inflect ⟨.stem,String.mk w,row c,.sg,(String.mk w,ending c)⟩

def stems (x : Input) :=
  if PronounScope.byGana ⟨["adas"],x.role⟩ then
    (support x.reading).filter (attach x)
  else []

theorem attach_iff (x : Input) (w : Tape) : attach x w = true ↔ x.count = 1 := by
  have h : Feminines.inflect ⟨.stem,String.mk w,row (cas x.reading),.sg,
      (String.mk w,ending (cas x.reading))⟩ = true :=
    (Feminines.exactSup.iff_spec _).mpr
      ⟨by simp [Feminines.Nominal],by rw [ending,(Nominal.recitations _ _).2.1]⟩
  simp only [attach,h,Bool.and_true,Nominal.number_iff,Nominal.Numbered]

def Admitted (x : Input) (w : Tape) :=
  x.role = .direct ∧ x.count = 1 ∧ Origin x.reading w

-- connects: Panini.Whole.ShortName | Panini.Whole.Attachment | stems_iff | The output carrying internal akac enters the counted singular attachment with its own spelling.
theorem stems_iff (x : Input) (w : Tape) : w ∈ stems x ↔ Admitted x w := by
  have g : PronounScope.byGana ⟨["adas"],x.role⟩ = true ↔ x.role = .direct := by
    rw [PronounScope.exactSarvadi.iff_spec]
    constructor
    · rintro ⟨a,b,_⟩
      change x.role ≠ .name at a
      change x.role ≠ .subordinate at b
      cases e : x.role <;> simp_all
    · intro h
      exact ⟨by simp [h],by simp [h],"adas",by decide,[],rfl⟩
  simp only [stems,g,Admitted]
  split <;> simp [*,support_iff,attach_iff,and_comm]

theorem admitted_iff (x : Input) (w : Tape) :
    Admitted x w ↔ Domain x ∧ w = headForm x.reading := by
  rw [Admitted,← support_iff,support_eq]
  split <;> simp [Domain, *,and_assoc]

/-! The original su or am is present at the neuter test. After that
test a plain loss still counts for the aṅga. The k is observed only
on the stem handed over by the first stage. -/

inductive History where
  | luk | lopa | live
  deriving DecidableEq

def elide (g : Gender) (c : Direct) (w : Tape) :=
  Declension.singularRun .elision
    ⟨⟨w,.lexical "adas",if g = .neuter then .neuter else .masculine,.ordinary⟩,
     if c = .nom then .nom else .acc,.sg,.luk⟩

theorem elide_iff (r : Reading) :
    elide (gender r) (cas r) (headForm r) = true ↔ gender r = .neuter := by
  rw [elide,Declension.neuterLuk.iff_spec]
  have last : (headForm r).getLast? = some 's' := by cases r <;> rfl
  cases gender r <;> cases cas r <;>
    simp [Declension.singularSpec,Declension.Slot,Declension.condition,Declension.shortA,
      ← List.getLast?_eq_some_iff,last]

def test (c : Direct) (d : Elision.Loss) : Technical.Test :=
  let i := (Nominal.cellIndex (row c) .sg).val
  let old : Elision.Form := if ending c = "su" then ⟨.s,[]⟩ else ⟨.a,[.m]⟩
  ⟨⟨some (.affix i [] [],old),[[]],d⟩,.suffix [i],.anga,i⟩

def visible (c : Direct) : History → Bool
  | .live => true
  | .lopa => Technical.retain (test c .plain)
  | .luk => !Technical.prevent (test c (.named .luk))

theorem visible_iff (c : Direct) (h : History) : visible c h = true ↔ h ≠ .luk := by
  cases h <;>
    simp [visible,Technical.exactRetention.iff_spec,Bool.not_eq_true',
      ← Bool.not_eq_true,Technical.exactBlocking.iff_spec,Technical.retained,
      Technical.blocked,Technical.forbidden,Technical.evidence,Technical.whole,
      Technical.unheard,test]

def inflection (c : Direct) (h : History) : Inflection :=
  if visible c h then
    if ending c = "su" then first else .sup ⟨.acc,.sg⟩
  else .absent

def dental (i : Inflection) (w : Tape) : Tape :=
  match w with
  | 'a'::'d'::tail =>
    let q : VerbAlternation.Dental :=
      ⟨"adas",.principal,i,['a'],'d',tail,'a'::'s'::tail,[]⟩
    if VerbAlternation.dentalRun q then q.out else w
  | _ => w

-- connects: Panini.Certified.Technical | Panini.Certified.VerbAlternation | effective | Even when no affix sound survives, the cause of its disappearance controls the dental operation.
theorem effective (c : Direct) (h : History) (v : Char) (tail : Tape) :
    dental (inflection c h) ('a'::'d'::v::tail) =
      'a' :: (if c = .nom ∧ h ≠ .luk then 's' else 'd') :: v :: tail := by
  have su : inflection c h = first ↔ c = .nom ∧ h ≠ .luk := by
    simp only [inflection,visible_iff]
    cases c <;> cases h <;> simp [first,show ending .nom = "su" from rfl,
      show ending .acc = "am" from rfl]
  simp only [dental,VerbAlternation.exactDental.iff_spec,VerbAlternation.DentalS,su]
  by_cases k : c = .nom ∧ h ≠ .luk <;> simp [k]

def trialA (c : Direct) (w : Tape) : PronounChanges.MemberQuery :=
  ⟨[],⟨"adas",.principal,w.dropLast,'s'⟩,
    {kind := .sup (row c) .sg, sounds := if c = .nom then [.s] else [.a,.m]},
    w.dropLast ++ ['a']⟩

def auContact : Sandhi.Window :=
  ⟨Sandhi.basic .a,Sandhi.basic .au,true,[Sandhi.basic .au]⟩

def replace (c : Direct) (w : Tape) : History → Tape
  | .luk => w
  | .lopa =>
    if w.dropLast.getLast? == some 'a' && Sandhi.elevated auContact then
      w.dropLast.dropLast ++ ['O'] else w
  | .live =>
    let q := trialA c w
    if PronounChanges.generalA q then (TimeWord.merge q.result).toList else w

theorem replacements (c : Direct) (p : Tape) :
    replace c (p ++ ['a','s']) .lopa = p ++ ['O'] ∧
    replace c (p ++ ['a','s']) .live = p ++ ['a'] := by
  have a : PronounChanges.generalA (trialA c (p ++ ['a','s'])) = true := by
    rw [PronounChanges.exactGeneralA.iff_spec]
    exact ⟨.inl ⟨_,_,rfl⟩,rfl,by simp [trialA,PronounChanges.InSeries],rfl⟩
  have b : Sandhi.elevated auContact = true :=
    (Sandhi.exactVrddhi.iff_spec _).mpr
      ⟨rfl,rfl,by unfold Sandhi.Ec; decide,.au,rfl,by decide⟩
  simp only [replace,a,b,if_true]
  simp [trialA,TimeWord.merged]

/-- Only on the retained branch with inserted k does the vārttika
change the a immediately after the new s. -/
def stem (c : Direct) (w : Tape) (h : History) : Tape :=
  let z := dental (inflection c h) (replace c w h)
  match h,z with
  | .live,'a'::'s'::'a'::'k'::tail => 'a'::'s'::'u'::'k'::tail
  | _,_ => z

def residue (c : Direct) (h : History) : Tape :=
  if h = .live then if ending c = "su" then ['s'] else ['a','m'] else []

def variant (w : Tape) (h : History) :=
  VerbAlternation.distalRun
    ⟨"adas",first,w.contains 'k',(stem .nom w h,residue .nom h),[]⟩

def paths (g : Gender) (c : Direct) (w : Tape) : List History :=
  if elide g c w then [.luk]
  else if ending c = "su" then [.lopa,.live].filter (variant w)
  else [.live]

theorem plain :
    stem .nom "adas".toList .lopa = "asO".toList ∧
    stem .nom "adas".toList .live = "asa".toList ∧
    stem .acc "adas".toList .live = "ada".toList := by
  have s : "adas".toList = ['a','d'] ++ ['a','s'] := rfl
  simp only [stem,s,(replacements _ _).1,(replacements _ _).2]
  simp only [List.cons_append,List.nil_append,effective]
  decide

theorem extended :
    stem .nom "adakas".toList .lopa = "asakO".toList ∧
    stem .nom "adakas".toList .live = "asuka".toList := by
  have s : "adakas".toList = ['a','d','a','k'] ++ ['a','s'] := rfl
  simp only [stem,s,(replacements _ _).1,(replacements _ _).2]
  simp only [List.cons_append,List.nil_append,effective]
  decide

theorem alternatives :
    [.lopa,.live].filter (variant "adas".toList) = [History.lopa] ∧
    [.lopa,.live].filter (variant "adakas".toList) = [History.lopa,.live] := by
  simp only [List.filter_cons,variant,VerbAlternation.exactDistal.iff_spec,
    VerbAlternation.DistalCase,plain.1,plain.2.1,extended.1,extended.2]
  decide

def Eligible (r : Reading) (h : History) :=
  (gender r = .neuter ∧ h = .luk) ∨
  (gender r = .masc ∧ cas r = .nom ∧ h = .lopa) ∨
  (gender r = .masc ∧ (cas r = .acc ∨ (∃ k d, r = .detail k d)) ∧ h = .live)

-- connects: Panini.Certified.Declension | Panini.Certified.VerbAlternation | paths_iff | Neuter luk suppresses both au and the general a. Only internal insertion makes both masculine nominative histories possible.
theorem paths_iff (r : Reading) (h : History) :
    h ∈ paths (gender r) (cas r) (headForm r) ↔ Eligible r h := by
  simp only [paths,elide_iff]
  have sn : ending .nom = "su" := rfl
  have sa : ending .acc = "am" := rfl
  cases r with
  | basic g c =>
    cases g <;> cases c <;>
      simp only [gender,cas,sn,sa,headForm,alternatives.1] <;> simp [Eligible,gender,cas]
  | detail k d =>
    simp only [gender,cas,sn,headForm,alternatives.2]
    simp [Eligible,gender,cas]

/-! An actual am joins the a-stem before the short mu change.
The identical local ada window in the neuter lacks the a-substitution
history. The operation below can inspect either window. -/

def join (b z : Tape) : Tape :=
  if z == ['a','m'] && b.getLast? == some 'a' &&
      Sandhi.accusative (NeuterEnd.joinAm .ordinary) then b ++ z.drop 1
  else b ++ z

def muSite (h : History) : ConsonantChoice.Demonstrative :=
  {following := .a,fromTyad := h == .live,out := (.m,.u)}

def raiseVowel (h : History) (w : Tape) : Tape :=
  match w with
  | 'a'::'d'::'a'::tail =>
    if ConsonantChoice.generalMu (muSite h) then 'a'::'m'::'u'::tail else w
  | _ => w

-- connects: Panini.Certified.Sandhi | Panini.Certified.ConsonantChoice | raised | Contract the surviving am before mu, while the exposed lexical ada in the neuter cannot undergo this change.
theorem raised :
    raiseVowel .live (join "ada".toList (residue .acc .live)) = "amum".toList ∧
    raiseVowel .luk (join "adas".toList (residue .acc .luk)) = "adas".toList := by
  have a : Sandhi.accusative (NeuterEnd.joinAm .ordinary) = true :=
    (Sandhi.exactAm.iff_spec _).mpr ⟨rfl,by unfold Sandhi.Ak; decide,rfl,rfl,.inl rfl⟩
  have m (h : History) : ConsonantChoice.generalMu (muSite h) = true ↔ h = .live := by
    rw [ConsonantChoice.exactGeneralMu.iff_spec]
    have u : ConsonantChoice.SameTimeU .a .u := (ConsonantChoice.uGrade_iff _ _).mp rfl
    simp [ConsonantChoice.GeneralMuSpec,muSite,u]
  rw [show join "ada".toList (residue .acc .live) = ['a','d','a','m'] by
    simp only [join,a]; decide]
  change raiseVowel .live ['a','d','a','m'] = _ ∧ raiseVowel .luk ['a','d','a','s'] = _
  simp only [raiseVowel,m]
  decide

def spell (w : Tape) := String.mk (w.flatMap fun c => if c = 'O' then ['a','u'] else [c])

def before (c : Direct) (w : Tape) (h : History) :=
  spell (raiseVowel h (join (stem c w h) (residue c h)))

def expected (r : Reading) : History → String
  | .luk => "adas"
  | .lopa => if r = .basic .masc .nom then "asau" else "asakau"
  | .live => if cas r = .acc then "amum" else "asukas"

theorem realized (r : Reading) (h : History) (e : Eligible r h) :
    before (cas r) (headForm r) h = expected r h := by
  rcases e with ⟨g,rfl⟩ | ⟨g,c,rfl⟩ | ⟨g,c,rfl⟩
  · have s : headForm r = "adas".toList := by
      cases r <;> simp_all [gender,headForm]
    have k : stem (cas r) "adas".toList .luk = "adas".toList := by
      change dental (inflection (cas r) .luk) ['a','d','a','s'] = _
      rw [effective]
      simp
    rw [before,s,k,show residue (cas r) .luk = residue .acc .luk from rfl,raised.2]
    rfl
  · rw [before,c]
    cases r with
    | basic a b =>
      change a = .masc at g
      change b = .nom at c
      subst a; subst b
      rw [headForm,plain.1]
      rfl
    | detail => rw [headForm,extended.1]; rfl
  · rcases c with p | ⟨k,d,rfl⟩
    · have s : headForm r = "adas".toList := by
        cases r <;> simp_all [cas,headForm]
      rw [before,p,s,plain.2.2,raised.1,expected,if_pos p]
      rfl
    · rw [before,cas,headForm,extended.2]
      rfl

abbrev Trace := Tape × History

def finish (r : Reading) (w : Tape) :=
  (paths (gender r) (cas r) w).flatMap fun h =>
    (Nominal.edges (before (cas r) w h)).map fun y => ((w,h),y)

def run (x : Input) := (stems x).flatMap (finish x.reading)

def Derives (x : Input) (t : Trace) (y : String) :=
  Admitted x t.1 ∧ Eligible x.reading t.2 ∧ Nominal.AtPause (expected x.reading t.2) y

-- connects: Panini.Whole.ShortName | Panini.Certified.VerbAlternation | complete | A successful knowledge request licenses two distinct histories, with su surviving in only the asuka branch.
-- connects: Panini.Certified.Technical | Panini.Whole.Surface | complete | The retained affix condition after lopa and its absence after luk reach distinct pausal words.
theorem complete (x : Input) (t : Trace) (y : String) :
    (t,y) ∈ run x ↔ Derives x t y := by
  rcases t with ⟨w,h⟩
  have step : ((w,h),y) ∈ run x ↔ Admitted x w ∧
      h ∈ paths (gender x.reading) (cas x.reading) w ∧
      Nominal.AtPause (before (cas x.reading) w h) y := by
    simp only [run,finish,List.mem_flatMap,List.mem_map,stems_iff,Nominal.edges_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨_,a,_,p,_,q,⟨rfl,rfl⟩,rfl⟩
      exact ⟨a,p,q⟩
    · rintro ⟨a,p,q⟩
      exact ⟨w,a,h,p,y,q,⟨rfl,rfl⟩,rfl⟩
  rw [step,Derives]
  apply and_congr_right
  intro a
  rw [(admitted_iff _ _).mp a |>.2,paths_iff]
  exact and_congr_right fun e => by rw [realized _ _ e]

theorem progress (x : Input) : Domain x ↔ ∃ t y, (t,y) ∈ run x := by
  simp only [complete,Derives,admitted_iff]
  constructor
  · intro d
    have e : ∃ h, Eligible x.reading h := by
      cases x.reading with
      | basic g c =>
        cases g with
        | masc =>
          cases c
          · exact ⟨.lopa,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
          · exact ⟨.live,.inr (.inr ⟨rfl,.inl rfl,rfl⟩)⟩
        | neuter => exact ⟨.luk,.inl ⟨rfl,rfl⟩⟩
      | detail => exact ⟨.lopa,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
    obtain ⟨h,he⟩ := e
    obtain ⟨y,hy⟩ := Nominal.edges_total (expected x.reading h)
    exact ⟨(headForm x.reading,h),y,⟨d,rfl⟩,he,hy⟩
  · rintro ⟨_,_,⟨d,_⟩,_⟩
    exact d

def grammar : Pass Input Trace String where
  accepts := Domain
  allows := Derives
  run := run
  checked := complete
  progress x := by simpa only [complete] using progress x

theorem words (x : Input) (y : String) :
    y ∈ grammar.outputs x ↔ Domain x ∧
      ∃ h, Eligible x.reading h ∧ Nominal.AtPause (expected x.reading h) y := by
  rw [Pass.realizes]
  change (∃ t, Derives x t y) ↔ _
  simp only [Derives,admitted_iff]
  constructor
  · rintro ⟨⟨w,h⟩,⟨d,_⟩,a,p⟩
    exact ⟨d,h,a,p⟩
  · rintro ⟨d,h,a,p⟩
    exact ⟨(headForm x.reading,h),⟨d,rfl⟩,a,p⟩

/-- Hearing the live-s variant identifies the internal insertion and
guarantees a distinct continuation with ordinary loss on the same input. -/
theorem companion (x : Input) (p : "asukaḥ" ∈ grammar.outputs x) :
    x.reading = .detail true false ∧ "asakau" ∈ grammar.outputs x := by
  obtain ⟨d,h,e,a⟩ := (words _ _).mp p
  have r : x.reading = .detail true false := by
    have i := d.2.2
    cases q : x.reading with
    | basic g c =>
      rw [q] at a e
      cases g <;> cases c <;> cases h <;>
        simp [expected,cas,gender,Eligible,Nominal.AtPause] at a e
    | detail k b =>
      rw [q] at i
      change k = true ∧ b = false at i
      rw [i.1,i.2]
  refine ⟨r,(words _ _).mpr ⟨d,.lopa,?_⟩⟩
  rw [r]
  exact ⟨.inr (.inl ⟨rfl,rfl,rfl⟩),rfl⟩

theorem continues (x : Input) (w : Tape) (h : History) (a : w ∈ stems x)
    (p : h ∈ paths (gender x.reading) (cas x.reading) w) :
    ∃ y, ((w,h),y) ∈ run x := by
  have hw := (stems_iff x w).mp a
  rw [((admitted_iff _ _).mp hw).2,paths_iff] at p
  obtain ⟨y,hy⟩ := Nominal.edges_total (expected x.reading h)
  exact ⟨y,(complete _ _ _).mpr ⟨hw,p,hy⟩⟩

/-- The checked count and role either reject or admit a single stem.
Each acyclic continuation tests at most two routes, with one pausal
spelling per admissible route. List traversals are structural. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  have small (r : Reading) : (finish r (headForm r)).length ≤ 2 := by
    cases r with
    | basic g c => cases g <;> cases c <;> decide
    | detail k d => change (finish (.detail true false) "adakas".toList).length ≤ 2; decide
  unfold run stems
  split
  · rw [support_eq]
    split
    · simp only [List.filter_cons,List.filter_nil]
      split <;> simp [small]
    · simp
  · simp

theorem contrast :
    grammar.outputs ⟨.basic .masc .nom,1,.direct⟩ = ["asau"] ∧
    grammar.outputs ⟨.basic .masc .acc,1,.direct⟩ = ["amum"] ∧
    grammar.outputs ⟨.basic .neuter .nom,1,.direct⟩ = ["adaḥ"] ∧
    grammar.outputs ⟨.basic .neuter .acc,1,.direct⟩ = ["adaḥ"] ∧
    grammar.outputs ⟨.detail true false,1,.direct⟩ = ["asakau","asukaḥ"] := by decide

theorem controls :
    grammar.outputs ⟨.detail true true,1,.direct⟩ = [] ∧
    grammar.outputs ⟨.detail false false,1,.direct⟩ = [] ∧
    grammar.outputs ⟨.basic .masc .nom,1,.name⟩ = [] ∧
    grammar.outputs ⟨.basic .masc .nom,2,.direct⟩ = [] ∧
    "asuḥ" ∉ grammar.outputs ⟨.basic .masc .nom,1,.direct⟩ ∧
    "asukau" ∉ grammar.outputs ⟨.detail true false,1,.direct⟩ ∧
    "amuḥ" ∉ grammar.outputs ⟨.basic .neuter .nom,1,.direct⟩ := by decide

end Panini.Whole.FarPronoun
