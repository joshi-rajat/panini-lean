import Panini.Whole.GatiSpan
import Panini.Certified.Coordination
import Panini.Certified.PronounScope
import Panini.Certified.Nonfinite
import Panini.Certified.NasalPositions

/-!
# From a linked particle and two actions to a 7.1.37 site

One immediately preceding expression, ordinary placement, kṛñ or sthā in
a non-motion reading. The right member expresses an earlier, noniterated
action with no additional upapadas. The clock and participants, the
lexical, sense and gaṇa analysis of the left occurrence, its verbal links
and a list of occurrences already finite are inputs. Here the verbal
links supply the semantic dependencies. We exclude ku, nañ and empty
keys, compounds with other kinds of semantic connection, further members,
and alternative sources of ktvā. No claim about other compound rules,
surface phonology or Vedic alternatives.

Kāśikā on [2.2.18](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.18.htm)
gives obligatory tatpuruṣa with a compatible expression and excludes
karmapravacanīya in the prādi route. As in Certified.Coordination the
two case slots are absent. The nipāta source of avyaya is 1.1.37.
[7.1.37](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.37.htm)
is read with the compound ending in ktvā, including the contexts behind
prakṛtya and prasthāya. For ūrī and optional tiras with kṛñ see Kāśikā
[1.4.61](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.60.htm)
and [1.4.72](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.71.htm)
(numbering as in Certified.Particles). The executable produces only the
input of the substitution rule.

Termination uses a fixed acyclic sequence of total checks over finite
lists. Only one of the two possible verbal bits needs examination by
the builder. The exclusion of the other bit is proved for every legal
reading and every proposed compound plan, even in ambiguous cases.
-/

namespace Panini.Whole.GatiLyap
open Certified
open Certified.Coordination (Plan Particle particleRun)
open Certified.NasalPositions (Compound)
open Certified.Designations (ParticleName inheritName)

inductive Root where
  | doKrn | stand
  deriving DecidableEq

def Root.action : Root → Certified.Particles.Root
  | .doKrn => .krn
  | .stand => .other "sthā"

def Root.suffixBase : Root → Nonfinite.Root
  | .doKrn => .krny
  | .stand => .stha

def Root.key : Root → String
  | .doKrn => "kṛ"
  | .stand => "sthā"

structure Input where
  word : Gati.Word
  root : Root
  first : Nat
  head : Nat
  finite : List Nat := []
  agent : Nat
  mainAgent : Nat
  phase : Nat
  mainPhase : Nat

def name (x : Input) := Gati.spelling x.word.item

def span (x : Input) : Gati.Span :=
  ⟨⟨x.head,x.root.action,false⟩,x.root.key,[x.word],[]⟩

def site (x : Input) : Gati.Site :=
  ⟨x.word,(span x).action,true,[x.root.key]⟩

theorem reading (x : Input) (r : Gati.Result) :
    ([r],[]) ∈ (Gati.analyze .ordinary).outputs (span x) ↔ Gati.Legal (site x) r := by
  rw [Gati.full]
  change ((Gati.Legal (site x) r ∧ True) ∧ Gati.Positions .ordinary true [r]) ∧
    (True ∧ Gati.Positions .ordinary false []) ↔ _
  have a : Gati.Positions .ordinary true [r] := by
    intro m t u e _
    cases m <;> simp_all
  simp [a,show Gati.Positions .ordinary false [] by simp [Gati.Positions]]

def Ordinary (x : Input) :=
  name x ≠ "" ∧ name x ≠ "ku" ∧ name x ≠ "nañ"

def PairOK (x : Input) :=
  x.first ≠ x.head ∧ x.first ∉ x.finite ∧ x.head ∉ x.finite

def Earlier (x : Input) := x.agent = x.mainAgent ∧ x.phase < x.mainPhase

/-- No supplied list of indeclinables. Only this occurrence's actual
nipāta introduction is used in the lexical 1.1.37 query. -/
def avyaya (x : Input) (r : Gati.Result) :=
  let keys := if inheritName (Gati.record (site x) x.first r) then [name x] else []
  PronounScope.lexical ⟨⟨[],keys⟩,name x⟩

theorem avyaya_iff {x : Input} {r : Gati.Result} (h : Gati.Legal (site x) r) :
    avyaya x r = true ↔ r ≠ .plain := by
  simp [avyaya,PronounScope.exactLexical.iff_spec,PronounScope.lexicalSpec,
    List.mem_ite_nil_right,Gati.inheritance x.first h]

def early (x : Input) : Coordination.Early :=
  ⟨⟨⟨x.first,name x,none⟩,⟨x.head,x.root.key,none⟩,
      x.word.related.map (x.first,·)⟩,x.finite⟩

theorem connected (x : Input) :
    Coordination.Compatible (early x) ↔
      PairOK x ∧ x.head ∈ x.word.related := by
  by_cases ne : x.first = x.head
  · simp [Coordination.Compatible,early,PairOK,ne]
  · simp [Coordination.Compatible,early,PairOK,ne,Ne.symm ne,List.mem_map,
      and_assoc,and_comm,and_left_comm]

def particle (x : Input) (r : Gati.Result) : Particle :=
  let s := site x
  {context := early x
   indeclinables := if avyaya x r then [x.first] else []
   gati := if (Gati.labels r).contains .gati then [x.first] else []
   pradi := if Stack.registered s.action (Gati.token s) then [name x] else []
   karmapravacaniya := if (Gati.labels r).contains .karmapravacaniya then [x.first] else []}

def join (x : Input) := Plan.join .tatpurusa [x.first,x.head]

theorem verbal_link {x : Input} {r : Gati.Result} (h : Gati.Legal (site x) r)
    (v : r.verbal = true) : x.head ∈ x.word.related := by
  cases r with
  | preverb => exact h.2.2
  | gati => exact Gati.attached_at h.2.2
  | _ => contradiction

/-- The two non-ku routes of 2.2.18 collapse to a single criterion
*on this connected domain*. A mere prādi with this verbal link would
already have the verbal names, unless the reading is karmapravacanīya. -/
theorem routes {x : Input} {r : Gati.Result} (h : Gati.Legal (site x) r)
    (link : x.head ∈ x.word.related) :
    (x.first ∈ (particle x r).gati ∨
      (name x ∈ (particle x r).pradi ∧ x.first ∉ (particle x r).karmapravacaniya)) ↔
    r.verbal = true := by
  simp only [particle,List.mem_ite_nil_right,List.mem_singleton,and_true,
    List.contains_iff_mem,Stack.registered_iff]
  cases r with
  | particle | plain =>
    have off : ¬Stack.Member (Gati.token (site x)) := fun z => h.2.1 ⟨z,link⟩
    simp [Gati.labels,Gati.prior,Gati.Result.verbal,off]
  | _ => simp [Gati.labels,Gati.prior,Gati.Result.verbal]

-- connects: Panini.Whole.GatiSpan | Panini.Certified.Coordination | plan_iff | For every legal reading, resolve both routes of 2.2.18 and the karmapravacanīya exclusion on the same pair.
theorem plan_iff {x : Input} {r : Gati.Result} (h : Gati.Legal (site x) r)
    (scope : Ordinary x) (p : Plan) :
    particleRun ⟨particle x r,p⟩ = true ↔
      PairOK x ∧ r.verbal = true ∧ p = join x := by
  rw [Coordination.exactParticles.iff_spec]
  change Coordination.Compatible (early x) ∧
    ((name x = "ku" ∧ _) ∨ _ ∨ _) ∧ p = join x ↔ _
  rw [connected,iff_false_intro scope.2.1,false_and,false_or]
  constructor
  · rintro ⟨⟨a,b⟩,t,k⟩
    exact ⟨a,(routes h b).mp t,k⟩
  · rintro ⟨a,t,k⟩
    have b := verbal_link h t
    exact ⟨⟨a,b⟩,(routes h b).mpr t,k⟩

/-- Nonfinite.pre records only upasargas. A gati without this name
is still present in the compound plan as a separate first occurrence. -/
def basis (x : Input) (r : Gati.Result) : Nonfinite.Input :=
  {pre := if (Gati.labels r).contains .upasarga then [name x] else []
   root := x.root.suffixBase, out := .defer}

def formation (x : Input) (r : Gati.Result) : Nonfinite.Sequence :=
  let i := basis x r
  {i := {i with out := .build (Nonfinite.attach i .ktva)}
   agent := x.agent, mainAgent := x.mainAgent, time := x.phase, mainTime := x.mainPhase}

theorem earlier_iff (x : Input) (r : Gati.Result) :
    Nonfinite.earlier (formation x r) = true ↔ Earlier x := by
  simp [Nonfinite.exactEarlier.iff_spec,Nonfinite.EarlierSpec,Nonfinite.Prior,
    Nonfinite.Takes,Nonfinite.Form,formation,Nonfinite.attach,basis,Earlier,List.append_assoc]

structure Trace where
  reading : Gati.Result
  plan : Plan
  parts : List Nonfinite.Part

def trace (x : Input) (r : Gati.Result) : Trace :=
  ⟨r,join x,Nonfinite.attach (basis x r) .ktva⟩

def Pieces (x : Input) (r : Gati.Result) (xs : List Nonfinite.Part) :=
  xs = (if r = .preverb then [Nonfinite.Part.pre (name x)] else []) ++
    [.base x.root.suffixBase,.affix .ktva]

theorem pieces (x : Input) (r : Gati.Result) (xs : List Nonfinite.Part) :
    Pieces x r xs ↔ xs = (trace x r).parts := by
  cases a : x.root <;> cases r <;>
    simp [Pieces,trace,basis,Gati.labels,Gati.prior,Nonfinite.attach,
      Nonfinite.baseParts,a,Root.suffixBase]

def project (x : Input) (t : Trace) : Compound :=
  {member := if avyaya x t.reading then .indeclinable (name x) else .declined (name x)
   finalConstituent := match t.plan with
     | .join .tatpurusa ids => ids.getLast? == some x.head
     | _ => false
   suffix := if t.parts.getLast? == some (.affix .ktva) then "ktvā" else ""}

def endpoint (x : Input) : Compound := ⟨.indeclinable (name x),true,"ktvā"⟩

theorem projected {x : Input} {r : Gati.Result} (h : Gati.Legal (site x) r)
    (v : r.verbal = true) : project x (trace x r) = endpoint x := by
  have a : avyaya x r = true := (avyaya_iff h).mpr (by rintro rfl; contradiction)
  simp [project,trace,a,join,Nonfinite.attach,endpoint]

/-- Independent input criterion: a contextual prādi link or another
gati source, after accounting for competing designation. -/
def Domain (x : Input) :=
  Ordinary x ∧ PairOK x ∧ Earlier x ∧
  (¬Gati.Named (site x) ∨ Gati.Both (site x)) ∧
  ((Certified.Particles.pradi (Gati.request (site x)) ∧ x.head ∈ x.word.related) ∨
    Gati.On (site x))

def Evidence (x : Input) (t : Trace) (c : Compound) :=
  Ordinary x ∧ PairOK x ∧ Earlier x ∧ Gati.Legal (site x) t.reading ∧
    Gati.Verbal t.reading ∧ t.plan = .join .tatpurusa [x.first,x.head] ∧
    Pieces x t.reading t.parts ∧ c = endpoint x

def allowed (x : Input) : Bool :=
  let r := Gati.decode (site x) true
  (name x != "" && name x != "ku" && name x != "nañ") &&
    Gati.checked (site x) x.first true &&
    Nonfinite.earlier (formation x r) &&
    particleRun ⟨particle x r,join x⟩

theorem domain_iff (x : Input) :
    Domain x ↔ Ordinary x ∧ PairOK x ∧ Earlier x ∧ Gati.Eligible (site x) true := by
  rw [Domain,← Gati.is_pradi]
  rfl

theorem allowed_iff (x : Input) : allowed x = true ↔ Domain x := by
  rw [domain_iff]
  simp only [allowed,Bool.and_eq_true,bne_iff_ne,Gati.checked_iff,earlier_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨k,l⟩,m⟩,g⟩,e⟩,p⟩
    have s : Ordinary x := ⟨k,l,m⟩
    exact ⟨s,((plan_iff (Gati.resolves _ _ g).1 s _).mp p).1,e,g⟩
  · rintro ⟨s,p,e,g⟩
    obtain ⟨l,v⟩ := Gati.resolves _ _ g
    exact ⟨⟨⟨⟨⟨s.1,s.2.1⟩,s.2.2⟩,g⟩,e⟩,(plan_iff l s _).mpr ⟨p,v,rfl⟩⟩

def run (x : Input) : List (Trace × Compound) :=
  let t := trace x (Gati.decode (site x) true)
  if allowed x then [(t,project x t)] else []

theorem bound (x : Input) : (run x).length ≤ 1 := by
  unfold run
  split <;> simp

theorem recover {x : Input} {t : Trace} {c : Compound} (h : Evidence x t c) :
    Domain x ∧ t = trace x (Gati.decode (site x) true) ∧ c = endpoint x := by
  obtain ⟨s,p,e,l,v,j,k,a⟩ := h
  have u := Gati.recovers _ _ l
  rw [(Gati.verbal_iff _).mp v] at u
  refine ⟨(domain_iff _).mpr ⟨s,p,e,u.1⟩,?_,a⟩
  rw [u.2]
  have m := (pieces ..).mp k
  cases t
  simp only [trace] at m j ⊢
  rw [j,m]
  rfl

theorem witness {x : Input} (d : Domain x) :
    Evidence x (trace x (Gati.decode (site x) true)) (endpoint x) := by
  obtain ⟨s,p,e,g⟩ := (domain_iff _).mp d
  obtain ⟨l,v⟩ := Gati.resolves _ _ g
  exact ⟨s,p,e,l,(Gati.verbal_iff _).mpr v,rfl,(pieces ..).mpr rfl,rfl⟩

-- connects: Panini.Certified.Nonfinite | Panini.Certified.Coordination | exact_run | The temporal suffix, resolved particle and tatpuruṣa plan determine exactly the recorded traces and compound sites.
theorem exact_run (x : Input) (t : Trace) (c : Compound) :
    (t,c) ∈ run x ↔ Evidence x t c := by
  simp only [run,List.mem_ite_nil_right,List.mem_singleton,Prod.mk.injEq,allowed_iff]
  constructor
  · rintro ⟨d,rfl,rfl⟩
    obtain ⟨l,v⟩ := Gati.resolves _ _ ((domain_iff _).mp d).2.2.2
    rw [projected l v]
    exact witness d
  · intro h
    obtain ⟨d,rfl,rfl⟩ := recover h
    obtain ⟨l,v⟩ := Gati.resolves _ _ ((domain_iff _).mp d).2.2.2
    exact ⟨d,rfl,(projected l v).symm⟩

def build : Pass Input Trace Compound where
  accepts := Domain
  allows := Evidence
  run := run
  checked := exact_run
  progress _ := ⟨fun d => ⟨_,_,witness d⟩,fun ⟨_,_,h⟩ => (recover h).1⟩

theorem contexts (x : Input) (c : Compound) :
    c ∈ build.outputs x ↔ Domain x ∧ c = endpoint x := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨(recover h).1,(recover h).2.2⟩
  · rintro ⟨d,rfl⟩
    exact ⟨_,witness d⟩

/-- Every emitted site meets the existing 7.1.37 checker. The choice
of the replacement and later realization remain downstream. -/
theorem feeds {x : Input} {c : Compound} (h : c ∈ build.outputs x) :
    ∃ out, CompoundGender.check NasalPositions.absolutive ⟨c,out⟩ = true := by
  obtain ⟨_,rfl⟩ := (contexts _ _).mp h
  exact ⟨_,(NasalPositions.exactLyap.iff_spec _).mpr ⟨rfl,rfl,⟨name x,rfl⟩,rfl⟩⟩

def sample (key : String) : Input :=
  {word := {item := .lexeme key,related := [8,2]},root := .doKrn,
   first := 1,head := 2,agent := 4,mainAgent := 4,phase := 2,mainPhase := 3}

def uri : Input :=
  {sample "ūrī" with word := {(sample "ūrī").word with classes := [.uryadi 1]}}

def tiras : Input :=
  {sample "tiras" with word := {(sample "tiras").word with meaning := .concealment}}

def prati : Input :=
  {sample "prati" with word := {(sample "prati").word with sense := .reference .landmark}}

theorem examples :
    (run (sample "pra")).map (fun z => (z.1.parts,z.2.member)) =
      [([.pre "pra",.base .krny,.affix .ktva],.indeclinable "pra")] ∧
    (run {sample "pra" with root := .stand}).map (fun z => z.1.parts) =
      [[.pre "pra",.base .stha,.affix .ktva]] ∧
    (run uri).map (fun z => (z.1.reading,z.1.parts,z.2.member)) =
      [(.gati,[.base .krny,.affix .ktva],.indeclinable "ūrī")] ∧
    Gati.enumerate true [site tiras] = [[.plain],[.gati]] ∧
    (run tiras).map (fun z => z.1.reading) = [.gati] := by
  decide +kernel

theorem controls :
    Gati.enumerate true [site prati] = [[.kp]] ∧
    allowed prati = false ∧
    allowed {sample "pra" with head := 5} = false ∧
    allowed {sample "pra" with first := 2} = false ∧
    allowed {sample "pra" with finite := [2]} = false ∧
    allowed {sample "pra" with mainAgent := 5} = false ∧
    allowed {sample "pra" with mainPhase := 2} = false ∧
    allowed (sample "nañ") = false ∧
    allowed (sample "ūrī") = false := by
  decide +kernel

end Panini.Whole.GatiLyap
