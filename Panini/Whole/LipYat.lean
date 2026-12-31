import Panini.Whole.PrefixStack
import Panini.Whole.DutyStem
import Panini.Whole.Nominal
import Panini.Certified.VerbAlternation
import Panini.Derivation.Transfer

/-!
# Two -am roots with the same visible ya

The lexical entries are yam (uparama) and gam (motion), in ordinary
transitive uses. The input lists events linked to a possible pra and
pairs of event and object IDs. We project the adjective of one or two
distinct neuter objects. Their external direct case is supplied. The
object role within the verbal derivative is a separate check. A pra
associated only with some other event stays outside this projection.

Unlike YatSelection.bare_switch we infer the preverb from action
linkage. NyatSelection.labial_grade explicitly excepts yam. Neither
the vah/sah comparison in DutyStem nor DigStem supplies this case.
Both roots first satisfy 3.1.98 and 124. In this overlap, the identical
residue defeats optional coexistence. The niyama of 100 removes that
exception for prefixed yam alone. The deleted ṇ then matters to grade.
The nominal pass receives the resulting ordinary a-stem as a unit.
Its singular and dual direct endings never expose a dental n, so there
is no use of its one-word ṇatva scan across a preverb boundary here.

Kāśikā on action linkage (1.4.58–60) and ordinary reference (3.4.70)
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
Kāśikā on 3.1.98, 100, 124 and Bālamanoramā on 98 for the comparison
without the markers. On 100 the second mention of yam restricts 98.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.98.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.100.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
Vyākaraṇadīpikā under gadamadacarayamaś cānupasarge gives both
yamyam and prayāmyam. Exclude ni, whose treatment is discussed there.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/aShTAdhyAyI-vRttayaH/vyAkaraNa-dIpikA/03/
Gam, yat and neuter gamyam are listed under gamḷ in the kṛdanta table
https://ashtadhyayi.com/dhatu/01.1137?scroll=dhatuform-1011140-krut-%E0%A4%B6%E0%A4%A4%E0%A5%83&scrollcolor=cyan&scrolloffset=400&tab=krut
The prefixed gam derivative and the dual forms are predictions.
For penultimate grade and the two sorts of direct neuter replacement
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.24.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.19.htm

Only yat vs ṇyat, at most the one non-substantial pra, ordinary
preposition, no other dependent, Vedic rule, accent, plural, special
lexical meaning or external junction. The short pra-yam-ya has
an independent gerund analysis. Rejecting it as a stem here says
nothing against that analysis. See Kāśikā on 6.4.38 for the pair
prayatya and prayamya.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.38.htm
-/

namespace Panini.Whole.LipYat

open Batch Certified Derivation Integration
open KrtFormation (Role)

inductive Root where
  | yam | gam
  deriving DecidableEq

def onset : Root → Char
  | .yam => 'y'
  | .gam => 'g'

def key (r : Root) := String.mk [onset r,'a','m']

structure Input where
  root : Root
  event : Nat
  praTargets : List Nat
  objects : List (Nat × Nat)
  patients : List Nat
  role : Role
  slot : B160.Direct

def action (x : Input) : Particles.Action :=
  ⟨x.event,.other (key x.root),x.root == .gam⟩

def pra (x : Input) : Stack.Token := {word := "pra",related := x.praTargets}

def attached (x : Input) := Stack.marked (action x) (pra x)

theorem attached_iff (x : Input) : attached x = true ↔ x.event ∈ x.praTargets := by
  rw [attached,Stack.marked_iff]
  exact and_iff_right ⟨show "pra" ∈ B015.pradi by decide,rfl⟩

def Patients (x : Input) :=
  (x.patients.length = 1 ∨ x.patients.length = 2) ∧ x.patients.Nodup ∧
    ∀ j ∈ x.patients, (x.event,j) ∈ x.objects

def Domain (x : Input) := Patients x ∧ x.role = .object

def supported (x : Input) :=
  [1,2].contains x.patients.length && decide x.patients.Nodup &&
    x.patients.all (fun j => x.objects.contains (x.event,j))

theorem supported_iff (x : Input) : supported x = true ↔ Patients x := by
  simp [supported,Patients,List.all_eq_true,and_assoc]

/-! ## The competing marked proposals -/

inductive Ending where
  | yat | nyat
  deriving DecidableEq

def taught (a : Ending) := Krtya.taught (if a = .yat then .yat else .nyat)
def citation (a : Ending) := Markers.spell (taught a)
def history (a : Ending) := Markers.parse (.affix false false) (taught a)
def pieces (a : Ending) := (history a).map (DutyStem.block ∘ Markers.Event.piece)
def residue (a : Ending) := Markers.spell (Markers.audible (history a))
def lost (a : Ending) := Markers.spell (Markers.deleted (history a))

theorem accounts (a : Ending) :
    Markers.source (history a) = taught a ∧
    AffixCompetition.retained (pieces a) = Markers.audible (history a) ∧
    residue a = "ya" ∧ lost a = (if a = .yat then "t" else "ṇt") := by
  refine ⟨(Markers.accounting ..).1,?_,?_,?_⟩ <;> cases a <;> rfl

def before (p : Bool) : List String := if p then ["pra"] else []

def entry (r : Root) (p : Bool) : KrtFormation.Input :=
  {key := key r, sounds := [.c (String.singleton (onset r)),.a,.c "m"],
   preverbs := before p}

def proposal (r : Root) (p : Bool) (v : Role) (a : Ending)
    (d := KrtFormation.Decision.give) : KrtFormation.Query :=
  ⟨entry r p,KrtFormation.assemble (entry r p) v (citation a) none d⟩

def labial (r : Root) (p : Bool) (v : Role) :=
  KrtFormation.run KrtFormation.labialYat (proposal r p v .yat)

def consonant (r : Root) (p : Bool) (v : Role) :=
  KrtFormation.run KrtFormation.basicNyat (proposal r p v .nyat)

def veto (r : Root) (p : Bool) (v : Role) :=
  KrtFormation.run KrtFormation.restrictYat (proposal r p v .yat .veto)

theorem proposals (r : Root) (p : Bool) (v : Role) :
    (labial r p v = true ↔ v = .object) ∧
    (consonant r p v = true ↔ v = .object) ∧
    (veto r p v = true ↔ r = .yam ∧ p = true ∧ v = .object) := by
  have l : KrtFormation.Labial (entry r p).sounds :=
    ⟨[.c (String.singleton (onset r))],"m",rfl,by simp⟩
  have h : KrtFormation.NyatEnd (entry r p).sounds :=
    .inr (.inr ⟨"m",[.c (String.singleton (onset r)),.a],rfl⟩)
  have ck : (entry r p).key = "yam" ↔ r = .yam := by
    change key r = "yam" ↔ r = .yam
    cases r <;> decide
  have cp : (entry r p).preverbs ≠ [] ↔ p = true := by
    change before p ≠ [] ↔ p = true
    cases p <;> decide
  have t : citation .yat = "yat" := rfl
  have n : citation .nyat = "ṇyat" := rfl
  simp only [labial,consonant,veto,KrtFormation.exactLabial.iff_spec,
    KrtFormation.exactBasicNyat.iff_spec,KrtFormation.exactRestriction.iff_spec,
    KrtFormation.Restricted,proposal,l,h,ck,cp,t,n,← KrtFormation.regular_iff]
  simp [KrtFormation.assemble,KrtFormation.ordinary,entry,and_comm,and_left_comm,and_assoc]

open AffixCompetition (Prescription)

/-- In the two lexical inputs, final m supplies both the consonant
and the labial feature. Keep the ṛ alternative of 124 in its domain. -/
def rule (a : Ending) : Prescription :=
  let env : AffixCompetition.Conditions := match a with
    | .yat => [[.rootClass "hal",.rootClass "pu",.feature "upadhā" "a"]]
    | .nyat => [[.rootClass "hal"],[.rootClass "ṛ"]]
  ⟨⟨⟨citation a,⟨3,1,if a = .yat then 98 else 124⟩,false⟩,pieces a,.direct⟩,env⟩

def site (r : Root) (p : Bool) : AffixCompetition.Site :=
  ⟨(before p).map .preverb,.verbal (key r),
   [.rootClass "hal",.rootClass "pu",.feature "upadhā" "a"]⟩

def contest (r : Root) (p : Bool) (a : Ending) : AffixCompetition.Contest :=
  ⟨.withParibhasas,site r p,rule .yat,rule .nyat,
    AffixCompetition.adjoin (site r p) (rule a).suffix⟩

/-- This is the competition *before* 100 removes the special grant.
The two deleted marker sets do not provide two audible alternatives. -/
theorem competition (r : Root) (p : Bool) (a : Ending) :
    AffixCompetition.resolve (contest r p a) = true ↔ a = .yat := by
  have conflict : AffixCompetition.Conflict (site r p) (rule .yat) (rule .nyat) :=
    (AffixCompetition.conflict_iff ..).mp rfl
  have no : ¬ AffixCompetition.Freedom .withParibhasas
      (rule .yat).suffix (rule .nyat).suffix := by
    intro e
    apply e.1
    exact ⟨_,(AffixCompetition.retained_iff ..).mp (accounts .yat).2.1,
      (AffixCompetition.retained_iff ..).mp (accounts .nyat).2.1⟩
  unfold contest
  rw [AffixCompetition.generalOrSpecific _ _ _ _ _ conflict]
  simp only [no,false_and,or_false,AffixCompetition.bears_iff]
  cases a
  · exact iff_of_true rfl rfl
  · have e : (rule .nyat).suffix ≠ (rule .yat).suffix := by decide
    simp [AffixCompetition.adjoin,e]

def admits (r : Root) (p : Bool) (v : Role) (a : Ending) :=
  let y := labial r p v && !veto r p v
  let n := consonant r p v
  (if a = .yat then y else n) &&
    (if y && n then AffixCompetition.resolve (contest r p a) else true)

def expected (r : Root) (p : Bool) : Ending :=
  if r = .yam ∧ p = true then .nyat else .yat

-- connects: Panini.Certified.KrtFormation | Panini.Certified.AffixCompetition | priority | Both proposals overlap before the yam restriction. Only the unvetoed exception can suppress the equal-residue default.
theorem priority (r : Root) (p : Bool) (v : Role) (a : Ending) :
    admits r p v a = true ↔ v = .object ∧ a = expected r p := by
  obtain ⟨l,n,z⟩ := proposals r p v
  have flag (b : Bool) (s : Prop) [Decidable s] (e : b = true ↔ s) :
      b = decide s := Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact e)
  simp only [admits,flag _ _ l,flag _ _ n,flag _ _ z,flag _ _ (competition r p a)]
  cases a <;> by_cases o : v = .object <;> by_cases h : r = .yam ∧ p = true <;>
    simp [o,expected,h,← and_assoc]

-- connects: Panini.Whole.PrefixStack | Panini.Certified.KrtFormation | veto_iff | A pra in the environment blocks yat only for the particular yam action to which it is linked.
theorem veto_iff (x : Input) :
    veto x.root (attached x) x.role = true ↔
      x.root = .yam ∧ x.event ∈ x.praTargets ∧ x.role = .object := by
  rw [(proposals ..).2.2,attached_iff]

/-! ## Grade of the winning radical and transfer to suP -/

def following (a : Ending) : VerbAlternation.Suffix :=
  {cls := .ardha,text := (residue a).toList,
   marks := (lost a).toList.filterMap (fun c => if c = 'ṇ' then some .nn else none)}

def trial (r : Root) (a : Ending) : VerbAlternation.Site :=
  {left := [onset r],trial := 'a',right := ['m'],a := following a,
   out := [onset r,'A','m']}

theorem lengthens (r : Root) (a : Ending) :
    VerbAlternation.penultRun (trial r a) = true ↔ a = .nyat := by
  have m : VerbAlternation.Marked (following a) ↔ a = .nyat := by
    rw [VerbAlternation.Marked,following,(accounts a).2.2.2]
    cases a <;> decide
  rw [VerbAlternation.exactPenult.iff_spec,VerbAlternation.Penult]
  exact ⟨fun h => m.mp h.1,fun h => ⟨m.mpr h,rfl,'m',rfl,rfl⟩⟩

def spell (r : Root) (p : Bool) (a : Ending) : String :=
  let t := trial r a
  let body := if VerbAlternation.penultRun t then t.out else t.left ++ t.trial :: t.right
  String.join (before p) ++ String.mk (body.map fun c => if c = 'A' then 'ā' else c) ++
    residue a

/-- The reference spelling is in IAST, independently of the suffix
analysis, SLP1 edit, particle classifier and the nominal procedure. -/
def trunk (r : Root) (p : Bool) : String :=
  (if p then "pra" else "") ++ (if r = .yam then "y" else "g") ++
    (if r = .yam ∧ p = true then "ā" else "a") ++ "my"

theorem spell_eq (r : Root) (p : Bool) :
    spell r p (expected r p) = trunk r p ++ "a" := by
  unfold spell
  simp only [lengthens,(accounts _).2.2.1]
  cases r <;> cases p <;> rfl

abbrev Trace := Bool × Ending

def request (x : Input) (s : String) : Nominal.Request :=
  ⟨s,.neuter,NumberCase.directCase x.slot,x.patients.length⟩

def target (x : Input) (p : Bool) := request x (trunk x.root p ++ "a")

def drafts (x : Input) : List (Trace × Nominal.Request) :=
  let p := attached x
  if supported x then
    ([Ending.yat,.nyat].filter (admits x.root p x.role)).map
      (fun a => ((p,a),request x (spell x.root p a)))
  else []

def Granted (x : Input) (t : Trace) (m : Nominal.Request) :=
  Domain x ∧ (t.1 = true ↔ x.event ∈ x.praTargets) ∧
    t.2 = expected x.root t.1 ∧ m = target x t.1

private theorem filtered (r : Root) (p : Bool) (v : Role) :
    [Ending.yat,.nyat].filter (admits r p v) =
      if v = .object then [expected r p] else [] := by
  cases e : expected r p <;> by_cases h : v = .object <;>
    simp [List.filter_cons,priority,h,e]

def trace (x : Input) : Trace := (attached x,expected x.root (attached x))

theorem issued (x : Input) (h : Domain x) :
    drafts x = [(trace x,target x (attached x))] := by
  simp [drafts,(supported_iff x).mpr h.1,filtered,h.2,spell_eq,trace,target]

theorem rejected (x : Input) (h : ¬ Domain x) : drafts x = [] := by
  by_cases e : Patients x
  · have o : x.role ≠ .object := fun eq => h ⟨e,eq⟩
    simp [drafts,filtered,o]
  · simp [drafts,supported_iff,e]

theorem grant_iff (x : Input) (t : Trace) (m : Nominal.Request) :
    (t,m) ∈ drafts x ↔ Granted x t m := by
  by_cases h : Domain x
  · rw [issued x h,List.mem_singleton,Prod.mk.injEq]
    rcases t with ⟨p,a⟩
    simp only [Granted,h,true_and,trace,Prod.mk.injEq,← attached_iff,
      ← Bool.eq_iff_iff]
    exact ⟨by rintro ⟨⟨rfl,rfl⟩,rfl⟩; exact ⟨rfl,rfl,rfl⟩,
      by rintro ⟨rfl,rfl,rfl⟩; exact ⟨⟨rfl,rfl⟩,rfl⟩⟩
  · simp [rejected x h,Granted,h]

def formation : Pass Input Trace Nominal.Request where
  accepts := Domain
  allows := Granted
  run := drafts
  checked := grant_iff
  progress x := ⟨fun h => ⟨trace x,_,h,attached_iff x,rfl,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

theorem parses (r : Root) (p : Bool) :
    Retroflex.base? (trunk r p ++ "a") = some (trunk r p) := by
  cases r <;> cases p <;> rfl

theorem safe : formation.Feeds (Nominal.grammar false) := by
  rintro x ⟨p,a⟩ m ⟨h,_,_,rfl⟩
  change Nominal.Domain (target x p)
  refine ⟨⟨_,(Nominal.parse_iff ..).mp (parses x.root p)⟩,?_⟩
  change 0 < x.patients.length
  rcases h.1.1 with e|e <;> rw [e] <;> decide

def grammar := formation.chain (Nominal.grammar false) safe

theorem trace_iff (x : Input) (t : Trace) (m : Nominal.Request)
    (n : Nominal.History) (w : String) :
    ((t,m,n),w) ∈ grammar.run x ↔ Granted x t m ∧ Nominal.Licenses m n w :=
  grammar.checked x (t,m,n) w

theorem continued {x : Input} {t : Trace} {m : Nominal.Request} (h : (t,m) ∈ drafts x) :
    ∃ n w, ((t,m,n),w) ∈ grammar.run x :=
  formation.continues (Nominal.grammar false) safe h

theorem progress (x : Input) : Domain x ↔ ∃ h w, (h,w) ∈ grammar.run x := by
  simp only [grammar.checked]
  exact grammar.progress x

-- connects: Panini.Whole.PrefixStack | Panini.Certified.VerbAlternation | grade_iff | In an actual derivation a deleted marker transmits the consequence of the action link into the root.
theorem grade_iff {x : Input} {t : Trace} {m : Nominal.Request}
    {n : Nominal.History} {w : String} (h : ((t,m,n),w) ∈ grammar.run x) :
    VerbAlternation.penultRun (trial x.root t.2) = true ↔
      x.root = .yam ∧ x.event ∈ x.praTargets := by
  obtain ⟨⟨_,e,a,_⟩,_⟩ := (trace_iff ..).mp h
  rw [lengthens,a,expected,← e]
  split <;> simp_all

def surface (x : Input) (p : Bool) :=
  trunk x.root p ++ if x.patients.length = 1 then "am" else "e"

theorem declined (x : Input) (p : Bool) (h : Patients x) :
    (Nominal.grammar false).outputs (target x p) = [surface x p] := by
  rw [Nominal.agreement]
  simp only [target,request,Grammar.Paradigm.count_forms (parses x.root p),surface]
  rcases h.1 with one|two
  · rw [one]
    change Grammar.Paradigm.forms _ .neuter _ (NumberCase.toCount .singular) = [_ ++ "am"]
    rw [(Grammar.Paradigm.neuter_direct (trunk x.root p) x.slot .singular).2,
      (Retroflex.unchanged _).1,(Fruit.endings _).1]
  · rw [two]
    change Grammar.Paradigm.forms _ .neuter _ (NumberCase.toCount .dual) = [_ ++ "e"]
    rw [(Grammar.Paradigm.neuter_direct (trunk x.root p) x.slot .dual).2,
      (Retroflex.unchanged _).2,(Fruit.endings _).2.1]

/-- Every nominative history has an accusative counterpart with
the same winning suffix and word but a different underlying suP. -/
theorem syncretism (x : Input) {t : Trace} {m : Nominal.Request}
    {n : Nominal.History} {w : String}
    (h : ((t,m,n),w) ∈ grammar.run {x with slot := .nom}) :
    ∃ q k, ((t,q,k),w) ∈ grammar.run {x with slot := .acc} ∧ n.1 ≠ k.1 := by
  obtain ⟨⟨d,e,a,rfl⟩,g⟩ := (trace_iff ..).mp h
  have hw := (Nominal.words false _ _).mpr ⟨n,g⟩
  rw [declined _ _ d.1] at hw
  have hw' : w ∈ (Nominal.grammar false).outputs (target {x with slot := .acc} t.1) := by
    rw [declined {x with slot := .acc} _ d.1]
    exact hw
  obtain ⟨k,hk⟩ := (Nominal.words false _ _).mp hw'
  refine ⟨_,k,(trace_iff ..).mpr ⟨⟨d,e,a,rfl⟩,hk⟩,?_⟩
  obtain ⟨_,i,_,_,hi,_⟩ := g.1
  obtain ⟨_,j,_,_,hj,_⟩ := hk.1
  have different : Feminines.index .nom i ≠ Feminines.index .acc j := by
    cases i <;> cases j <;> decide
  exact fun eq => different (hi.symm.trans ((congrArg Fin.val eq).trans hj))

theorem words (x : Input) (h : Domain x) :
    grammar.outputs x = [surface x (attached x)] := by
  rw [grammar,Pass.outputs_chain]
  change ((drafts x).map Prod.snd).flatMap _ = _
  simp [issued x h,declined x _ h.1]

theorem empty (x : Input) (h : ¬Domain x) : grammar.outputs x = [] := by
  rw [grammar,Pass.outputs_chain]
  change ((drafts x).map Prod.snd).flatMap _ = _
  simp [rejected x h]

def Reading (x : Input) (w : String) :=
  Domain x ∧ ∃ p : Bool, (p = true ↔ x.event ∈ x.praTargets) ∧ w = surface x p

-- connects: Panini.Whole.PrefixStack | Panini.Certified.KrtFormation | complete | The relation of pra to this event decides whether the consonant grant is released from competition with labial yat.
-- connects: Panini.Certified.KrtFormation | Panini.Certified.VerbAlternation | complete | A surviving ṇyat alone carries the ṇ that changes a in the otherwise identical final am.
-- connects: Panini.Certified.VerbAlternation | Panini.Whole.Nominal | complete | The graded object adjective is the actual host of the common direct neuter endings.
theorem complete (x : Input) (w : String) : w ∈ grammar.outputs x ↔ Reading x w := by
  by_cases h : Domain x
  · rw [words x h,List.mem_singleton]
    refine ⟨fun e => ⟨h,_,attached_iff x,e⟩,?_⟩
    rintro ⟨_,p,e,rfl⟩
    rw [Bool.eq_iff_iff.mpr (e.trans (attached_iff x).symm)]
  · simp [empty x h,Reading,h]

/-- Finite membership and duplicate checks, two suffix tests, one
non-recursive grade choice and a fixed chain of nominal passes. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 1 := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs]
  by_cases h : Domain x
  · rw [words x h]
    exact Nat.le_refl _
  · rw [empty x h]
    exact Nat.zero_le _

def bare : Input := ⟨.yam,7,[6],[(7,3),(7,4),(6,5)],[3],.object,.nom⟩
def linked : Input := {bare with praTargets := [6,7]}
def pair : Input := {linked with patients := [3,4]}

theorem witnesses :
    grammar.outputs bare = ["yamyam"] ∧ grammar.outputs linked = ["prayāmyam"] ∧
    grammar.outputs {bare with root := .gam} = ["gamyam"] ∧
    grammar.outputs {linked with root := .gam} = ["pragamyam"] ∧
    grammar.outputs pair = ["prayāmye"] ∧
    grammar.outputs {pair with slot := .acc} = ["prayāmye"] := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    rw [words _ (by rw [Domain,← supported_iff]; decide)] <;> rfl

theorem controls :
    "prayamyam" ∉ grammar.outputs linked ∧ "yāmyam" ∉ grammar.outputs bare ∧
    "pragāmyam" ∉ grammar.outputs {linked with root := .gam} ∧
    grammar.outputs {pair with patients := [3,3]} = [] ∧
    grammar.outputs {pair with patients := [3,5]} = [] ∧
    grammar.outputs {linked with role := .agent} = [] := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [witnesses.2.1]; decide
  · rw [witnesses.1]; decide
  · rw [witnesses.2.2.2.1]; decide
  all_goals apply empty; rw [Domain,← supported_iff]; decide

/-- For the same pra-yam, the ungraded ya can independently be a
lyap gerund. It cannot be passed on as this adjective's stem. -/
theorem gerund_contrast (x : Input) (r : x.root = .yam) (p : x.event ∈ x.praTargets)
    {t : Trace} {m : Nominal.Request} (h : (t,m) ∈ drafts x) :
    m.stem = "prayāmya" ∧ m.stem ∉ Transfer.gerunds .yam ∧
      "prayamya" ∈ Transfer.gerunds .yam := by
  obtain ⟨_,hp,_,rfl⟩ := (grant_iff ..).mp h
  rw [target,request,hp.mpr p,r,Transfer.nasal_contrasts.2.2.1]
  change "prayāmya" = "prayāmya" ∧ "prayāmya" ∉ ["prayatya","prayamya"] ∧
    "prayamya" ∈ ["prayatya","prayamya"]
  decide

end Panini.Whole.LipYat
