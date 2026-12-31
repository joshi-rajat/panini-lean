import Panini.Certified.Relations
import Panini.Certified.Tense
import Panini.Derivation.Instruments
import Panini.Whole.LongKrt
import Panini.Whole.Nominal
import Panini.Whole.OrderWitness
import Panini.Whole.KharContinue
import Panini.Whole.RuExtract

/-!
# Who purifies, what serves to purify, and the next word

Instruments.pu_forms starts with a role and ends at pause. Here the same
participant must pass the causal tests, the lexical sense test and the
present-time test. The granted suffix enters Instruments.base. We then
run ordinary nominative singular resolution *before* pause. Only the
resulting ending is visible at the following external boundary.

Kāśikā on both pū entries, the plough front and boar snout (183),
the conventional designation for darbha (185), and the ordered pairings
of instrumental seer and agentive deity (186)
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.185.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.186.htm
We follow the seer reading and example genders, including the generic
neuter singular for the deity. Tattvabodhinī reports disagreement over
the pairing. We exclude that alternative and the interpretation as a hymn.

Nyāsa contrasts an instrument with the same bow construed as independent.
We take the independence construal first. Only a subordinate participant
can supply a means here, even if the principal also tops the efficacy
ranking. This is a restriction on the two construals in this study.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.42.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.54.htm

Kāśikā on the priority of u over y, elision of short a after word-final o,
final m before a consonant and the two options at a following sibilant
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.113.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.109.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.36.htm

Scope. One unprefixed event and one referent analysis. The graph,
efficacy ranks, referent facts, naming links for the whole derivative,
and calendar are supplied. Positive ties count. The lexical sample for
185 is darbha alone. No competing agent suffixes outside this family.
One ordinary unprotected junction before short a or s followed by short
a, with the rest of the right form copied. No accent, later changes within
the right form, or parsing of the rest of the utterance. In continuous
IAST, pavitroyam and pavitraṃsa represent the two contacts at 186.
Other continuations and the optional sibilant pair are predictions.
-/

namespace Panini.Whole.SacredKrt

open Batch Certified
open Derivation
open RecurringActs (Referent)

inductive Region where
  | mouth | ear | other
  deriving DecidableEq

inductive Entity where
  | part (owner : Referent) (region : Region)
  | darbha | seer | deity
  deriving DecidableEq

structure Input where
  root : String
  time : Tense.Calendar
  scene : B015.Scene
  focus : Nat
  efficacy : Relations.Scale
  entity : Entity
  names : List (Nat × String) := []

def Independent (x : Input) := Relations.Principal x.scene x.focus

def Means (x : Input) :=
  (∃ y, (y,x.focus) ∈ x.scene.controls) ∧ x.focus ∈ x.scene.participants ∧
  0 < x.efficacy x.focus ∧ ∀ y ∈ x.scene.participants, x.efficacy y ≤ x.efficacy x.focus

def role (x : Input) : B043.Role :=
  if Relations.agentRun ⟨x.scene,x.focus,[.kartr]⟩ then .agent
  else if Relations.instrument (⟨x.scene,x.focus,[.karana]⟩,x.efficacy) then .instrument
  else .other

theorem role_iff (x : Input) :
    (role x = .agent ↔ Independent x) ∧ (role x = .instrument ↔ Means x) := by
  unfold role
  split
  · rename_i h
    have p := ((Relations.exactAgent.iff_spec _).mp h).1
    exact ⟨iff_of_true rfl p,iff_of_false (by decide) (fun ⟨⟨y,k⟩,_⟩ => p.2 y k)⟩
  · rename_i h
    have p : ¬ Independent x := fun a => h ((Relations.exactAgent.iff_spec _).mpr ⟨a,rfl⟩)
    split
    · rename_i v
      have q := ((Relations.exactInstrument.iff_spec _).mp v).1
      have k : ∃ y, (y,x.focus) ∈ x.scene.controls := by
        apply Classical.byContradiction
        intro hn
        exact p ⟨q.1,fun y k => hn ⟨y,k⟩⟩
      exact ⟨iff_of_false (by decide) p,
        iff_of_true rfl ⟨k,q.1,Nat.pos_of_ne_zero q.2.1,q.2.2⟩⟩
    · rename_i q
      refine ⟨iff_of_false (by decide) p,iff_of_false (by decide) ?_⟩
      rintro ⟨_,m,n,k⟩
      exact q ((Relations.exactInstrument.iff_spec _).mpr
        ⟨⟨m,Nat.ne_of_gt n,k⟩,rfl⟩)

def Domain (x : Input) :=
  (x.root = "pūṅ" ∨ x.root = "pūñ") ∧ Tense.Present x.time ∧
    match x.entity with
    | .part owner region => Means x ∧ region = .mouth ∧ (owner = .plough ∨ owner = .pig)
    | .darbha => Means x ∧ (x.focus,x.root) ∈ x.names
    | .seer => Means x
    | .deity => Independent x

def frame (x : Input) : RecurringActs.Frame :=
  { root := x.root, meaning := role x,
    time := if Tense.going x.time then .present else .unspecified
    denotes := match x.entity with
      | .seer => .sage | .deity => .deity | _ => .other
    partOf := match x.entity with
      | .part owner _ => owner | _ => .other
    traits := match x.entity with
      | .part _ .mouth => [.mouth]
      | .darbha => if x.names.contains (x.focus,x.root) then [.name] else []
      | _ => [] }

open RecurringActs in
def select (x : Input) : Option B048.Affix :=
  let f := frame x
  if mouth (attach f "ṣṭran") then some .stran
  else if purifier (attach f "itra") || sacred (attach f "itra") then some .itra
  else none

def affix : Entity → B048.Affix
  | .part .. => .stran
  | _ => .itra

open RecurringActs in
-- connects: Panini.Certified.Relations | Panini.Certified.RecurringActs | select_iff | The same participant must support the role that the relevant pū prescription requires.
theorem select_iff (x : Input) (a : B048.Affix) :
    select x = some a ↔ Domain x ∧ a = affix x.entity := by
  have test (b c : Bool) :
      (if b then some .stran else if c then some .itra else none) = some a ↔
      (b = true ∧ a = .stran) ∨ (¬ b = true ∧ c = true ∧ a = .itra) := by
    cases b <;> cases c <;> simp [eq_comm]
  simp only [select,test,Bool.or_eq_true,exactMouth.iff_spec,exactPurifier.iff_spec,
    exactSacred.iff_spec,MouthSpec,PurifierSpec,SacredSpec,LongKrt.takes]
  cases e : x.entity with
  | part owner r =>
    cases r <;>
      simp [Domain,affix,attach,attachAs,frame,e,Purifying,Tense.going_iff,
        (role_iff x).1,(role_iff x).2,and_assoc,and_left_comm,and_comm,eq_comm (a := a)]
  | _ =>
    simp [Domain,affix,attach,attachAs,frame,e,Purifying,Tense.going_iff,
      (role_iff x).1,(role_iff x).2,List.mem_ite_nil_right,and_assoc,and_left_comm,
      and_comm,eq_comm (a := a)]

def body : Entity → String
  | .part .. => "potr"
  | _ => "pavitr"

def ending : Entity → String
  | .seer => "as"
  | _ => "am"

def expected (e : Entity) : Nominal.Tail := ⟨body e,ending e⟩

def packet (e : Entity) (b : String) : Nominal.Affixed :=
  ⟨b,if e = .seer then .masc else .neuter,.nom,.sg,B063.sup .nom .sg⟩

def first (x : Input) : List (B048.Affix × Nominal.Tail) :=
  (select x).toList.flatMap fun a =>
    (Instruments.base x.root a).toList.flatMap fun b =>
      ((Nominal.resolution false).outputs (packet x.entity b)).map (a,·)

theorem base_eq (x : Input) (d : Domain x) :
    Instruments.base x.root (affix x.entity) = some (body x.entity) := by
  have eq (a : B048.Affix) : Instruments.base x.root a = Instruments.base "pūṅ" a := by
    rcases d.1 with h | h <;> rw [h] <;> rfl
  rw [eq]
  obtain ⟨_,s,i,_⟩ := Instruments.vowel_contacts
  cases x.entity <;> first | exact s | exact i

-- connects: Panini.Derivation.Instruments | Panini.Whole.Nominal | prepare | Resolve singular su at the body formed with the licensed affix before any pause conversion.
theorem prepare (x : Input) (d : Domain x) :
    first x = [(affix x.entity,expected x.entity)] := by
  rw [first,(select_iff ..).mpr ⟨d,rfl⟩]
  simp only [Option.toList_some,List.flatMap_singleton,base_eq x d,
    Nominal.resolve_outputs false (packet x.entity (body x.entity)) rfl]
  cases x.entity <;> rfl

theorem absent (x : Input) (d : ¬Domain x) : first x = [] := by
  cases h : select x with
  | none => simp [first,h]
  | some a => exact (d ((select_iff ..).mp h).1).elim

def Admitted (x : Input) (a : B048.Affix) (t : Nominal.Tail) :=
  Domain x ∧ a = affix x.entity ∧ t = expected x.entity

theorem first_iff (x : Input) (a : B048.Affix) (t : Nominal.Tail) :
    (a,t) ∈ first x ↔ Admitted x a t := by
  by_cases d : Domain x
  · simp [prepare x d,Admitted,d]
  · simp [absent x d,Admitted,d]

def front : Pass Input B048.Affix Nominal.Tail where
  accepts := Domain
  allows := Admitted
  run := first
  checked := first_iff
  progress _ := ⟨fun d => ⟨_,_,d,rfl,rfl⟩,fun ⟨_,_,d,_,_⟩ => d⟩

/-! Reapply the pause pass only to compare with the earlier study. -/

def oldRole (x : Input) : B048.Role :=
  if role x = .agent then .agent else .instrument

def oldRef : Entity → B048.Referent
  | .part owner _ => if owner = .pig then .boarPart else .ploughPart
  | .darbha => .designation
  | .seer => .sage
  | .deity => .deity

theorem citation {x : Input} {a : B048.Affix} {t : Nominal.Tail} (h : (a,t) ∈ first x) :
    Nominal.surface.outputs t =
      Instruments.nouns x.root (oldRole x) (oldRef x.entity) := by
  obtain ⟨d,_,rfl⟩ := (first_iff ..).mp h
  rw [Instruments.pu_forms _ _ _ (by simpa [B048.puGroup] using d.1)]
  have k := d.2.2
  cases e : x.entity <;> rw [e] at k
  · rename_i owner _
    have u := (role_iff x).2.mpr k.1
    rw [oldRole,u,if_neg (by decide),oldRef]
    split <;> rfl
  · rw [oldRole,(role_iff x).2.mpr k.1]
    rfl
  · rw [oldRole,(role_iff x).2.mpr k]
    rfl
  · rw [oldRole,(role_iff x).1.mpr k]
    rfl

inductive Initial where
  | shortA | sa
  deriving DecidableEq

structure Right where
  initial : Initial
  rest : B126.Form := []

def phones (r : Right) : B126.Form :=
  match r.initial with
  | .shortA => .p .a :: r.rest
  | .sa => .p .s :: .p .a :: r.rest

def policy : Khar.Edge.Policy := ⟨Ru.chosen,Khar.tie⟩

open Sibilants in
def nasal (r : Right) :=
  (phones r).head?.any fun p => finalM (propose (lit .m) (.plain p) .anusvara)

theorem nasal_iff (r : Right) : nasal r = true ↔ r.initial = .sa := by
  rcases r with ⟨i,rs⟩
  cases i <;> simp only [nasal,phones,List.head?_cons,Option.any_some,
    Sibilants.exactFinalM.iff_spec,Sibilants.FinalMSpec,← Sibilants.hal_iff,
    Sibilants.Output] <;> decide

def speak (r : Right) (t : Nominal.Tail) : List String :=
  if t.text = "as" then
    (Khar.Edge.grammar policy).outputs {body := t.base,right := phones r}
  else if t.text = "am" then
    [t.base ++ (if nasal r then "aṃ" else "am") ++ Ru.spell (phones r)]
  else []

def transitions : Initial → String → List String
  | .shortA,"as" => ["o"]
  | .shortA,"am" => ["ama"]
  | .sa,"as" => ["aḥsa","assa"]
  | .sa,"am" => ["aṃsa"]
  | _,_ => []

def joined (r : Right) (t : Nominal.Tail) :=
  (transitions r.initial t.text).map fun s => t.base ++ s ++ Ru.spell r.rest

-- connects: Panini.Whole.OrderWitness | Panini.Whole.KharContinue | speech | A single recovered as reaches either the short-a exception or both sibilant continuations.
theorem speech (r : Right) (t : Nominal.Tail) : speak r t = joined r t := by
  rcases r with ⟨i,rs⟩
  rcases t with ⟨b,s⟩
  have ha : Ru.spell (.p .a :: rs) = "a" ++ Ru.spell rs :=
    Ru.head_a _ rfl
  have hs : Ru.spell (.p .s :: .p .a :: rs) = "sa" ++ Ru.spell rs :=
    Grammar.Phonemes.spell_append
      [Grammar.Phonemes.from126 (.p .s),Grammar.Phonemes.from126 (.p .a)] _
  by_cases a : s = "as"
  · subst s
    cases i with
    | shortA =>
      change (Khar.Edge.grammar policy).outputs (OrderWitness.shortSite b rs) =
        [b ++ "o" ++ Ru.spell rs]
      rw [Khar.Edge.ordinary _ rfl,show policy.early = Ru.chosen from rfl,
        OrderWitness.absorbed,String.append_assoc]
    | sa =>
      let z : Ru.Site := {body := b,right := .p .s :: .p .a :: rs}
      have k : Khar.Edge.next z = some ⟨.p .s,some (.p .a)⟩ := rfl
      change (Khar.Edge.grammar policy).outputs z = _
      rw [Khar.Edge.hard _ k,Khar.writes]
      change [b ++ "a" ++ "ḥ" ++ Ru.spell z.right,b ++ "a" ++ "s" ++ Ru.spell z.right] =
        [b ++ "aḥsa" ++ Ru.spell rs,b ++ "assa" ++ Ru.spell rs]
      rw [show "aḥsa" = "a" ++ "ḥ" ++ "sa" from rfl,
        show "assa" = "a" ++ "s" ++ "sa" from rfl]
      simp only [z,hs,String.append_assoc]
  · by_cases m : s = "am"
    · subst s
      cases i <;> simp [speak,joined,transitions,phones,nasal_iff,ha,hs,String.append_assoc]
      · rw [← String.append_assoc "am" "a"]
        rfl
      · rw [← String.append_assoc "aṃ" "sa"]
        rfl
    · cases i <;> simp [speak,joined,transitions,a,m]

def Ready (t : Nominal.Tail) := t.text = "as" ∨ t.text = "am"

theorem viable (r : Right) (t : Nominal.Tail) :
    Ready t ↔ ∃ w, w ∈ joined r t := by
  rcases t with ⟨b,s⟩
  by_cases a : s = "as" <;> by_cases m : s = "am" <;> cases h : r.initial <;>
    simp [Ready,joined,transitions,h,a,m]

def last (r : Right) : Pass Nominal.Tail Unit String where
  accepts := Ready
  allows t _ w := w ∈ joined r t
  run t := (speak r t).map ((),·)
  checked t u w := by cases u; simp [speech]
  progress t := by simpa using viable r t

theorem feeds (r : Right) : front.Feeds (last r) := by
  rintro x _ _ ⟨_,_,rfl⟩
  change Ready (expected x.entity)
  cases x.entity <;> simp [Ready,expected,ending]

def grammar (r : Right) := front.chain (last r) (feeds r)

def Reading (x : Input) (r : Right) (w : String) :=
  Domain x ∧ ∃ s ∈ transitions r.initial (ending x.entity),
    w = body x.entity ++ s ++ Ru.spell r.rest

-- connects: Panini.Certified.RecurringActs | Panini.Whole.KharContinue | sound_complete | Only the seer supplies the masculine singular that licenses short-a absorption or optional s at the next word.
-- connects: Panini.Derivation.Instruments | Panini.Certified.Sibilants | sound_complete | The effective suffix determines the stem on which the neuter ending reaches the consonant test.
theorem sound_complete (x : Input) (r : Right) (w : String) :
    w ∈ (grammar r).outputs x ↔ Reading x r w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨_,_,_⟩,⟨d,_,rfl⟩,h⟩
    obtain ⟨s,p,e⟩ := List.mem_map.mp h
    exact ⟨d,s,p,e.symm⟩
  · rintro ⟨d,s,p,e⟩
    exact ⟨⟨_,_,()⟩,⟨d,rfl,rfl⟩,List.mem_map.mpr ⟨s,p,e.symm⟩⟩

theorem continues {x a t} (h : (a,t) ∈ first x) (r : Right) :
    ∃ u w, ((a,t,u),w) ∈ (grammar r).run x := front.continues _ (feeds r) h

theorem progress (x : Input) (r : Right) :
    Domain x ↔ ∃ w, w ∈ (grammar r).outputs x := by
  constructor
  · intro d
    obtain ⟨u,w,h⟩ := continues ((first_iff ..).mpr ⟨d,rfl,rfl⟩) r
    exact ⟨w,List.mem_map.mpr ⟨_,h,rfl⟩⟩
  · exact fun ⟨_,h⟩ => ((sound_complete ..).mp h).1

theorem forms (x : Input) (r : Right) (d : Domain x) :
    (grammar r).outputs x = joined r (expected x.entity) := by
  rw [grammar,Pass.outputs_chain]
  simp [Pass.outputs,front,last,prepare x d,speech,List.map_map,Function.comp_def]

theorem rejected (x : Input) (r : Right) (d : ¬Domain x) :
    (grammar r).outputs x = [] := by
  rw [grammar,Pass.outputs_chain]
  simp [Pass.outputs,front,absent x d]

/-- Two acyclic passes, one affix and at most two boundary realizations.
The scans of the scene, names, times and right word are finite. -/
theorem bound (x : Input) (r : Right) : ((grammar r).outputs x).length ≤ 2 := by
  by_cases d : Domain x
  · rw [forms _ _ d]
    simp only [joined,List.length_map,expected]
    cases x.entity <;> cases r.initial <;> simp [ending,transitions]
  · rw [rejected _ _ d]
    decide

theorem optional_iff (x : Input) (r : Right) :
    ((grammar r).outputs x).length = 2 ↔
      Domain x ∧ x.entity = .seer ∧ r.initial = .sa := by
  by_cases d : Domain x
  · rw [forms _ _ d,and_iff_right d]
    simp only [joined,List.length_map,expected]
    cases x.entity <;> cases r.initial <;> simp [ending,transitions]
  · simp [rejected x r d,d]

/-- The agent and the named means merge even across this external
boundary. The seer's instrumental history has a different continuation. -/
theorem merge (x y : Input) (r : Right) (dx : Domain x) (dy : Domain y)
    (g : x.entity = .darbha) (f : y.entity = .deity) :
    role x = .instrument ∧ role y = .agent ∧
    (grammar r).outputs x = (grammar r).outputs y := by
  rw [forms _ _ dx,forms _ _ dy,g,f]
  have hx := dx.2.2
  have hy := dy.2.2
  rw [g] at hx
  rw [f] at hy
  exact ⟨(role_iff x).2.mpr hx.1,(role_iff y).1.mpr hy,rfl⟩

def seer : Input :=
  { root := "pūṅ",time := ⟨4,2,3,⟨3,some 2⟩,[]⟩,
    scene := ⟨[1,2,3],[(1,2)],[],[]⟩,focus := 2,
    efficacy := fun n => if n = 1 then 0 else 2,entity := .seer }

def fire : Input := {seer with scene := {seer.scene with controls := []},entity := .deity}
def grass : Input := {seer with root := "pūñ",entity := .darbha,names := [(2,"pūñ")]}
def snout : Input := {seer with entity := .part .pig .mouth}
def ayam : Right := ⟨.shortA,[.p .y,.p .a,.p .m]⟩
def sa : Right := ⟨.sa,[]⟩

theorem examples :
    (grammar ayam).outputs seer = ["pavitroyam"] ∧
    (grammar sa).outputs fire = ["pavitraṃsa"] ∧
    (grammar sa).outputs grass = ["pavitraṃsa"] ∧
    (grammar sa).outputs snout = ["potraṃsa"] ∧
    (grammar sa).outputs seer = ["pavitraḥsa","pavitrassa"] := by
  have h : Domain seer := ((select_iff seer .itra).mp (by decide)).1
  have j : Domain fire := ((select_iff fire .itra).mp (by decide)).1
  have k : Domain grass := ((select_iff grass .itra).mp (by decide)).1
  have q : Domain snout := ((select_iff snout .stran).mp (by decide)).1
  rw [forms _ _ h,forms _ _ j,forms _ _ k,forms _ _ q,forms _ _ h]
  decide

theorem controls (r : Right) :
    (grammar r).outputs {fire with entity := .seer} = [] ∧
    (grammar r).outputs {seer with entity := .deity} = [] ∧
    (grammar r).outputs {seer with efficacy := id} = [] ∧
    (grammar r).outputs {grass with names := [(3,"pūñ")]} = [] ∧
    (grammar r).outputs {snout with entity := .part .pig .ear} = [] ∧
    (grammar r).outputs {seer with time := {seer.time with now := 6}} = [] ∧
    (grammar r).outputs {seer with root := "bhū"} = [] := by
  have neg (x : Input) (h : select x = none) : (grammar r).outputs x = [] := by
    apply rejected
    intro d
    have s := (select_iff x _).mpr ⟨d,rfl⟩
    rw [h] at s
    contradiction
  repeat' first | constructor | apply neg
  all_goals decide

end Panini.Whole.SacredKrt
