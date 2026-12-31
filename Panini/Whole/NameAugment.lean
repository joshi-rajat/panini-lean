import Panini.Whole.SuffixIt
import Panini.Whole.KrtRole
import Panini.Whole.Nominal
import Panini.Certified.ActionRelations
import Panini.Certified.StemLength
import Panini.Grammar.Phonemes

/-!
# Naming the mind or describing its sounding

Kāśikā 7.2.18 contrasts svāntam and dhvāntam with svanitaṃ manasā
and dhvanitaṃ tamasā. Nyāsa identifies the latter two as action
readings with mind and darkness as agents, and invokes 6.4.15 for
the quantity of the two names. We reconstruct the names independently
from the *absence* of iṭ in the stipulation, then prove that the resulting
stems coincide with the stipulated spellings.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.15.htm

Scope is the kta branch of two unprefixed intransitive sound roots.
The conventional name itself has no time or event requirement. For
comparison we retain the complete action construction with an overt
singular agent, without earlier expression or independent case grounds.
The actor is the entity being compared. Its occurrence and the candidate
action have distinct identifiers. No naming feature is inferred from
the actor alone. Only the head is inflected, in either singular direct
case at pause. We check the dependent's case, without spelling it or
doing external sandhi. The cross-pairings of actors with actions and
the other direct case are predictions. No ā-svan, ktavatu, other
denotations, competing kṛts, compounds, Vedic options or accent.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.69.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.107.htm
-/

namespace Panini.Whole.NameAugment
open Batch Certified Integration

inductive Root where
  | svan | dhvan
  deriving DecidableEq

inductive Entity where
  | mind | darkness
  deriving DecidableEq

structure Input where
  root : Root
  kind : Entity
  entity : Nat
  event : Nat
  focus : Nat
  dependent : Option (Nat × B063.Case)
  gender : ActionRelations.Gender := .neut
  slot : B160.Direct := .nom

def Pairing (x : Input) :=
  (x.root = .svan ∧ x.kind = .mind) ∨ (x.root = .dhvan ∧ x.kind = .darkness)

def Naming (x : Input) :=
  x.focus = x.entity ∧ Pairing x ∧ x.dependent = none

def Sounding (x : Input) :=
  x.focus = x.event ∧ x.dependent = some (x.entity,.instr)

def Domain (x : Input) :=
  x.entity ≠ x.event ∧ x.gender = .neut ∧ (Naming x ∨ Sounding x)

def onset : Root → String
  | .svan => "sv"
  | .dhvan => "dhv"

def lead : Root → List Char
  | .svan => ['s','v']
  | .dhvan => ['D','v']

def host (r : Root) := onset r ++ "an"

/-- The kta in this action construction has no prescribed past tense.
Only the reading that denotes the event can introduce this kta. -/
def actionSite (x : Input) : ActionRelations.Query :=
  let h := host x.root
  ⟨{key := h, sounds := h, gender := x.gender,
    sense := if x.focus = x.event then .action else .other}, {}, h, .add .kta .ordinary⟩

def frame (x : Input) : KrtRole.Frame :=
  {family := .kta .other, verb := {key := .other}, valency := .intransitive,
   event := x.event, actor := x.entity, patient := 0,
   stem := (actionSite x).y.host ++ String.mk (SuffixIt.heard .kta),
   ending := SuffixIt.heard .kta}

def accompanies (x : Input) :=
  x.dependent.any fun p => p.1 == (frame x).actor &&
    (KrtRole.choices (frame x) .actor .sg).contains (.action,p.2)

theorem actor_iff (x : Input) (c : B063.Case) :
    (.action,c) ∈ KrtRole.choices (frame x) .actor .sg ↔ c = .instr := by
  rw [KrtRole.choices_iff]
  simp [KrtRole.License,KrtRole.Meaning,KrtRole.Reading,KrtRole.Passive,
    KrtRole.Present,KrtRole.Row,KrtRole.Genitive,KrtRole.Restored,KrtRole.OpenHead,
    KrtRole.Free,KrtRole.Seat.denotes,KrtRole.slot,CaseAssignment.Unexpressed,
    Arguments.row,frame]

def action (x : Input) :=
  ActionRelations.applyOne ActionRelations.neuterKtaTest .kta .ordinary (actionSite x) &&
    accompanies x

-- connects: Panini.Certified.ActionRelations | Panini.Whole.KrtRole | action_iff | The admitted neuter action kta leaves the particular sounding agent to take the instrumental.
theorem action_iff (x : Input) : action x = true ↔ x.gender = .neut ∧ Sounding x := by
  have a : accompanies x = true ↔ x.dependent = some (x.entity,.instr) := by
    cases h : x.dependent with
    | none => simp [accompanies,h]
    | some p =>
      rcases p with ⟨k,c⟩
      simp only [accompanies,h,Option.any_some,Bool.and_eq_true,beq_iff_eq,
        List.contains_iff_mem,actor_iff,Option.some.injEq,Prod.mk.injEq]
      rfl
  by_cases h : x.focus = x.event <;>
    simp [action,a,ActionRelations.exactNeuterKta.iff_spec,
      ActionRelations.NeuterKtaReading,ActionRelations.NeuterAction,
      ActionRelations.Gives,ActionRelations.Result,actionSite,Sounding,h]

/-! Only the referent of the entire derivative supplies a feature
to the 7.2.18 test. The general iṭ offer is independent of this test. -/

def boundary (x : Input) : AugmentBans.Input :=
  {root := .lex (host x.root ++ ".sound"), host := host x.root,
   affix := .krt (SuffixIt.name .kta), suffix := String.mk (SuffixIt.heard .kta),
   kit := (SuffixIt.designation .kta).markers.contains 'k',
   features := if x.focus = x.entity then
       [if x.kind = .mind then .mind else .darkness] else []}

def trunk (r : Root) (it : Bool) := onset r ++ if it then "anit" else "ānt"

open AugmentBans in
theorem name_iff (x : Input) (y : Output) :
    y ∈ names (boundary x) ↔
      x.focus = x.entity ∧ Pairing x ∧ y = fixed (boundary x) (trunk x.root false ++ "a") := by
  rw [← run_iff names ⟨boundary x,y⟩,exactNames.iff_spec]
  have eq (s : String) : Fixed ⟨boundary x,y⟩ s ↔ y = fixed (boundary x) s :=
    (fixed_iff ⟨boundary x,y⟩ s false).symm
  simp only [Names,eq]
  cases r : x.root <;> cases k : x.kind <;> by_cases e : x.focus = x.entity <;>
    simp [boundary,Pairing,host,onset,SuffixIt.name,r,k,e,trunk]
  all_goals rfl

def blocked (x : Input) :=
  (AugmentBans.names (boundary x)).any fun y => !y.augmented

theorem blocked_iff (x : Input) :
    blocked x = true ↔ x.focus = x.entity ∧ Pairing x := by
  simp only [blocked,List.any_eq_true,name_iff]
  constructor
  · rintro ⟨_,⟨e,p,_⟩,_⟩
    exact ⟨e,p⟩
  · exact fun ⟨e,p⟩ => ⟨_,⟨e,p,rfl⟩,rfl⟩

def offer (r : Root) : AugmentChoices.Query :=
  let text := SuffixIt.letters .kta
  {root := String.mk (lead r ++ ['a','n']), affix := .kta,
   onset := text.head?.getD '?', tail := text.drop 1, out := 'i' :: text,
   category := if Absolutives.assigns (SuffixIt.designation .kta) .ardhadhatuka
     then .ardha else .other}

-- connects: Panini.Whole.SuffixIt | Panini.Certified.AugmentChoices | general | The same parsed residue and classification make iṭ available before the denotation restriction.
theorem general (r : Root) : AugmentChoices.defaultRun (offer r) = true := by
  have d := (Absolutives.exactRemainder.iff_spec _).mpr (SuffixIt.parsed .kta).2.1
  rw [AugmentChoices.exactDefault.iff_spec]
  refine ⟨⟨rfl,?_,?_⟩,rfl⟩
  · simp [offer,d]
  · change AugmentChoices.Val 't'
    unfold AugmentChoices.Val
    decide

def admits (x : Input) :=
  x.entity != x.event && SuffixIt.recognizes .kta &&
    AugmentChoices.defaultRun (offer x.root) &&
    ((x.gender == .neut && x.dependent.isNone && blocked x) || action x)

-- connects: Panini.Certified.ActionRelations | Panini.Certified.AugmentBans | admits_iff | An overt actor in the action reading cannot stand in for the denotation required by the stipulated kta.
theorem admits_iff (x : Input) : admits x = true ↔ Domain x := by
  have n := (SuffixIt.recognizes_iff .kta).mpr (Or.inl rfl)
  simp [admits,n,general,action_iff,blocked_iff,Domain,Naming,and_assoc,
    and_left_comm,and_comm,and_or_left]

/-- On admitted readings, the two independent semantic tests separate
the bare kta from the augmented one even for the very same actor. -/
theorem priority (x : Input) (h : Domain x) :
    blocked x = true ↔ x.focus = x.entity := by
  rw [blocked_iff]
  refine ⟨And.left,fun e => ⟨e,?_⟩⟩
  rcases h.2.2 with a|a
  · exact a.2.1
  · exact (h.1 (e.symm.trans a.1)).elim

def exponent (r : Root) (it : Bool) :=
  if it then (offer r).out else SuffixIt.letters .kta

def site (r : Root) (it : Bool) : StemLength.Verbal :=
  {stem := ⟨lead r,'a',['n'],lead r ++ ['A','n']⟩,
   affix := ⟨.other,(exponent r it).head?,(SuffixIt.designation .kta).markers⟩}

theorem lengthens (r : Root) (it : Bool) :
    StemLength.nasalRun (site r it) = true ↔ it = false := by
  rw [StemLength.exactFinalNasal.iff_spec]
  constructor
  · rintro ⟨k,_,_⟩
    cases it
    · rfl
    · have j := (Or.resolve_left k (by change StemLength.Tag.other ≠ .kvi; decide)).2
      obtain ⟨c,e,h⟩ := j
      change some 'i' = some c at e
      cases e
      exact False.elim ((by decide : 'i' ∉ "JBGQDjbgqdKPCWTcwtkpSzsh".toList) h)
  · rintro rfl
    exact ⟨.inr ⟨.inl (.head _),'t',rfl,by decide⟩,
      ⟨'n',rfl,.inr (.inr (.inr (.inl rfl)))⟩,'A',.inl ⟨rfl,rfl⟩,rfl⟩

def spell (r : Root) (it : Bool) :=
  let q := site r it
  let s := if StemLength.nasalRun q then q.stem.result else q.stem.old
  (Grammar.Phonemes.slpToIAST? (String.mk (s ++ exponent r it))).getD ""

theorem stem_eq (r : Root) (it : Bool) :
    spell r it = trunk r it ++ "a" := by
  simp only [spell,lengthens]
  cases r <;> cases it <;> rfl

-- connects: Panini.Certified.AugmentBans | Panini.Certified.StemLength | reconstructed | Withhold iṭ, expose the actual t to the nasal-final aṅga and recover the complete stipulated form by ordinary lengthening.
theorem reconstructed (x : Input) (h : blocked x = true) :
    AugmentBans.fixed (boundary x) (spell x.root false) ∈
      AugmentBans.names (boundary x) := by
  rw [name_iff,stem_eq]
  exact ⟨((blocked_iff x).mp h).1,((blocked_iff x).mp h).2,rfl⟩

def request (x : Input) (s : String) : Nominal.Request :=
  ⟨s,.neuter,NumberCase.directCase x.slot,1⟩

def target (x : Input) (it : Bool) := request x (trunk x.root it ++ "a")

def drafts (x : Input) : List (Bool × Nominal.Request) :=
  let i := !blocked x
  if admits x then [(i,request x (spell x.root i))] else []

def Granted (x : Input) (i : Bool) (m : Nominal.Request) :=
  Domain x ∧ (i = false ↔ x.focus = x.entity) ∧ m = target x i

theorem chosen (x : Input) (h : Domain x) (i : Bool) :
    i = (!blocked x) ↔ (i = false ↔ x.focus = x.entity) := by
  rw [← priority x h]
  cases i <;> cases blocked x <;> simp

theorem drafts_iff (x : Input) (i : Bool) (m : Nominal.Request) :
    (i,m) ∈ drafts x ↔ Granted x i m := by
  by_cases h : Domain x
  · simp only [drafts,admits_iff,h,if_true,stem_eq,List.mem_singleton,Prod.mk.injEq,
      Granted,true_and,← chosen x h,target]
    exact and_congr_right fun e => by rw [e]
  · simp [drafts,admits_iff,h,Granted]

def formation : Pass Input Bool Nominal.Request where
  accepts := Domain
  allows := Granted
  run := drafts
  checked := drafts_iff
  progress x := ⟨fun h => ⟨_,_,h,(chosen x h _).mp rfl,rfl⟩,
    fun ⟨_,_,h,_⟩ => h⟩

theorem parses (r : Root) (i : Bool) :
    Retroflex.base? (trunk r i ++ "a") = some (trunk r i) := by
  cases r <;> cases i <;> rfl

theorem safe : formation.Feeds (Nominal.grammar false) := by
  rintro x i m ⟨_,_,rfl⟩
  exact ⟨⟨_,(Nominal.parse_iff ..).mp (parses x.root i)⟩,Nat.zero_lt_one⟩

def grammar := formation.chain (Nominal.grammar false) safe

theorem trace_iff (x : Input) (i : Bool) (m : Nominal.Request)
    (n : Nominal.History) (w : String) :
    ((i,m,n),w) ∈ grammar.run x ↔ Granted x i m ∧ Nominal.Licenses m n w :=
  grammar.checked x (i,m,n) w

theorem continues {x : Input} {i : Bool} {m : Nominal.Request} (h : (i,m) ∈ drafts x) :
    ∃ n w, ((i,m,n),w) ∈ grammar.run x :=
  formation.continues (Nominal.grammar false) safe h

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem quantity {x : Input} {i : Bool} {m : Nominal.Request}
    {n : Nominal.History} {w : String} (h : ((i,m,n),w) ∈ grammar.run x) :
    StemLength.nasalRun (site x.root i) = true ↔ Naming x := by
  obtain ⟨⟨d,c,_⟩,_⟩ := (trace_iff ..).mp h
  rw [lengthens,c]
  refine ⟨fun e => ?_,fun a => a.1⟩
  rcases d.2.2 with a|a
  · exact a
  · exact (d.1 (e.symm.trans a.1)).elim

def surface (r : Root) (i : Bool) := trunk r i ++ "am"

theorem declined (x : Input) (i : Bool) :
    (Nominal.grammar false).outputs (target x i) = [surface x.root i] := by
  rw [Nominal.agreement]
  simp only [target,request,Grammar.Paradigm.count_forms (parses x.root i),surface]
  change Grammar.Paradigm.forms _ .neuter _ (NumberCase.toCount .singular) = [_ ++ "am"]
  rw [(Grammar.Paradigm.neuter_direct (trunk x.root i) x.slot .singular).2,
    (Retroflex.unchanged _).1,(Fruit.endings _).1]

theorem words (x : Input) (h : Domain x) :
    grammar.outputs x = [surface x.root (!blocked x)] := by
  rw [grammar,Pass.outputs_chain]
  change ((drafts x).map Prod.snd).flatMap _ = _
  simp [drafts,admits_iff,h,stem_eq]
  exact declined x (!blocked x)

theorem rejected (x : Input) (h : ¬Domain x) : grammar.outputs x = [] := by
  rw [grammar,Pass.outputs_chain]
  change ((drafts x).map Prod.snd).flatMap _ = _
  simp [drafts,admits_iff,h]

def Reading (x : Input) (w : String) :=
  x.entity ≠ x.event ∧ x.gender = .neut ∧
    ((Naming x ∧ w = onset x.root ++ "āntam") ∨
     (Sounding x ∧ w = onset x.root ++ "anitam"))

theorem surface_eq (r : Root) (i : Bool) :
    surface r i = onset r ++ (if i then "anitam" else "āntam") := by
  cases r <;> cases i <;> rfl

-- connects: Panini.Whole.KrtRole | Panini.Certified.AugmentBans | sound_complete | Distinguish the instrumental agent of sounding from the denotation of the name on the same lexical input.
-- connects: Panini.Certified.AugmentChoices | Panini.Certified.StemLength | sound_complete | An intervening i removes the jhal onset needed for lengthening before kit.
-- connects: Panini.Certified.StemLength | Panini.Whole.Nominal | sound_complete | The rebuilt aṅga and its effective exponent become the actual host of a direct neuter singular ending.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Reading x w := by
  by_cases h : Domain x
  · rw [words x h,List.mem_singleton,surface_eq]
    rcases h.2.2 with a|a
    · have k := (priority x h).mpr a.1
      have z : ¬ Sounding x := fun s => h.1 (a.1.symm.trans s.1)
      simp [Reading,h.1,h.2.1,k,a,z]
    · have k : blocked x ≠ true := fun b =>
        h.1 (((priority x h).mp b).symm.trans a.1)
      have z : ¬ Naming x := fun s => h.1 (s.1.symm.trans a.1)
      simp [Reading,h.1,h.2.1,Bool.eq_false_iff.mpr k,a,z]
  · rw [rejected x h]
    refine iff_of_false (List.not_mem_nil) ?_
    rintro ⟨ne,g,r⟩
    exact h ⟨ne,g,r.imp And.left And.left⟩

/-- Finite role and convention scans, one onset test and one acyclic
nominal continuation. Direct singular has one realization per slot. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 1 := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs]
  by_cases h : Domain x
  · rw [words x h]
    exact Nat.le_refl _
  · rw [rejected x h]
    exact Nat.zero_le _

def mind : Input :=
  {root := .svan,kind := .mind,entity := 3,event := 5,focus := 3,dependent := none}
def dark : Input := {mind with root := .dhvan,kind := .darkness}
def byActor (x : Input) : Input :=
  {x with focus := x.event,dependent := some (x.entity,.instr)}

theorem contrast :
    grammar.outputs mind = ["svāntam"] ∧
    grammar.outputs (byActor mind) = ["svanitam"] ∧
    grammar.outputs dark = ["dhvāntam"] ∧
    grammar.outputs (byActor dark) = ["dhvanitam"] := by decide +kernel

theorem controls :
    grammar.outputs {mind with kind := .darkness} = [] ∧
    grammar.outputs {byActor mind with dependent := some (3,.gen)} = [] ∧
    grammar.outputs {byActor dark with dependent := some (4,.instr)} = [] ∧
    grammar.outputs {byActor dark with gender := .masc} = [] ∧
    grammar.outputs {mind with event := 3} = [] ∧
    "svānitam" ∉ grammar.outputs (byActor mind) ∧
    "dhvantam" ∉ grammar.outputs dark := by decide +kernel

end Panini.Whole.NameAugment
