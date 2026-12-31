import Panini.Certified.Relations
import Panini.Certified.AgentNouns
import Panini.Certified.KrtFormation
import Panini.Derivation.VerbalCompound
import Panini.Whole.Nominal

/-!
# When can a blessing give śatruhaḥ?

One bare han, a human agent and a candidate śatru in the same action.
The agent's ranking of intended attainments by this act determines the
object. A wish *about* that agent and act belongs to the utterer. Even a
matching blessing cannot rescue a subordinate goal. Conversely a high
rank alone cannot distinguish the blessing from the plain description.

Kāśikā 3.2.49 after timihaḥ gives śatruhaḥ, then asks āśiṣi iti kim?
and gives śatrughātaḥ. Nyāsa opens with the agent in whom a blessing
is understood. Bālamanoramā on śatrughāta explains the return of aṇ.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.2.49.htm
Nyāsa 3.2.1 on the technical object explicitly points to 1.4.49.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.1.htm
Kāśikā 1.4.49 on the actor's own aim and the comparison with subsidiary
aims, and 1.4.54 on independence in the presentation of this action.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.49.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.54.htm
For an isolated citation with only intrinsic nominal content assume the
first case as in Kāśikā 2.3.46. The last short a takes the ordinary
masculine endings at pause, with the compound interior already prepared.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.46.htm

An actor ID may denote a group. The supplied count refers to this head.
We restrict the scene to direct dependence of the target on that actor
and use positive maxima, including ties, as in Certified.Relations. Only
intended objects, with no competing designation, enter this window. The
record of blessings for this utterance is taken as complete. We borrow
the Wish record alone from KrtFormation. No vun choice is involved.

This extends VerbalCompound upstream of its supplied role and downstream
of both of its short-a stems. No other nouns, past readings, preverbs,
finite tense or voice, inner case realization, accents or external joins.
The dual and plural below are predictions. Only the singular pair is
compared with the cited passage. All input scans are over finite lists.
The two passes have a fixed order and produce at most one history.
-/

namespace Panini.Whole.SlayWitness

open Batch Certified Derivation Integration
open B063 (Count)

structure Input where
  scene : B015.Scene
  actor : Nat
  enemy : Nat
  rank : Nat → Relations.Scale
  utterer : Nat
  act : Nat
  wishes : List KrtFormation.Wish
  count : Nat

/-- Independent evidence for this restricted intended object. -/
def Goal (x : Input) :=
  (x.actor,x.enemy) ∈ x.scene.controls ∧
  x.actor ∈ x.scene.participants ∧ (∀ y, (y,x.actor) ∉ x.scene.controls) ∧
  x.enemy ∈ x.scene.participants ∧ 0 < x.rank x.actor x.enemy ∧
  ∀ z ∈ x.scene.participants, x.rank x.actor z ≤ x.rank x.actor x.enemy

def Blessing (x : Input) :=
  ∃ w ∈ x.wishes, w.speaker = x.utterer ∧ w.actor = x.actor ∧ w.act = x.act

def Domain (x : Input) := Goal x ∧ 0 < x.count

def aim (x : Input) : Relations.Aim :=
  ⟨⟨x.scene,x.enemy,[.karman]⟩,x.actor,x.rank⟩

def role (x : Input) : B043.Role :=
  if x.scene.controls.contains (x.actor,x.enemy) && Relations.wanted (aim x)
  then .object else .other

theorem role_iff (x : Input) : role x = .object ↔ Goal x := by
  simp [role, List.contains_iff_mem, Relations.exactGoal.iff_spec,
    Relations.wantedSpec, Relations.Principal, Relations.Maximal, aim, Goal,
    Nat.pos_iff_ne_zero, and_assoc]

def context (x : Input) : AgentNouns.Frame :=
  {base := .root "han", last := "n", word := "śatru"
   link := if role x = .object then .object else .otherSup
   traits := if x.wishes.any (fun w =>
      w.speaker == x.utterer && w.actor == x.actor && w.act == x.act)
     then [.human,.blessing] else [.human]}

def special (x : Input) := AgentNouns.wish (AgentNouns.attach (context x) "ḍa")

-- connects: Panini.Certified.Relations | Panini.Certified.AgentNouns | special_iff | Only the designated object and matching utterance together supply the marked ḍa grant.
theorem special_iff (x : Input) : special x = true ↔ Goal x ∧ Blessing x := by
  have formed : AgentNouns.Takes (AgentNouns.attach (context x) "ḍa") "ḍa" :=
    ⟨_,rfl,(AgentNouns.formation_iff ..).mpr rfl⟩
  rw [special, AgentNouns.exactWish.iff_spec, AgentNouns.WishSpec]
  simp only [formed, and_true]
  simp only [AgentNouns.attach, AgentNouns.Object, AgentNouns.Plain]
  have wishes : x.wishes.any (fun w =>
      w.speaker == x.utterer && w.actor == x.actor && w.act == x.act) = true ↔
      Blessing x := by simp [Blessing, List.any_eq_true, and_assoc]
  by_cases g : Goal x <;> by_cases b : Blessing x <;>
    simp [context, role_iff, wishes, g, b]

def query (x : Input) : VerbalCompound.Query :=
  ⟨.satru, if special x then .wish else .agent .ordinaryHuman, role x, .bare⟩

def path (b : Bool) : VerbalCompound.Path := if b then .da else .an
def base (b : Bool) : String := if b then "śatruh" else "śatrughāt"
def stem (b : Bool) := base b ++ "a"

-- connects: Panini.Certified.AgentNouns | Panini.Derivation.VerbalCompound | precedence | The blessing displaces plain aṇ only with object evidence. Failure of that evidence shuts both paths.
theorem precedence (x : Input) :
    VerbalCompound.select (query x) =
      if role x = .object then [path (special x)] else [] := by
  by_cases h : role x = .object
  · rw [if_pos h, query, h]
    cases special x with
    | true => rfl
    | false =>
      change VerbalCompound.agent .satru .ordinaryHuman = [.an]
      rw [VerbalCompound.human_baseline]
      decide
  · rw [if_neg h]
    exact Classical.byContradiction fun bad => h (VerbalCompound.object_required _ bad)

theorem written (x : Input) :
    VerbalCompound.spell (query x) (path (special x)) = stem (special x) := by
  unfold query
  cases special x <;> rfl

def Reading (x : Input) (b : Bool) := b = true ↔ Blessing x

theorem reading_iff (x : Input) (g : Goal x) (b : Bool) :
    Reading x b ↔ b = special x := by
  have h : special x = true ↔ Blessing x := by simp [special_iff, g]
  rw [Reading, ← h]
  cases b <;> cases special x <;> decide

def request (b : Bool) (k : Nat) : Nominal.Request := ⟨stem b,.masc,.nom,k⟩

def prepare (x : Input) : List (VerbalCompound.Path × Nominal.Request) :=
  if 0 < x.count then
    (VerbalCompound.derive (query x)).map fun (p,s) => (p,⟨s,.masc,.nom,x.count⟩)
  else []

def Issued (x : Input) (p : VerbalCompound.Path) (q : Nominal.Request) :=
  Domain x ∧ ∃ b, Reading x b ∧ p = path b ∧ q = request b x.count

theorem one (x : Input) (h : Domain x) :
    prepare x = [(path (special x),request (special x) x.count)] := by
  rw [prepare,if_pos h.2,VerbalCompound.derive,precedence,
    if_pos ((role_iff x).mpr h.1),List.map_singleton,written]
  rfl

theorem none (x : Input) (h : ¬ Domain x) : prepare x = [] := by
  by_cases n : 0 < x.count
  · have g : role x ≠ .object := fun e => h ⟨(role_iff x).mp e,n⟩
    rw [prepare,if_pos n,VerbalCompound.derive,precedence,if_neg g]
    rfl
  · exact if_neg n

theorem prepare_iff (x : Input) (p : VerbalCompound.Path) (q : Nominal.Request) :
    (p,q) ∈ prepare x ↔ Issued x p q := by
  by_cases h : Domain x
  · simp [one x h, Issued, h, reading_iff x h.1]
  · simp [none x h, Issued, h]

def compounds : Pass Input VerbalCompound.Path Nominal.Request where
  accepts := Domain
  allows := Issued
  run := prepare
  checked := prepare_iff
  progress x :=
    ⟨fun h => ⟨_,_,h,_,(reading_iff x h.1 _).mpr rfl,rfl,rfl⟩,
      fun ⟨_,_,h,_⟩ => h⟩

theorem parsed (b : Bool) : Retroflex.base? (stem b) = some (base b) := by
  cases b <;> decide

theorem feeds : compounds.Feeds (Nominal.grammar true) := by
  rintro x p q ⟨h,b,_,_,rfl⟩
  exact ⟨⟨_,(Nominal.parse_iff ..).mp (parsed b)⟩,h.2⟩

def grammar := compounds.chain (Nominal.grammar true) feeds

-- connects: Panini.Derivation.VerbalCompound | Panini.Whole.Nominal | sound_complete | Every retained path issues its actual spelled stem and carries a licensed attachment, resolution and pause history.
theorem sound_complete (x : Input) (p : VerbalCompound.Path) (q : Nominal.Request)
    (t : Nominal.History) (w : String) :
    ((p,q,t),w) ∈ grammar.run x ↔ Issued x p q ∧ Nominal.Licenses q t w :=
  grammar.checked x (p,q,t) w

theorem continues {x : Input} {p : VerbalCompound.Path} {q : Nominal.Request}
    (h : (p,q) ∈ prepare x) : ∃ t w, ((p,q,t),w) ∈ grammar.run x :=
  compounds.continues _ feeds h

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

def form (b : Bool) (n : Count) :=
  base b ++ match n with | .sg => "aḥ" | .du => "au" | .pl => "āḥ"

theorem singleton (x : Input) (h : Domain x) (n : Count) (k : Nominal.Numbered x.count n) :
    grammar.outputs x = [form (special x) n] := by
  have hx : compounds.outputs x = [request (special x) x.count] := by
    change (prepare x).map Prod.snd = _
    rw [one x h]
    rfl
  rw [grammar, Pass.outputs_chain, hx, List.flatMap_singleton, Nominal.agreement]
  change (Grammar.Paradigm.derive? (stem (special x)) .masc .nom x.count).getD [] = _
  simp only [Grammar.Paradigm.derive?, parsed, (Nominal.column _ _).mpr k,
    Option.bind_eq_bind, Option.bind_some]
  cases special x <;> cases n <;> rfl

theorem number_exists (x : Input) (h : Domain x) : ∃ n, Nominal.Numbered x.count n := by
  cases e : NumberCase.number? x.count with
  | none => exact False.elim (Nat.ne_of_gt h.2 ((NumberCase.count_iff _).1.mp e))
  | some n => exact ⟨n,(Nominal.column ..).mp e⟩

theorem empty (x : Input) (h : ¬ Domain x) : grammar.run x = [] :=
  Classical.byContradiction fun ne => h ((progress x).mp ne)

theorem bound (x : Input) : (grammar.run x).length ≤ 1 := by
  by_cases h : Domain x
  · obtain ⟨n,k⟩ := number_exists x h
    rw [← List.length_map (f := Prod.snd), ← Pass.outputs, singleton x h n k]
    exact Nat.le_refl 1
  · rw [empty x h]
    decide

-- connects: Panini.Certified.Relations | Panini.Whole.Nominal | words_iff | The actor's positive maximum and the speaker's discourse resolve the two bases before nominal number and pause.
theorem words_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Domain x ∧
      ∃ b n, Reading x b ∧ Nominal.Numbered x.count n ∧ w = form b n := by
  constructor
  · intro hw
    have h : Domain x := (progress x).mp (fun e => by simp [Pass.outputs,e] at hw)
    obtain ⟨n,k⟩ := number_exists x h
    rw [singleton x h n k,List.mem_singleton] at hw
    exact ⟨h,_,n,(reading_iff x h.1 _).mpr rfl,k,hw⟩
  · rintro ⟨h,b,n,r,k,rfl⟩
    rw [singleton x h n k,(reading_iff x h.1 b).mp r]
    exact List.mem_singleton_self _

theorem distinct (b c : Bool) (n m : Count) :
    form b n = form c m ↔ b = c ∧ n = m := by
  cases b <;> cases c <;> cases n <;> cases m <;> decide

/-- At pause, the citation recovers both the reading and the number
class. A plural cannot recover the exact cardinality. -/
theorem recover (x : Input) (b : Bool) (n : Count) :
    form b n ∈ grammar.outputs x ↔
      Domain x ∧ Reading x b ∧ Nominal.Numbered x.count n := by
  rw [words_iff]
  constructor
  · rintro ⟨h,c,m,r,k,e⟩
    obtain ⟨rfl,rfl⟩ := (distinct ..).mp e
    exact ⟨h,r,k⟩
  · exact fun ⟨h,r,k⟩ => ⟨h,b,n,r,k,rfl⟩

def exampleScene : Input :=
  {scene := ⟨[1,2,3],[(1,2),(1,3)],[],[]⟩, actor := 1, enemy := 2
   rank := fun _ y => if y = 2 then 2 else 1
   utterer := 4, act := 17, wishes := [⟨4,1,17⟩], count := 1}

/-- Kāśikā 3.2.49, the paired singular attestations. -/
theorem cited :
    grammar.outputs exampleScene = ["śatruhaḥ"] ∧
    grammar.outputs {exampleScene with wishes := []} = ["śatrughātaḥ"] :=
  ⟨rfl,rfl⟩

theorem predictions :
    grammar.outputs {exampleScene with count := 2} = ["śatruhau"] ∧
    grammar.outputs {exampleScene with count := 4} = ["śatruhāḥ"] ∧
    grammar.outputs {exampleScene with wishes := [], count := 2} = ["śatrughātau"] ∧
    grammar.outputs {exampleScene with wishes := [], count := 4} = ["śatrughātāḥ"] :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- One event mismatch restores the ordinary reading. In the second
control the speaker ranks the enemy first and the actor favors 3. -/
theorem controls :
    grammar.outputs {exampleScene with wishes := [⟨4,1,18⟩]} = ["śatrughātaḥ"] ∧
    grammar.outputs {exampleScene with
      rank := fun a y => if a = 4 then exampleScene.rank a y else y} = [] ∧
    grammar.outputs {exampleScene with
      scene := ⟨[1,2,3],[(1,2),(1,3),(3,1)],[],[]⟩} = [] ∧
    grammar.outputs {exampleScene with count := 0} = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

end Panini.Whole.SlayWitness
