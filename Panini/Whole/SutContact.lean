import Panini.Certified.VowelJunctions
import Panini.Whole.VerseJoin

/-!
# One insertion, several grounds

Assemble suṭ before a root-initial k from the preverb, the typed
intervening units and the actual root material. The caller supplies
the lexical and semantic analysis. No insertion position, target
form or winning rule is an input. Earlier preverb phonology is fixed.
We stop before later changes of the sibilant or a preceding nasal.
-/

namespace Panini.Whole.SutContact
open Certified Hiatus VowelJunctions
open Batch.B126 (Form Phone)

structure Frame where
  key : Option String
  pre : Form
  gap : List Intervening := []
  verb : Verb
  root : Form
  senses : List Sense
  actor : Actor := .other
  aim : Purpose := .other
  connected : Bool := true

inductive Cause where
  | ornament | gather | effort | reap | harm | scratch
  deriving DecidableEq, Repr

def number : Cause → Nat
  | .ornament => 137 | .gather => 138 | .effort => 139
  | .reap => 140 | .harm => 141 | .scratch => 142

def Frame.left (f : Frame) := f.pre ++ f.gap.flatMap Intervening.sounds

def frame (f : Frame) (i : Nat) (w : Form) : Sut :=
  ⟨f.key,f.pre,f.gap,f.verb,f.root,f.senses,f.actor,f.aim,f.connected,i,w⟩

def site (f : Frame) (r : Cause) (i : Nat) (w : Form) : Placement :=
  ⟨⟨6,1,number r⟩,frame f i w,.«ṭ»,.detached⟩

def position (f : Frame) (r : Cause) (i : Nat) (w : Form) :=
  if f.gap = [] then place (site f r i w) else intervene (site f r i w)

def Location (f : Frame) (i : Nat) (w : Form) :=
  f.connected = true ∧
  (f.gap ≠ [] → (∃ name, f.key = some name) ∧
    ∀ g ∈ f.gap, g = .augA ∨ ∃ xs, g = .redup xs) ∧
  ∃ tail, f.root = .p .k :: tail ∧
    i = f.pre.length + (f.gap.flatMap Intervening.sounds).length ∧
    w = f.pre ++ f.gap.flatMap Intervening.sounds ++ [.p .s,.p .k] ++ tail

theorem position_iff (f : Frame) (r : Cause) (i : Nat) (w : Form) :
    position f r i w = true ↔ Location f i w := by
  have lo : 136 ≤ number r := by cases r <;> decide
  have hi : number r < 158 := by cases r <;> decide
  unfold position
  split
  · rename_i e
    rw [exactPlacement.iff_spec]
    simp [Placed,Location,site,frame,lo,hi,e]
  · rename_i e
    rw [exactGap.iff_spec]
    simp [InterveningAllowed,Placed,Location,site,frame,lo,hi,e,and_assoc,and_left_comm,and_comm]

def request (s : Sut) : Cause → Bool
  | .ornament => ornament s | .gather => gather s | .effort => effort s
  | .reap => reap s | .harm => harm s | .scratch => scratch s

def Applicable (s : Sut) : Cause → Prop
  | .ornament => OrnamentSpec s | .gather => GatherSpec s | .effort => EffortSpec s
  | .reap => ReapSpec s | .harm => HarmSpec s | .scratch => ScratchSpec s

theorem local_iff (s : Sut) (r : Cause) :
    request s r = true ↔ Applicable s r := by
  cases r
  · exact exactOrnament.iff_spec _
  · exact exactGather.iff_spec _
  · exact exactEffort.iff_spec _
  · exact exactReap.iff_spec _
  · exact exactHarm.iff_spec _
  · exact exactScratch.iff_spec _

def verbFor : Cause → Verb
  | .ornament | .gather | .effort => .karoti
  | .reap | .harm | .scratch => .kirati

def Meaning (f : Frame) : Cause → Prop
  | .ornament => (f.key = some "sam" ∨ f.key = some "pari" ∨ f.key = some "upa") ∧
    Sense.ornament ∈ f.senses
  | .gather => (f.key = some "sam" ∨ f.key = some "pari" ∨ f.key = some "upa") ∧
    Sense.aggregate ∈ f.senses
  | .effort => f.key = some "upa" ∧
    (Sense.improve ∈ f.senses ∨ Sense.maintain ∈ f.senses ∨ Sense.modify ∈ f.senses ∨
      Sense.supplyOmission ∈ f.senses)
  | .reap => f.key = some "upa" ∧ Sense.harvesting ∈ f.senses
  | .harm => (f.key = some "upa" ∨ f.key = some "prati") ∧ Sense.harm ∈ f.senses
  | .scratch => f.key = some "apa" ∧ Sense.scratching ∈ f.senses ∧
    (f.actor = .quadruped ∨ f.actor = .bird) ∧
    (f.aim = .delight ∨ f.aim = .livelihood ∨ f.aim = .shelter)

theorem has_key (f : Frame) (r : Cause) (h : Meaning f r) : ∃ key, f.key = some key := by
  cases r <;> simp only [Meaning] at h
  · rcases h.1 with e|e|e <;> exact ⟨_,e⟩
  · rcases h.1 with e|e|e <;> exact ⟨_,e⟩
  · exact ⟨_,h.1⟩
  · exact ⟨_,h.1⟩
  · rcases h.1 with e|e <;> exact ⟨_,e⟩
  · exact ⟨_,h.1⟩

theorem applicable_iff (f : Frame) (i : Nat) (w : Form) (r : Cause) :
    Applicable (frame f i w) r ↔ Meaning f r ∧ Inserts (frame f i w) (verbFor r) := by
  cases r <;>
    simp [Applicable,Meaning,verbFor,OrnamentSpec,GatherSpec,EffortSpec,
      ReapSpec,HarmSpec,ScratchSpec,Three,frame,and_assoc,and_left_comm,and_comm]

def Valid (f : Frame) (r : Cause) (i : Nat) (w : Form) :=
  Meaning f r ∧ f.verb = verbFor r ∧ Location f i w

def accept (f : Frame) (r : Cause) (i : Nat) (w : Form) :=
  position f r i w && request (frame f i w) r

-- connects: Panini.Certified.Hiatus | Panini.Certified.VowelJunctions | accept_iff | The six lexical and semantic clauses apply at precisely the position licensed by the scope and intervention checks.
theorem accept_iff (f : Frame) (r : Cause) (i : Nat) (w : Form) :
    accept f r i w = true ↔ Valid f r i w := by
  rw [accept,Bool.and_eq_true,position_iff,local_iff,applicable_iff]
  constructor
  · exact fun h => ⟨h.2.1,h.2.2.2.1,h.1⟩
  · rintro ⟨m,v,loc⟩
    refine ⟨loc,m,loc.1,v,?_,loc.2.2⟩
    intro g hg
    exact (loc.2.1 (List.ne_nil_of_mem hg)).2 g hg

def insert (f : Frame) := f.left ++ (.p .s :: f.root)
def all : List Cause := [.ornament,.gather,.effort,.reap,.harm,.scratch]

def causes (f : Frame) :=
  all.filter fun r => accept f r f.left.length (insert f)

theorem forced {f : Frame} {r : Cause} {i : Nat} {w : Form} (h : Valid f r i w) :
    i = f.left.length ∧ w = insert f := by
  obtain ⟨tail,k,a,b⟩ := h.2.2.2.2
  simp [a,b,insert,Frame.left,k]

theorem causes_iff (f : Frame) (r : Cause) :
    r ∈ causes f ↔ ∃ i w, Valid f r i w := by
  rw [causes,List.mem_filter,and_iff_right (by cases r <;> decide : r ∈ all),accept_iff]
  constructor
  · exact fun h => ⟨_,_,h⟩
  · rintro ⟨i,w,h⟩
    obtain ⟨rfl,rfl⟩ := forced h
    exact h

def run (f : Frame) : List (Cause × Nat × Form) :=
  (causes f).map fun r => (r,f.left.length,insert f)

theorem sound_complete (f : Frame) (r : Cause) (i : Nat) (w : Form) :
    (r,i,w) ∈ run f ↔ Valid f r i w := by
  rw [run,List.mem_map]
  constructor
  · rintro ⟨t,h,e⟩
    cases e
    exact (accept_iff ..).mp (List.mem_filter.mp h).2
  · intro p
    obtain ⟨rfl,rfl⟩ := forced p
    exact ⟨_,(causes_iff ..).mpr ⟨_,_,p⟩,rfl⟩

theorem single_insertion {f : Frame} {r t : Cause} {i j : Nat} {w v : Form}
    (a : (r,i,w) ∈ run f) (b : (t,j,v) ∈ run f) : i = j ∧ w = v := by
  obtain ⟨d,e⟩ := forced ((sound_complete ..).mp a)
  obtain ⟨k,l⟩ := forced ((sound_complete ..).mp b)
  exact ⟨d.trans k.symm,e.trans l.symm⟩

theorem clean (f : Frame) : (causes f).Nodup :=
  List.Pairwise.filter _ (by decide : all.Nodup)

theorem bound (f : Frame) : (run f).length ≤ 3 := by
  let g (r : Cause) := decide (f.verb = verbFor r)
  let p (r : Cause) := accept f r f.left.length (insert f)
  have eq : causes f = (all.filter g).filter p := by
    rw [List.filter_filter]
    have both : (fun r => g r && p r) = p := by
      funext r
      cases a : p r with
      | false => simp
      | true =>
        have hit : g r = true := decide_eq_true ((accept_iff ..).mp a).2.1
        simp [hit]
    simp [Bool.and_comm,both,causes,p,g] at *
  have incl : (causes f).Sublist (all.filter g) := by
    rw [eq]
    exact List.filter_sublist
  have k : (all.filter g).length ≤ 3 := by
    unfold g
    cases f.verb <;> decide
  rw [run,List.length_map]
  exact Nat.le_trans incl.length_le k

def sample (gap : List Intervening) : Frame :=
  {key := some "upa", pre := [.p .u,.p .p,.p .a],gap,verb := .karoti,
   root := [.p .k,.p .a,.p .r,.p .o,.p .t,.p .i],
   senses := [.ornament,.aggregate,.maintain,.improve]}

theorem attained :
    causes (sample [.augA]) = [.ornament,.gather,.effort] ∧
    (run (sample [.augA])).length = 3 := by decide +kernel

theorem same_sounds :
    insert (sample [.augA]) = insert (sample [.other [.p .a]]) ∧
    run (sample [.other [.p .a]]) = [] ∧
    run (sample [.augA]) ≠ [] := by decide +kernel

theorem rejects_opaque (f : Frame) (xs : Form) (bad : Intervening.other xs ∈ f.gap) :
    run f = [] := by
  apply Classical.byContradiction
  intro q
  obtain ⟨⟨r,i,w⟩,k⟩ := List.exists_mem_of_ne_nil _ q
  have a := (sound_complete ..).mp k
  have t := (a.2.2.2.1 (List.ne_nil_of_mem bad)).2 _ bad
  simp at t

def bird (a : Actor) (p : Purpose) : Frame :=
  {key := some "apa",pre := [.p .a,.p .p,.p .a],verb := .kirati,
   root := [.p .k,.p .i,.p .r,.p .a,.p .t,.p .e],
   senses := [.scratching],actor := a,aim := p}

-- connects: Panini.Whole.VerseJoin | Panini.Certified.VowelJunctions | scratch_iff | Applying the shared six-clause procedure recovers the exact actor and purpose condition of the earlier recitation derivation.
theorem scratch_iff (a : Actor) (p : Purpose) :
    Cause.scratch ∈ causes (bird a p) ↔ VerseJoin.Special a p := by
  rw [← VerseJoin.insertion_iff,causes,List.mem_filter,
    and_iff_right (by decide : Cause.scratch ∈ all)]
  rfl

end Panini.Whole.SutContact
