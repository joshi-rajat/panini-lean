import Panini.Whole.NityaGrammar

/-!
# What a written repetition identifies

Keep only the distinctions visible in this closed vocabulary.
The numerical ranks, comparison frame within the comparative,
and number and lengths of actions are absent from the code.
-/

namespace Panini.Whole.Nitya
open Batch Certified
open B018 (Pada)

inductive Level where
  | bare | more | most
  deriving DecidableEq, Repr

def level : Option Scale → Level
  | none => .bare
  | some s => if s.frame = .unmarked then .most else .more

def tailText : Level → List String
  | .bare => []
  | .more => ["tarām"]
  | .most => ["tamām"]

theorem tail_eq (s : Option Scale) : tailText (level s) = outer s := by
  cases s with
  | none => rfl
  | some s => cases h : s.frame <;> simp [level,outer,tailText,written,h]

structure Code where
  root : Root
  pada : Pada
  degree : Level
  deriving DecidableEq, Repr

def spell (c : Code) := said (word c.root c.pada) (tailText c.degree)

def codes : List Code :=
  [Root.cook,.talk].flatMap fun r =>
    (if r = .cook then [Pada.parasmai,.atmane] else [.parasmai]).flatMap fun p =>
      [Level.bare,.more,.most].map (Code.mk r p)

def read (w : String) := codes.find? fun c => w == spell c

theorem valid (c : Code) : c ∈ codes ↔ c.root = .cook ∨ c.pada = .parasmai := by
  obtain ⟨r,p,d⟩ := c
  cases r <;> cases p <;> cases d <;> decide

theorem inverse (c : Code) (h : c ∈ codes) : read (spell c) = some c := by
  rw [valid] at h
  obtain ⟨r,p,d⟩ := c
  cases r <;> cases p <;> cases d <;> first | decide | simp at h

theorem reader (w : String) (c : Code) :
    read w = some c ↔ c ∈ codes ∧ w = spell c := by
  constructor
  · intro h
    exact ⟨List.mem_of_find?_eq_some h,eq_of_beq (List.find?_some (p := fun b => w == spell b) h)⟩
  · rintro ⟨h,rfl⟩
    exact inverse _ h

def code (x : Request) (p : Pada) : Code := ⟨x.story.event.root,p,level x.scale⟩

theorem supported (x : Request) (p : Pada) (h : Permits x.story.event p) :
    code x p ∈ codes := by
  rw [valid]
  cases p
  · exact .inr rfl
  · exact .inl h.1

theorem value (x : Request) (p : Pada) : spell (code x p) = output x p := by
  simp [code,spell,tail_eq,output,base]

theorem recover (x : Request) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔
      Applicable x ∧ Permits x.story.event t.pada ∧
      t = expected x t.pada ∧ read w = some (code x t.pada) := by
  rw [exact,evidence,reader,value]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,supported _ _ b,d⟩,
         fun ⟨a,b,c,_,d⟩ => ⟨a,b,c,d⟩⟩

theorem distinguish (x y : Request) (t u : Trace) (w z : String)
    (h : (t,w) ∈ run x) (j : (u,z) ∈ run y) :
    w = z ↔ x.story.event.root = y.story.event.root ∧ t.pada = u.pada ∧
      level x.scale = level y.scale := by
  have f := ((recover ..).mp h).2.2.2
  have g := ((recover ..).mp j).2.2.2
  constructor
  · rintro rfl
    simpa only [code,Code.mk.injEq] using Option.some.inj (f.symm.trans g)
  · intro a
    have k : code x t.pada = code y u.pada := by simpa [code] using a
    rw [((reader ..).mp f).2,((reader ..).mp g).2,k]

theorem unique_history (x : Request) (w : String) {t u : Trace}
    (h : (t,w) ∈ run x) (j : (u,w) ∈ run x) : t = u := by
  have m := ((distinguish _ _ _ _ _ _ h j).mp rfl).2.1
  exact ((recover ..).mp h).2.2.1.trans
    ((congrArg (expected x) m).trans ((recover ..).mp j).2.2.1.symm)

end Panini.Whole.Nitya
