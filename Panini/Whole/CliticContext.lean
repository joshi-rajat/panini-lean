import Panini.Whole.Headings
import Panini.Whole.PersonalReader

/-!
# The four short substitutes and their common position test

The right context and syntactic links are supplied. The effective
left context is computed from raw occurrences. Case and number on
the target come from the derivation, with the full overt suffix.
-/

namespace Panini.Whole.Clitic
open Batch Certified SentenceAccent
open B183 (Contour)
open Personal (Cell)

structure Context where
  prior : List Calls.Prior := []
  following : List Word := []
  opening : Opening := .internal
  anaphoric : Bool := false

def vibhakti : B063.Case → Case
  | .nom => .nominative | .acc => .accusative | .instr => .instrumental
  | .dat => .dative | .abl => .ablative | .gen => .genitive | .loc => .locative

def head (x : Cell) : Word :=
  {key := Personal.key x.person,kind := .sup,vibhakti := vibhakti x.row,
   number := Calls.number x.number,audible := !(Personal.edge x).sounds.isEmpty}

def target (x : Cell) : Repetition.Finite.Description := ⟨head x,0,[]⟩

def frame (c : Context) (x : Cell) (left : List Word) : Frame :=
  {head := head x,left := left,right := c.following,opening := c.opening,
   anaphoric := c.anaphoric}

def useFrame (c : Context) (x : Cell) := frame c x (Calls.bare c.prior)

theorem effective (c : Context) (x : Cell) (ws : List Word) :
    (∃ vs, Calls.Valid (target x) [] c.prior vs ∧ Calls.effective c.prior vs = ws) ↔
    ws = Calls.bare c.prior := Headings.ordinary (target x) rfl _ _

def InScope (c : Context) (ws : List Word) :=
  c.opening = .internal ∧ ws ≠ []

def Eligible (x : Cell) :=
  x.row = .gen ∨ x.row = .dat ∨ x.row = .acc

theorem occurs (c : Context) (x : Cell) (ws : List Word) :
    Slot (frame c x ws) ↔ InScope c ws := by
  have p := (Personal.spoken x).2
  have k : Personal.key x.person = "yuṣmad" ∨ Personal.key x.person = "asmad" := by
    cases x.person <;> decide
  have a : (frame c x ws).head.audible = true := by simp [frame,head,p]
  rw [Slot,and_iff_left (show (frame c x ws).head.kind = .sup ∧ _ from ⟨rfl,a,k⟩)]
  cases ws <;> simp [Interior,InScope,frame]

theorem conditions (c : Context) (x : Cell) (ws : List Word) :
    Proper (frame c x ws) ↔ InScope c ws ∧ Eligible x := by
  rw [Proper,occurs]
  apply and_congr_right'
  simp only [Eligible,frame,head]
  cases x.row <;> simp [vibhakti]

abbrev Form := String × Contour

def substitute (x : Cell) : Form :=
  let word := match x.number with
  | .du => B169.paired x.person "vām" "nau"
  | .pl => B169.paired x.person "vas" "nas"
  | .sg => if x.row = .acc then B169.paired x.person "tvā" "mā"
           else B169.paired x.person "te" "me"
  (word,[.anudatta])

theorem rules (q : Pronoun) :
    anyShort q = true ↔ Two q ∨ Many q ∨ Singular q ∨ ObjectForm q := by
  simp [anyShort,exactDual.iff_spec,exactPlural.iff_spec,exactSingular.iff_spec,
    exactAccusative.iff_spec,or_assoc]

theorem choice (c : Context) (x : Cell) (ws : List Word) (w y : Form) :
    anyShort ⟨frame c x ws,w,y⟩ = true ↔
      InScope c ws ∧ Eligible x ∧ y = substitute x := by
  rw [rules]
  simp only [Two,Many,Singular,ObjectForm,occurs]
  obtain ⟨p,d,n⟩ := x
  cases p <;> cases d <;> cases n <;>
    simp [Substituted,frame,head,Personal.key,B169.original,Calls.number,vibhakti,
      Eligible,substitute,B169.paired] <;> decide


def location (x : Cell) := match x.number with
  | .du => 20
  | .pl => 21
  | .sg => if x.row = B063.Case.acc then 23 else 22

def short (f : Frame) (x : Cell) (w : Form) :=
  anyShort ⟨f,w,substitute x⟩ &&
    Headings.imposed (location x) f [.udatta] == some (substitute x).2

theorem short_iff (c : Context) (x : Cell) (ws : List Word) (w : Form) :
    short (frame c x ws) x w = true ↔ InScope c ws ∧ Eligible x := by
  have j : 19 ≤ location x ∧ location x ≤ 68 := by
    unfold location
    cases x.number <;> simp <;> split <;> decide
  have k : Interior (frame c x ws) ↔ InScope c ws := by
    cases ws <;> simp [Interior,InScope,frame]
  have l : Low ⟨frame c x ws,[.udatta],(substitute x).2⟩ := by simp [Low,substitute]
  rw [short,Bool.and_eq_true,choice,beq_iff_eq]
  refine ⟨fun g => ⟨g.1.1,g.1.2.1⟩,fun g => ⟨⟨g.1,g.2,rfl⟩,?_⟩⟩
  exact (Headings.applies _ j.1 j.2 ⟨_,_,_⟩).mpr ⟨k.mpr g.1,l⟩

def barred (f : Frame) (w : Form) :=
  keepFull joined ⟨f,w,w⟩ || keepFull knows ⟨f,w,w⟩

def giveChoice (f : Frame) (w : Form) := optionalFull ⟨f,w,w⟩

def Block (f : Frame) := Joined f ∨ Knows f
def AlsoFull (f : Frame) := AfterNom f ∧ f.anaphoric = false

theorem barred_iff (f : Frame) (w : Form) :
    barred f w = true ↔ Proper f ∧ Block f := by
  simp [barred,exactParticleBlock.iff_spec,exactKnowledge.iff_spec,ParticleBlock,
    KnowledgeBlock,Block,and_or_left]

theorem optional_iff (f : Frame) (w : Form) :
    giveChoice f w = true ↔ Proper f ∧ ¬Block f ∧ AlsoFull f := by
  simp [giveChoice,exactAfterNom.iff_spec,MayKeep,Block,AlsoFull,and_assoc,
    and_left_comm,and_comm]


/-- Record false for keeping the original word and true for the
whole-word replacement. Prohibitions have priority over the option. -/
def branch (f : Frame) (x : Cell) (w : Form) :=
  if short f x w && !barred f w then
    if giveChoice f w then [true,false] else [true]
  else [false]

def Can (f : Frame) := Proper f ∧ ¬ Block f

def Permitted (f : Frame) (b : Bool) :=
  if b then Can f else ¬ Can f ∨ AlsoFull f

theorem branch_iff (c : Context) (x : Cell) (ws : List Word) (w : Form) (b : Bool) :
    b ∈ branch (frame c x ws) x w ↔ Permitted (frame c x ws) b := by
  have j : (short (frame c x ws) x w && !barred (frame c x ws) w) = true ↔
      Can (frame c x ws) := by
    simp only [Bool.and_eq_true,short_iff,Bool.not_eq_true',← Bool.not_eq_true,
      barred_iff,Can,conditions]
    exact ⟨fun ⟨u,v⟩ => ⟨u,fun e => v ⟨u,e⟩⟩,fun ⟨u,v⟩ => ⟨u,fun e => v e.2⟩⟩
  rw [branch]
  split
  · rename_i h
    have k := j.mp h
    have a : giveChoice (frame c x ws) w = true ↔ AlsoFull (frame c x ws) := by
      rw [optional_iff,and_iff_right k.1,and_iff_right k.2]
    split <;> rename_i g
    · cases b <;> simp [Permitted,k,a.mp g]
    · cases b <;> simp [Permitted,k,mt a.mpr g]
  · rename_i h
    cases b <;> simp [Permitted,mt j.mpr h]

theorem decisions (f : Frame) (x : Cell) (w : Form) :
    (branch f x w).Nodup ∧ 1 ≤ (branch f x w).length ∧ (branch f x w).length ≤ 2 := by
  unfold branch
  split
  · split <;> decide
  · decide

end Panini.Whole.Clitic
