import Panini.Whole.Internal
import Panini.Whole.UniqueRow
import Panini.Whole.Parents

/-!
# Ordinary stems that meet at unchanged consonant boundaries

Each lexical analysis supplies a segmentation in SLP1, checked against
the unaccented IAST key. We use short-a stems with a consonant onset
from a restricted list. To keep the external suffix calculation
independent of special compound retroflexion, exclude r, ṣ, ṛ and ṝ
in this vocabulary. Further lexical changes, exceptions to ordinary
gender, aluk environments and special compound endings are outside
the domain.
-/

namespace Panini.Whole.CompoundText
open Batch Integration Grammar Nested
open Paradigm (Gender)

def consonants := "kgcjṭḍtdnpbmyvlśsh".toList

structure Piece where
  slp : String
  stem : String
  gender : Gender
  deriving DecidableEq, Repr

structure Lexicon where
  code : Token → String
  gender : Token → Gender

def word (l : Lexicon) (v : Token) : Piece := ⟨l.code v,v.stem,l.gender v⟩

def Short (s : String) := ∃ b, Nominal.BaseOf s b

def Good (x : Piece) :=
  Phonemes.slpToIAST? x.slp = some x.stem ∧ Short x.stem ∧
    (∃ c ∈ consonants, x.stem.data.head? = some c) ∧
    ∀ c ∈ x.stem.data, Retroflex.trigger c = false

def good (x : Piece) :=
  Phonemes.slpToIAST? x.slp == some x.stem && (Retroflex.base? x.stem).isSome &&
    x.stem.data.head?.any consonants.contains &&
    x.stem.data.all fun c => !Retroflex.trigger c

theorem good_iff (x : Piece) : good x = true ↔ Good x := by
  simp only [good,Good,Short,← Nominal.parse_iff,Bool.and_eq_true,beq_iff_eq,
    Option.isSome_iff_exists,List.all_eq_true,Bool.not_eq_true',and_assoc]
  cases x.stem.data.head? <;> simp

def append (x y : Piece) : Piece :=
  ⟨x.slp ++ y.slp,x.stem ++ y.stem,y.gender⟩

theorem codes {x y a b : String} (p : Phonemes.slpToIAST? x = some a)
    (q : Phonemes.slpToIAST? y = some b) : Phonemes.slpToIAST? (x ++ y) = some (a ++ b) := by
  have iff (s w : String) : Phonemes.slpToIAST? s = some w ↔
      ∃ xs, Phonemes.readSLP? s = some xs ∧ Nasal.spell xs = w := by
    cases h : Phonemes.readSLP? s <;> simp [Phonemes.slpToIAST?,h]
  simp only [iff] at p q ⊢
  obtain ⟨us,h,rfl⟩ := p
  obtain ⟨vs,k,rfl⟩ := q
  refine ⟨us ++ vs,?_,?_⟩
  · simp [Phonemes.readSLP?,String.data_append,List.mapM_append] at h k ⊢
    simp [h,k]
  · apply String.ext
    simp [Phonemes.spell_data,List.flatMap_append]

theorem short_append {s t : String} (a : Short s) (b : Short t) : Short (s ++ t) := by
  obtain ⟨x,h,i,m⟩ := a
  obtain ⟨y,j,k,n⟩ := b
  refine ⟨s ++ y,by simp [String.data_append,j],?_,?_⟩
  · rw [String.data_append]
    exact List.append_ne_nil_of_right_ne_nil _ k
  · intro c z
    rw [String.data_append,h,List.append_assoc] at z
    rcases List.mem_append.mp z with w|w
    · exact m c w
    rcases List.mem_append.mp w with w|w
    · obtain rfl := List.mem_singleton.mp w
      decide
    · exact n c w

theorem good_append {x y : Piece} (a : Good x) (b : Good y) : Good (append x y) := by
  refine ⟨codes a.1 b.1,short_append a.2.1 b.2.1,?_,?_⟩
  · obtain ⟨c,m,e⟩ := a.2.2.1
    refine ⟨c,m,?_⟩
    simp only [append,String.data_append,List.head?_append,e]
    rfl
  · intro c z
    rw [append,String.data_append] at z
    exact (List.mem_append.mp z).elim (a.2.2.2 c) (b.2.2.2 c)


def collect (key : Token → String) (xs : List Token) :=
  String.mk (xs.flatMap fun v => (key v).data)

def flat (l : Lexicon) (t : Tree) : Piece :=
  ⟨collect l.code t.tokens,collect Token.stem t.tokens,l.gender t.head⟩

theorem atomic (l : Lexicon) (v : Token) : flat l (.leaf v) = word l v := by
  simp [flat,word,collect,Tree.tokens,Tree.head]

theorem collect_append (key : Token → String) (a b : List Token) :
    collect key (a ++ b) = collect key a ++ collect key b := by
  apply String.ext
  simp [collect,List.flatMap_append]

theorem merge (l : Lexicon) (a b : Tree) :
    flat l (.node a b) = append (flat l a) (flat l b) := by
  simp [flat,Tree.tokens,Tree.head,collect_append,append]

def Vocabulary (l : Lexicon) (xs : List Token) := ∀ v ∈ xs, Good (word l v)

theorem pieces {l : Lexicon} {a b : Tree} :
    Vocabulary l (Tree.node a b).tokens ↔ Vocabulary l a.tokens ∧ Vocabulary l b.tokens := by
  simp only [Vocabulary,Tree.tokens,List.forall_mem_append]

theorem well_formed (l : Lexicon) (t : Tree) (v : Vocabulary l t.tokens) :
    Good (flat l t) := by
  induction t with
  | leaf a =>
    rw [atomic]
    exact v a List.mem_cons_self
  | node a b i j =>
    rw [merge]
    exact good_append (i (pieces.mp v).1) (j (pieces.mp v).2)

theorem flat_eq {l : Lexicon} {a b : Tree} (h : a.tokens = b.tokens) :
    flat l a = flat l b := by
  have v : a.head = b.head := by
    have e := congrArg List.getLast? h
    rw [last a,last b] at e
    simpa [List.getLast?_append] using e
  simp [flat,h,v]


def gender : Gender → B028.Gender
  | .masc => .masc
  | .neuter => .neuter

def atNode (x y : Piece) (a b : Tree) : Internal.Expansion :=
  {sounds := ⟨x.slp,y.slp,none⟩
   site := {left := x.stem,right := y.stem,n := a.head.number}
   number := b.head.number,left := gender x.gender,head := gender y.gender}

def edits (x y : Piece) (a b : Tree) :=
  Internal.run (atNode x y a b) [.join .tatpurusa [0,1]]

theorem edits_iff {x y : Piece} (i : Good x) (j : Good y) (a b : Tree) (m : Internal.Mode) :
    m ∈ edits x y a b ↔ m = .bare := by
  have v : Internal.Valid (atNode x y a b) := by
    refine ⟨⟨i.1,j.1⟩,?_⟩
    simp [Residual.Intrinsic,atNode]
  rw [edits,Internal.modes,and_iff_right v]
  cases m <;>
    simp [Internal.Mode.plan,Internal.Effect,Retention.Keep,Retention.Drop,
      Retention.Related,Certified.WordJoins.Relation,atNode]

theorem deletes {x y : Piece} (i : Good x) (j : Good y) (a b : Tree) :
    edits x y a b = [.bare] :=
  UniqueRow.singleton (Internal.nodup ..) (edits_iff i j a b)

def build (l : Lexicon) (u : Context) : Tree → Option Piece
  | .leaf v => if good (word l v) then some (word l v) else none
  | .node a b => do
    let x ← build l u a
    let y ← build l u b
    if eligible u a b && (edits x y a b).contains .bare then
      some (append x y)
    else none

theorem children (u : Context) (a b : Tree) :
    Licensed u (.node a b) ↔ Licensed u a ∧ Licensed u b ∧ Permitted u a b := by
  exact ⟨fun | .node x y m => ⟨x,y,m⟩,fun ⟨x,y,m⟩ => .node x y m⟩

-- connects: Panini.Whole.Nested | Panini.Whole.Internal | build_iff | At every tree depth the licensed order, right-head gender and both internal deletions preserve the flattened spelling and its two encodings.
theorem build_iff (l : Lexicon) (u : Context) (t : Tree) (z : Piece) :
    build l u t = some z ↔ Vocabulary l t.tokens ∧ Licensed u t ∧ z = flat l t := by
  induction t generalizing z with
  | leaf v =>
    by_cases h : Good (word l v) <;>
      simp [build,good_iff,h,Vocabulary,Tree.tokens,Licensed.leaf,atomic] <;> exact eq_comm
  | node a b i j =>
    rw [pieces,children,merge,build]
    cases p : build l u a with
    | none =>
      have n : ¬(Vocabulary l a.tokens ∧ Licensed u a) := by
        rintro ⟨v,k⟩
        have q := (i _).mpr ⟨v,k,rfl⟩
        rw [p] at q
        contradiction
      simp only [Option.bind_eq_bind,Option.bind,reduceCtorEq,false_iff]
      exact fun h => n ⟨h.1.1,h.2.1.1⟩
    | some x =>
      obtain ⟨va,ka,rfl⟩ := (i _).mp p
      cases q : build l u b with
      | none =>
        have n : ¬(Vocabulary l b.tokens ∧ Licensed u b) := by
          rintro ⟨v,k⟩
          have r := (j _).mpr ⟨v,k,rfl⟩
          rw [q] at r
          contradiction
        simp only [Option.bind_eq_bind,Option.bind,reduceCtorEq,false_iff]
        exact fun h => n ⟨h.1.2,h.2.1.2.1⟩
      | some y =>
        obtain ⟨vb,kb,rfl⟩ := (j _).mp q
        have e := deletes (well_formed l a va) (well_formed l b vb) a b
        by_cases m : Permitted u a b <;> simp [e,eligible_iff,m,va,vb,ka,kb] <;> exact eq_comm

end Panini.Whole.CompoundText
