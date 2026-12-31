import Panini.Certified.Diminutives
import Panini.Certified.StemOptions
import Panini.Whole.Pass

/-!
# A selected referent, comparison names and collective names in 5.3

These are derivations of marked forms. The caller supplies the interpreted
lexemes, intended comparisons, facts about copies and naming, role of an
image, membership of the open devapathādi class, and morphological analysis
of compounds. Selection is a separate expression. Its optional composition
with a comparison asks which member of this group is described by a given
simile. The shared referent has to be found in the data. There is no claim
that an interrogative affix governs the suffix of the comparison.

Readings follow Certified.Diminutives, including the Kāśikā restriction
to jāti for many and the separate options of akac and no derivation.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.93.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.94.htm

Nyāsa on 101 motivates taking the special iva grants ahead of ordinary
kan, even for a copy or name. Retain separate lexical readings at equal
priority (including uras in both lists), merge coincident suffixes and
keep both explicitly allowed outcomes on ekaśālā. For the overlap of
kapi with 108, follow the explicit example of the monkey on a standard
under 100. The resolution is scoped to these readings, with no philological
claim about other disputed overlaps of gaṇas or inconsistent input facts.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.101.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.100.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.108.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/03/

The history of the *surviving* kan controls lup. Kāśikā on 98 and
Bālamanoramā on 99 distinguish name from replica. Where both readings
are supplied they are separate analyses of the same description.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.98.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.99.htm

No shortness, attenuation (91), reproach (95), general inflection, accent,
marker deletion or free paraphrase outside the specified options.
-/

namespace Panini.Whole.Replica

open Panini.Certified.Diminutives
open Panini.Certified
open Panini.Batch

/-- Distinct lexical outcomes. The nipātana dravya records more than yat. -/
inductive Special where
  | DhaNy | Dha | yat | dravya | cha | aN | Thak | Thac | Ikak | thAl
  deriving DecidableEq, Repr

def inventory : List Special :=
  [.DhaNy, .Dha, .yat, .dravya, .cha, .aN, .Thak, .Thac, .Ikak, .thAl]

theorem listed (a : Special) : a ∈ inventory := by cases a <;> decide

def Lexical (x : Likeness) (a : Special) : Prop :=
  Iva x ∧ match a with
  | .DhaNy => x.word = "vasti"
  | .Dha => x.word = "śilā"
  | .yat => x.word ∈ branches
  | .dravya => x.word = "dru" ∧ x.human ∧ x.worthy
  | .cha => x.word = "kuśāgra" ∨
      ∃ r, x.compound = .wholeCompared r ∧ r ≠ x.outerRelation
  | .aN => x.word ∈ gravel
  | .Thak => x.word ∈ fingers ∨ x.word = "ekaśālā"
  | .Thac => x.word = "ekaśālā"
  | .Ikak => x.word = "karka" ∨ x.word = "lohita"
  | .thAl => x.vedic ∧ (x.word = "pratna" ∨ x.word = "pūrva" ∨
      x.word = "viśva" ∨ x.word = "ima")

def tryLex (x : Likeness) : Special → Bool
  | .DhaNy => run (forModels ["vasti"] [.DhaNy]) ⟨x,.DhaNy⟩
  | .Dha => run (forModels ["śilā"] [.Dha]) ⟨x,.Dha⟩
  | .yat => run (forModels branches [.yat]) ⟨x,.yat⟩
  | .dravya => run promising ⟨x,.yat,"dravya"⟩
  | .cha => run (forModels ["kuśāgra"] [.cha]) ⟨x,.cha⟩ || run further ⟨x,.cha⟩
  | .aN => run (forModels gravel [.aN]) ⟨x,.aN⟩
  | .Thak => run (forModels fingers [.Thak]) ⟨x,.Thak⟩ ||
      run (forModels ["ekaśālā"] [.Thac,.Thak]) ⟨x,.Thak⟩
  | .Thac => run (forModels ["ekaśālā"] [.Thac,.Thak]) ⟨x,.Thac⟩
  | .Ikak => run (forModels ["karka","lohita"] [.Ikak]) ⟨x,.Ikak⟩
  | .thAl => run vedicModels ⟨x,.thAl⟩

theorem tryLex_iff (x : Likeness) (a : Special) : tryLex x a ↔ Lexical x a := by
  cases a with
  | DhaNy => simp [tryLex, exactVasti.iff_spec, vastiSpec, Lexical]
  | Dha => simp [tryLex, exactStone.iff_spec, stoneSpec, Lexical]
  | yat =>
    rw [tryLex, exactBranches.iff_spec]
    simp [branchSpec, Lexical, branches]
  | dravya => simp [tryLex, exactDravya.iff_spec, promisingSpec, Lexical]
  | cha => simp [tryLex, exactPoint.iff_spec, exactFurther.iff_spec, pointSpec,
      furtherSpec, Lexical, and_or_left]
  | aN =>
    rw [tryLex, exactGravel.iff_spec]
    simp [gravelSpec, Lexical, gravel]
  | Thak =>
    rw [tryLex, Bool.or_eq_true, exactFingers.iff_spec, exactHall.iff_spec]
    simp [hallSpec, fingerSpec, Lexical, fingers, and_or_left]
  | Thac => simp [tryLex, exactHall.iff_spec, hallSpec, Lexical]
  | Ikak => simp [tryLex, exactIkak.iff_spec, paleSpec, Lexical]
  | thAl => simp [tryLex, exactVedic.iff_spec, vedicSpec, Lexical, and_left_comm]

def Banner (x : Likeness) := x.word = "kapi" ∧ x.image = .banner ∧ Copy x

def specials (x : Likeness) :=
  if x.word == "kapi" && x.image == .banner &&
      x.replicas.contains (x.target,x.model) then []
  else inventory.filter (tryLex x)

theorem specials_iff (x : Likeness) (a : Special) :
    a ∈ specials x ↔ Lexical x a ∧ ¬ Banner x := by
  simp [specials, listed, tryLex_iff, Banner, Copy, and_assoc]
  exact and_comm

def Ground (x : Likeness) (o : Origin) : Prop :=
  Iva x ∧ match o with
    | .replica => Copy x
    | .name => x.naming = true

def grantKan (x : Likeness) (o : Origin) :=
  run (kan o) ⟨x,x.word,o,some "kan"⟩

theorem grant_iff (x : Likeness) (o : Origin) : grantKan x o ↔ Ground x o := by
  cases o with
  | replica => simp [grantKan, exactReplica.iff_spec, replicaSpec, Ground]
  | name => simp [grantKan, exactLookalike.iff_spec, nameSpec, Ground]

inductive Offer where
  | marked (a : Special)
  | ordinary (o : Origin)
  deriving DecidableEq, Repr

def HasSpecial (x : Likeness) := ∃ a, Lexical x a ∧ ¬ Banner x

theorem none_iff (x : Likeness) : specials x = [] ↔ ¬ HasSpecial x := by
  simp only [HasSpecial, ← specials_iff]
  cases specials x <;> simp

def Wins (x : Likeness) : Offer → Prop
  | .marked a => Lexical x a ∧ ¬ Banner x
  | .ordinary o => Ground x o ∧ ¬ HasSpecial x

def awards (x : Likeness) : List Offer :=
  let xs := specials x
  if xs.isEmpty then ([Origin.replica,.name].filter (grantKan x)).map .ordinary
  else xs.map .marked

theorem awards_iff (x : Likeness) (a : Offer) : a ∈ awards x ↔ Wins x a := by
  by_cases h : specials x = []
  · have no (b : Special) : ¬ (Lexical x b ∧ ¬ Banner x) := by
      rw [← specials_iff, h]
      simp
    have hh := (none_iff x).mp h
    cases a with
    | marked b => simp [awards, h, Wins, no]
    | ordinary o => cases o <;> simp [awards, h, Wins, hh, grant_iff]
  · have hh : HasSpecial x := by
      apply Classical.byContradiction
      intro bad
      exact h ((none_iff x).mpr bad)
    cases a <;> simp [awards, h, Wins, hh, specials_iff]

/-- A lexical comparison, a named likeness or an actual replica. -/
def Suitable (x : Likeness) := (∃ a, Lexical x a) ∨ (Iva x ∧ (Copy x ∨ x.naming))

theorem starts (x : Likeness) : Suitable x ↔ ∃ a, Wins x a := by
  constructor
  · intro h
    by_cases special : HasSpecial x
    · obtain ⟨a,e⟩ := special
      exact ⟨.marked a,e⟩
    · rcases h with ⟨a,lex⟩ | ⟨i,c | n⟩
      · have b : Banner x := by
          apply Classical.byContradiction
          intro bad
          exact special ⟨a,lex,bad⟩
        exact ⟨.ordinary .replica,⟨lex.1,b.2.2⟩,special⟩
      · exact ⟨.ordinary .replica,⟨i,c⟩,special⟩
      · exact ⟨.ordinary .name,⟨i,n⟩,special⟩
  · rintro ⟨a,h⟩
    cases a with
    | marked b => exact .inl ⟨b,h.1⟩
    | ordinary o =>
      cases o with
      | replica => exact .inr ⟨h.1.1,.inl h.1.2⟩
      | name => exact .inr ⟨h.1.1,.inr h.1.2⟩

theorem awards_bound (x : Likeness) : (awards x).length ≤ 10 := by
  unfold awards
  dsimp only
  split
  · rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) (by decide)
  · rw [List.length_map]
    unfold specials
    split
    · decide
    · exact Nat.le_trans (List.length_filter_le ..) (by decide)

def Suppress (x : Likeness) : Offer → Prop
  | .marked _ => False
  | .ordinary .name => x.human ∨ x.family = .devapathadi
  | .ordinary .replica => (x.livelihood ∧ x.merchandise = false) ∨
      x.family = .devapathadi ∨ x.image = .worship ∨ x.image = .painting ∨ x.image = .banner

def suppress (x : Likeness) : Offer → Bool
  | .marked _ => false
  | .ordinary o =>
      let q : KanQuery := ⟨x,x.word,o,none⟩
      run human q || run living q || run paths q

theorem suppress_iff {x : Likeness} {a : Offer} (w : Wins x a) :
    suppress x a ↔ Suppress x a := by
  cases a with
  | marked _ => simp [suppress, Suppress]
  | ordinary o =>
    have g : Ground x o := w.1
    cases o <;> simp only [Ground] at g <;>
      simp [suppress, exactHuman.iff_spec, exactLivelihood.iff_spec, exactPaths.iff_spec,
        humanSpec, livingSpec, pathSpec, silent, Suppress, g.1, g.2]

structure Form where
  base : String
  suffix : Option String
  fixed : Option String := none
  deriving DecidableEq, Repr

def mark : Offer → String
  | .ordinary _ => "kan"
  | .marked a => match a with
    | .DhaNy => "ḍhañ"
    | .Dha => "ḍha"
    | .yat | .dravya => "yat"
    | .cha => "cha"
    | .aN => "aṇ"
    | .Thak => "ṭhak"
    | .Thac => "ṭhac"
    | .Ikak => "īkak"
    | .thAl => "thāl"

def full (x : Likeness) (a : Offer) : Form :=
  ⟨x.word, some (mark a), if a = .marked .dravya then some "dravya" else none⟩

def bare (x : Likeness) : Form := {base := x.word, suffix := none}

def edit (x : Likeness) (a : Offer) : Form :=
  if suppress x a then bare x else full x a

def Realized (x : Likeness) (a : Offer) (y : Form) :=
  (Suppress x a ∧ y = bare x) ∨ (¬ Suppress x a ∧ y = full x a)

theorem edit_iff {x : Likeness} {a : Offer} (w : Wins x a) (y : Form) :
    y = edit x a ↔ Realized x a y := by
  by_cases h : Suppress x a <;> simp [edit, suppress_iff w, Realized, h]

abbrev Stage := Likeness × Offer

def introduce : Pass Likeness Offer Stage where
  accepts := Suitable
  allows x a m := Wins x a ∧ m = (x,a)
  run x := (awards x).map fun a => (a,x,a)
  checked := by
    intro x a m
    constructor
    · intro h
      obtain ⟨b,mem,e⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨(awards_iff ..).mp mem, rfl⟩
    · rintro ⟨w,rfl⟩
      exact List.mem_map.mpr ⟨a,(awards_iff ..).mpr w,rfl⟩
  progress := by
    intro x
    simp [starts]

/-- Recheck the award at this boundary, including priority, to keep
a forged or displaced history from entering the lup stage. -/
def realize : Pass Stage Unit Form where
  accepts s := Wins s.1 s.2
  allows s _ y := Wins s.1 s.2 ∧ Realized s.1 s.2 y
  run s := if s.2 ∈ awards s.1 then [((), edit s.1 s.2)] else []
  checked := by
    rintro ⟨x,a⟩ ⟨⟩ y
    by_cases h : Wins x a
    · simp [awards_iff, h, edit_iff h]
    · simp [awards_iff, h]
  progress := by
    rintro ⟨x,a⟩
    exact ⟨fun h => ⟨(),edit x a,h,(edit_iff h _).mp rfl⟩, fun ⟨_,_,h,_⟩ => h⟩

theorem feeds : introduce.Feeds realize := fun x a m h => by
  rw [show m = (x,a) from h.2]
  exact h.1

def grammar := introduce.chain realize feeds

/-- A compact execution that need not revalidate its own intermediate. -/
def describe (x : Likeness) := (awards x).map fun a => (a,edit x a)

theorem comparison (x : Likeness) (a : Offer) (y : Form) :
    (a,y) ∈ describe x ↔ Wins x a ∧ Realized x a y := by
  constructor
  · intro h
    obtain ⟨b,e,k⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    have w := (awards_iff ..).mp e
    exact ⟨w,(edit_iff w _).mp rfl⟩
  · rintro ⟨w,r⟩
    exact List.mem_map.mpr ⟨a,(awards_iff ..).mpr w,
      Prod.ext rfl ((edit_iff w y).mpr r).symm⟩

-- connects: Panini.Certified.Diminutives | Panini.Whole.Pass | replay | The two-stage pass accepts exactly the compact execution after lexical precedence and origin-sensitive name and replica lup.
theorem replay (x : Likeness) (a : Offer) (y : Form) :
    ((a,(x,a),()),y) ∈ grammar.run x ↔ (a,y) ∈ describe x := by
  rw [grammar.checked, comparison]
  change (Wins x a ∧ (x,a) = (x,a)) ∧ (Wins x a ∧ Realized x a y) ↔ _
  simp

theorem progress (x : Likeness) : describe x ≠ [] ↔ Suitable x := by
  rw [starts]
  simp only [describe, List.map_eq_nil_iff, ← awards_iff]
  cases awards x <;> simp

theorem bound (x : Likeness) : (describe x).length ≤ 10 := by
  rw [describe, List.length_map]
  exact awards_bound x

/-- Erasure cannot result from another analysis of the same word. -/
theorem silent_iff (x : Likeness) (a : Offer) :
    (a,bare x) ∈ describe x ↔ Wins x a ∧ Suppress x a := by
  rw [comparison]
  simp [Realized, bare, full]

/-! ## Selection of the referent, 5.3.92–94

For a question asking for the unique member with a given property, return
both the permitted choice of the selecting expression and the marked
description of the member. Reject a description true of some *other*
member. The input field `about` supplies analysis of the given model for
each possible referent. The target in that analysis is bound here.
-/

structure Challenge where
  term : String
  members : List B113.Member
  test : B113.Test
  about : Nat → Likeness

def slot (q : Challenge) (i : Nat) : Selection := ⟨q.term,q.members,q.test,i⟩
def scene (q : Challenge) (i : Nat) : Likeness := {q.about i with target := i}

def Candidate (s : Selection) : Prop :=
  Unique s ∧ ((Pronoun s ∧ s.members.length = 2) ∨
    (Pronoun s ∧ 2 < s.members.length ∧ s.test.basis = .kind ∧
      (s.word = "kim" → s.test.question = true)) ∨
    (s.word = "eka" ∧ (s.members.length = 2 ∨ 2 < s.members.length)))

def Reading (s : Selection) (c : Choice) :=
  pairSpec ⟨s,c⟩ ∨ manySpec ⟨s,c⟩ ∨ ekaSpec ⟨s,c⟩

def choices (s : Selection) := pair s ++ (many s ++ eka s)

theorem choices_iff (s : Selection) (c : Choice) : c ∈ choices s ↔ Reading s c := by
  have hp := (run_iff pair ⟨s,c⟩).symm.trans (exactPair.iff_spec _)
  have hm := (run_iff many ⟨s,c⟩).symm.trans (exactMany.iff_spec _)
  have he := (run_iff eka ⟨s,c⟩).symm.trans (exactEka.iff_spec _)
  exact (List.mem_append.trans (or_congr hp (List.mem_append.trans (or_congr hm he))))

theorem candidate {s : Selection} {c : Choice} (h : Reading s c) : Candidate s := by
  rcases h with ⟨u,p,l,_⟩ | ⟨u,p,l,b,t,_⟩ | ⟨u,e,k⟩
  · exact ⟨u,.inl ⟨p,l⟩⟩
  · exact ⟨u,.inr (.inl ⟨p,l,b,t⟩)⟩
  · exact ⟨u,.inr (.inr ⟨e,k.imp And.left And.left⟩)⟩

theorem unchanged {s : Selection} (h : Candidate s) : Reading s .unchanged := by
  rcases h with ⟨u,⟨p,l⟩ | ⟨p,l,b,t⟩ | ⟨e,k⟩⟩
  · exact .inl ⟨u,p,l,.inr rfl⟩
  · exact .inr (.inl ⟨u,p,l,b,t,.inr (.inr rfl)⟩)
  · exact .inr (.inr ⟨u,e,k.imp (fun a => ⟨a,.inl rfl⟩) (fun a => ⟨a,.inl rfl⟩)⟩)

private theorem give_bound {α : Type} (b : Bool) (l : List α) :
    (give b l).length ≤ l.length := by cases b <;> simp [give]

theorem choices_bound (s : Selection) : (choices s).length ≤ 3 := by
  by_cases e : s.word = "eka"
  · have p : pair s = [] := by simp [pair,e,B113.pronouns,give]
    have m : many s = [] := by simp [many,e,B113.pronouns,give]
    rw [choices,p,m,List.nil_append,List.nil_append,eka]
    refine Nat.le_trans (give_bound ..) ?_
    split
    · decide
    · exact Nat.le_trans (give_bound ..) (by decide)
  · have k : eka s = [] := by simp [eka,e,give]
    rw [choices,k,List.append_nil]
    by_cases h : s.members.length = 2
    · have m : many s = [] := by simp [many,h,give]
      rw [m,List.append_nil,pair]
      exact Nat.le_trans (give_bound ..) (by decide)
    · have p : pair s = [] := by simp [pair,h,give]
      rw [p,List.nil_append,many]
      exact Nat.le_trans (give_bound ..) (by decide)

/-- The head is only a candidate. Each local certificate checks the entire
list, including duplicate IDs and a possible second matching member. -/
def focus (q : Challenge) :=
  ((q.members.filter q.test.holds).head?).map B113.Member.identity

theorem found {q : Challenge} {i : Nat} (h : Candidate (slot q i)) : focus q = some i := by
  obtain ⟨m,e,v⟩ := h.1.2
  change q.members.filter q.test.holds = [m] at e
  change m.identity = i at v
  simp [focus,e,v]

abbrev Answer := Nat × Choice × Offer × Form

def combine (q : Challenge) (i : Nat) : List Answer :=
  (choices (slot q i)).flatMap fun c =>
    (describe (scene q i)).map fun pair => (i,c,pair)

def answer (q : Challenge) : List Answer :=
  match focus q with
  | none => []
  | some i => combine q i

theorem combine_iff (q : Challenge) (i j : Nat) (c : Choice) (a : Offer) (y : Form) :
    (j,c,a,y) ∈ combine q i ↔
      i = j ∧ Reading (slot q i) c ∧ (a,y) ∈ describe (scene q i) := by
  constructor
  · intro h
    obtain ⟨k,m,b⟩ := List.mem_flatMap.mp h
    obtain ⟨p,r,e⟩ := List.mem_map.mp b
    obtain ⟨rfl,e2⟩ := Prod.mk.inj e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e2
    exact ⟨rfl,(choices_iff ..).mp m,r⟩
  · rintro ⟨rfl,m,r⟩
    exact List.mem_flatMap.mpr ⟨c,(choices_iff ..).mpr m,
      List.mem_map.mpr ⟨(a,y),r,rfl⟩⟩

/-- No ID, affix choice, history or ending is fixed in advance. -/
theorem answers (q : Challenge) (i : Nat) (c : Choice) (a : Offer) (y : Form) :
    (i,c,a,y) ∈ answer q ↔ Reading (slot q i) c ∧
      Wins (scene q i) a ∧ Realized (scene q i) a y := by
  rw [← comparison]
  constructor
  · intro h
    unfold answer at h
    cases f : focus q with
    | none => simp [f] at h
    | some j =>
      rw [f] at h
      obtain ⟨rfl,e⟩ := (combine_iff ..).mp h
      exact e
  · rintro ⟨e,h⟩
    rw [answer,found (candidate e)]
    exact (combine_iff ..).mpr ⟨rfl,e,h⟩

-- connects: Panini.Certified.Diminutives | Panini.Whole.Pass | selected_trace | Select the sole qualifying member and require the full comparison history to hold of that same individual.
theorem selected_trace (q : Challenge) (i : Nat) (c : Choice) (a : Offer) (y : Form) :
    (i,c,a,y) ∈ answer q ↔ Reading (slot q i) c ∧
      ((a,(scene q i,a),()),y) ∈ grammar.run (scene q i) := by
  rw [answers,replay,comparison]

theorem answers_progress (q : Challenge) :
    answer q ≠ [] ↔ ∃ i, Candidate (slot q i) ∧ Suitable (scene q i) := by
  constructor
  · intro h
    obtain ⟨⟨i,c,a,y⟩,m⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨e,w,_⟩ := (answers ..).mp m
    exact ⟨i,candidate e,(starts _).mpr ⟨a,w⟩⟩
  · rintro ⟨i,e,s⟩
    obtain ⟨a,w⟩ := (starts _).mp s
    have m : (i,Choice.unchanged,a,edit (scene q i) a) ∈ answer q :=
      (answers ..).mpr ⟨unchanged e,w,(edit_iff w _).mp rfl⟩
    exact List.ne_nil_of_mem m

theorem answers_bound (q : Challenge) : (answer q).length ≤ 30 := by
  unfold answer
  split
  · decide
  · rename_i i _
    have product (l : List Choice) :
        (l.flatMap fun c => (describe (scene q i)).map fun p => (i,c,p)).length ≤
        l.length * 10 := by
      induction l with
      | nil => simp
      | cons c l ih =>
        rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,
          Nat.add_mul,Nat.one_mul,Nat.add_comm (l.length * 10) 10]
        exact Nat.add_le_add (bound _) ih
    exact Nat.le_trans (product _) (Nat.mul_le_mul_right 10 (choices_bound _))

/-! ## Source names, 5.3.112–119 feeding 2.4.62

The Nyāsa at 115 contrasts the Vāhīka and non-Vāhīka situations for
vṛka. In this fragment the named armed groups take precedence over the
regional default. Independent pūga, vrāta/cphañ and gotra readings remain
separate. The local semantic and lexical exclusions apply before priority.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.115.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.117.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.119.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.62.htm

The input sense ID is also the referential key at this interface. The
counted key can designate a different entity. The grammatical genders
here are masculine and feminine. Retention is relative to plural luk only.
Other losses such as feminine 4.1.177 and its veto are outside this stage.
-/

open B114 (Grant)

def Named (x : Community) (g : Grant) :=
  wolfSpec ⟨x,g⟩ ∨ associatedSpec ⟨x,g⟩ ∨ pairedSpec ⟨x,g⟩

def Independent (x : Community) (g : Grant) :=
  pugaSpec ⟨x,g⟩ ∨ vrataSpec ⟨x,g⟩ ∨ lineageSpec ⟨x,g⟩

def Survives (x : Community) (g : Grant) :=
  Independent x g ∨ Named x g ∨ (regionalSpec ⟨x,g⟩ ∧ ¬ ∃ u, Named x u)

def named (x : Community) := wolf x ++ (associated x ++ paired x)

theorem named_iff (x : Community) (g : Grant) : g ∈ named x ↔ Named x g := by
  exact List.mem_append.trans (or_congr (licenses exactVrka ⟨x,g⟩)
    (List.mem_append.trans (or_congr (licenses exactDamani ⟨x,g⟩)
      (licenses exactParsu ⟨x,g⟩))))

def independent (x : Community) := puga x ++ (vrata x ++ lineage x)

theorem independent_iff (x : Community) (g : Grant) :
    g ∈ independent x ↔ Independent x g := by
  exact List.mem_append.trans (or_congr (licenses exactPuga ⟨x,g⟩)
    (List.mem_append.trans (or_congr (licenses exactVrata ⟨x,g⟩)
      (licenses exactAbhijit ⟨x,g⟩))))

def grants (x : Community) :=
  independent x ++ (named x ++ if (named x).isEmpty then regional x else [])

theorem grants_iff (x : Community) (g : Grant) : g ∈ grants x ↔ Survives x g := by
  have k : named x = [] ↔ ¬ ∃ u, Named x u := by
    simp only [← named_iff]
    cases named x <;> simp
  have r : g ∈ regional x ↔ regionalSpec ⟨x,g⟩ := licenses exactVahika ⟨x,g⟩
  simp [grants, independent_iff, named_iff, k, r, Survives, and_comm]

/-- Even a lexical override has to be a genuine occurrence. -/
def label (x : Community) (g : Grant) :=
  run designate ⟨⟨x,g⟩,.tadraja g⟩

theorem label_ok {x : Community} {g : Grant} (h : Survives x g) : label x g = true := by
  rw [label,exactTadraja.iff_spec]
  refine ⟨?_,rfl⟩
  rcases h with (p | v | l) | (w | a | t) | ⟨r,_⟩
  · exact .inl p
  · exact .inr (.inl v)
  · exact .inr (.inr (.inr (.inr (.inr (.inr l)))))
  · exact .inr (.inr (.inr (.inl w)))
  · exact .inr (.inr (.inr (.inr (.inl a))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl t)))))
  · exact .inr (.inr (.inl r))

structure Usage where
  source : Community
  number : Nat
  counted : Nat
  tail : List String := []

def spelling : B114.Affix → String
  | .nya => "ñya"
  | .nyaT => "ñyaṭ"
  | .TeNyaN => "ṭeṇyaṇ"
  | .cha => "cha"
  | .aN => "aṇ"
  | .aNy => "añ"
  | .yaNy => "yañ"
  | .DhaNy => "ḍhañ"
  | .Dha => "ḍha"
  | .yat => "yat"
  | .Thak => "ṭhak"
  | .Thac => "ṭhac"
  | .Ikak => "īkak"
  | .thAl => "thāl"
  | .kanLup => ""

def royal (u : Usage) (g : Grant) : StemOptions.Royal :=
  { left := [u.source.word], token := spelling g.affix, tail := u.tail,
    result := (.luk, u.source.word :: u.tail),
    number := u.number, counted := u.counted, suffixReferent := u.source.requestedSense,
    gender := if u.source.feminine then .fem else .masc,
    labels := if label u.source g then [.tadraja] else [] }

def OwnPlural (u : Usage) :=
  3 ≤ u.number ∧ u.source.requestedSense = u.counted ∧ u.source.feminine = false

theorem plural_iff (u : Usage) (g : Grant) (h : Survives u.source g) :
    StemOptions.royalRun (royal u g) ↔ OwnPlural u := by
  rw [StemOptions.exactRoyal.iff_spec]
  cases f : u.source.feminine <;>
    simp [StemOptions.RoyalLoss, StemOptions.Several, StemOptions.Removed,
      royal, label_ok h, OwnPlural, f]

def remains (u : Usage) (g : Grant) :=
  if StemOptions.royalRun (royal u g) then u.source.word :: u.tail
  else u.source.word :: spelling g.affix :: u.tail

def groups (u : Usage) := (grants u.source).map fun g => (g,remains u g)

-- connects: Panini.Certified.Diminutives | Panini.Certified.StemOptions | collectives | Select the source-sensitive grant, derive its tadrāja designation and delete exactly its own nonfeminine plural occurrence while preserving the tail.
theorem collectives (u : Usage) (g : Grant) (out : List String) :
    (g,out) ∈ groups u ↔ Survives u.source g ∧
      ((OwnPlural u ∧ out = u.source.word :: u.tail) ∨
       (¬ OwnPlural u ∧ out = u.source.word :: spelling g.affix :: u.tail)) := by
  have edit_eq (h : Survives u.source g) :
      out = remains u g ↔
      ((OwnPlural u ∧ out = u.source.word :: u.tail) ∨
       (¬ OwnPlural u ∧ out = u.source.word :: spelling g.affix :: u.tail)) := by
    by_cases b : OwnPlural u <;> simp [remains,plural_iff u g h,b]
  constructor
  · intro h
    obtain ⟨a,m,e⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have v := (grants_iff ..).mp m
    exact ⟨v,(edit_eq v).mp rfl⟩
  · rintro ⟨v,r⟩
    exact List.mem_map.mpr ⟨g,(grants_iff ..).mpr v,Prod.ext rfl ((edit_eq v).mpr r).symm⟩

theorem groups_progress (u : Usage) : groups u ≠ [] ↔
    ∃ g, Independent u.source g ∨ Named u.source g ∨ regionalSpec ⟨u.source,g⟩ := by
  rw [groups,ne_eq,List.map_eq_nil_iff]
  constructor
  · intro h
    obtain ⟨g,m⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨g,((grants_iff ..).mp m).imp id (fun e => e.imp id And.left)⟩
  · rintro ⟨g,e⟩
    by_cases lex : ∃ j, Named u.source j
    · obtain ⟨j,m⟩ := lex
      exact List.ne_nil_of_mem ((grants_iff _ j).mpr (.inr (.inl m)))
    · exact List.ne_nil_of_mem ((grants_iff _ g).mpr
        (e.imp id (fun r => r.imp id (fun a => ⟨a,lex⟩))))

theorem groups_bound (u : Usage) : (groups u).length ≤ 7 := by
  let x := u.source
  have n : (named x).length ≤ 4 := by
    have p : (paired x).length ≤ 2 := by
      unfold paired
      refine Nat.le_trans (give_bound ..) ?_
      rw [List.length_append]
      exact Nat.add_le_add (give_bound ..) (give_bound ..)
    rw [named,List.length_append,List.length_append]
    exact Nat.add_le_add (give_bound ..) (Nat.add_le_add (give_bound ..) p)
  have i : (independent x).length ≤ 3 := by
    rw [independent,List.length_append,List.length_append]
    exact Nat.add_le_add (give_bound ..) (Nat.add_le_add (give_bound ..) (give_bound ..))
  rw [groups,List.length_map,grants,List.length_append]
  refine Nat.add_le_add i (show _ ≤ 4 from ?_)
  change (named x ++ if (named x).isEmpty then regional x else []).length ≤ 4
  by_cases b : named x = []
  · simp only [b,List.isEmpty_nil,if_true,List.nil_append]
    exact Nat.le_trans (show (regional x).length ≤ 1 from give_bound ..) (by decide)
  · simpa [b] using n

/-! ## Controls at the connected interfaces

All functions above are total. The only variable-sized searches traverse
the supplied finite facts and lexical lists. There is one lookup of the
selected ID, at most three selecting alternatives with at most ten outputs
each, and at most seven collective branches. Neither loss step recurs.
-/

private def horse : Likeness :=
  {word := "aśva", analogies := [(1,2)], replicas := [(1,2)], livelihood := true}

/-- The same copy and name can disagree about loss. Selling it removes
the livelihood ground only. Neither stray copies nor reversed analogies
can supply the required direction. -/
example : describe {horse with naming := true} =
    [(.ordinary .replica,⟨"aśva",none,none⟩),(.ordinary .name,⟨"aśva",some "kan",none⟩)] ∧
    describe {horse with merchandise := true} =
      [(.ordinary .replica,⟨"aśva",some "kan",none⟩)] ∧
    describe {horse with analogies := [(2,1)]} = [] ∧
    describe {horse with replicas := [(3,2)]} = [] := by decide

example : describe {horse with word := "vasti", naming := true} =
    [(.marked .DhaNy,⟨"vasti",some "ḍhañ",none⟩)] ∧
    describe {horse with word := "kapi", image := .banner, livelihood := false} =
      [(.ordinary .replica,⟨"kapi",none,none⟩)] ∧
    describe {horse with word := "kapi", livelihood := false} =
      [(.marked .Thak,⟨"kapi",some "ṭhak",none⟩)] ∧
    describe {horse with word := "ekaśālā"} =
      [(.marked .Thak,⟨"ekaśālā",some "ṭhak",none⟩),
       (.marked .Thac,⟨"ekaśālā",some "ṭhac",none⟩)] := by decide

private def people : Challenge :=
  {term := "kim", members := [⟨7,"kaṭha","reads","quick","devadatta"⟩,
      ⟨8,"kalāpa","reads","quiet","yajñadatta"⟩,⟨9,"kalāpa","writes","quiet","mitra"⟩],
   test := ⟨.kind,"kaṭha",true⟩,
   about := fun _ => {word := "cañcā", analogies := [(7,2)], human := true, naming := true}}

/-- A genuine three-way question, a failed question, and a misdirected
analogy. Switching to eka allows selection by name among the same people. -/
example : (answer people).length = 3 ∧
    (answer {people with test := ⟨.kind,"kaṭha",false⟩}).length = 0 ∧
    (answer {people with test := ⟨.kind,"kalāpa",true⟩}).length = 0 ∧
    (answer {people with about := fun _ =>
      {word := "cañcā", analogies := [(8,2)], human := true, naming := true}}).length = 0 ∧
    (answer {people with term := "eka", test := ⟨.name,"devadatta",false⟩}).length = 2 := by
  decide

example : (answer {people with members := people.members.take 2, test := ⟨.name,"devadatta",true⟩}) =
    [(7,.unchanged,.ordinary .name,⟨"cañcā",none,none⟩),
     (7,.datarac,.ordinary .name,⟨"cañcā",none,none⟩)] ∧
    (answer {people with test := ⟨.name,"devadatta",true⟩}).length = 0 := by decide

private def troop : Usage :=
  ⟨{force "vṛka" with vahika := true, stemSense := 3, requestedSense := 3},5,3,["jas"]⟩

/-- The regional suffix cannot survive beside the narrower vṛka grant.
A plural borne by a different referent keeps that grant visible. -/
example : groups troop = [(⟨115,.TeNyaN⟩,["vṛka","jas"])] ∧
    groups {troop with counted := 2} = [(⟨115,.TeNyaN⟩,["vṛka","ṭeṇyaṇ","jas"])] ∧
    groups {troop with source := {troop.source with requestedSense := 4}} = [] ∧
    groups {troop with source := {troop.source with word := "rājanya"}} = [] ∧
    groups {troop with source := {troop.source with word := "mālava"}} =
      [(⟨114,.nyaT⟩,["mālava","jas"])] := by decide

example : groups ⟨{word := "devadattaka",kind := .puga, initial := some "devadatta",leaders := ["devadatta"]},3,0,[]⟩ = [] ∧
    groups ⟨{word := "devadattaka",kind := .puga, initial := some "devadatta",leaders := ["mitra"]},3,0,[]⟩ =
      [(⟨112,.nya⟩,["devadattaka"])] ∧
    groups ⟨force "yaudheya",2,0,[]⟩ = [(⟨117,.aNy⟩,["yaudheya","añ"])] ∧
    groups ⟨force "yaudheya",3,0,[]⟩ = [(⟨117,.aNy⟩,["yaudheya"])] := by decide

end Panini.Whole.Replica
