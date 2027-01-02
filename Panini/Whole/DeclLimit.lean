import Panini.Whole.DeclRecover

/-!
# One additional headword can defeat lexical recovery

Add the synthetic masculine short-a entry amadhyāya to the 28 entries
of DeclOrigins. No lexical grant is claimed for this spelling.

* ākhāna | madhyāyo gives ākha as plural object, amadhyāya as singular agent.
* ākhānama | dhyāyo gives ākhāna as singular object, adhyāya as singular agent.

The initial a of the second headword participates in the preceding
contact. The two analyses keep the role order, adverb and verb fixed.
-/

namespace Panini.Whole.DeclLimit
open Batch Certified
open DeclChunk (Tag)
open DeclLine (Item)
open DeclLexicon (Book Plan machine start nouns)
open DeclOrigins (noun book)
open DeclProgram (Input Scheduled run)
open DrinkGrade (Cue)
open Sight (Event)
open B063 (Count)
open Tense (Calendar Present)

def extra := noun "amadhyāya"
def extended : Book := extra :: book false

theorem fresh : extra ∉ book false := by
  rw [DeclOrigins.vocabulary,FordCatalog.inventory.1]
  decide +kernel

theorem regular : Nominal.BaseOf "amadhyāya" "amadhyāy" :=
  (Nominal.parse_iff ..).mp (by decide)

theorem inventory : extended.Nodup ∧ extended.length = 29 := by
  obtain ⟨n,d⟩ := DeclOrigins.inventory false
  exact ⟨List.nodup_cons.mpr ⟨fresh,d⟩,congrArg Nat.succ n⟩

inductive Cut where
  | early | late

def object : Cut → Tag
  | .early => ⟨"ākh",.masc,.object,.pl⟩
  | .late => ⟨"ākhān",.masc,.object,.sg⟩

def agent : Cut → Tag
  | .early => ⟨"madhyāy",.masc,.agent,.sg⟩
  | .late => ⟨"dhyāy",.masc,.agent,.sg⟩

def region := "ākhānamadhyāyo"

def pair (c : Cut) := [object c,agent c]

private def pairs (b : Book) :=
  (DeclListen.blocks .sg true region).filter (DeclState.allows (machine b .pair) start true)

private theorem table :
    pairs extended = [pair .early,pair .late] ∧ pairs (book false) = [pair .late] := by
  unfold extended
  rw [DeclOrigins.vocabulary,FordCatalog.inventory.1]
  decide +kernel

/-- A common continuation of n singular locatives of adhyāya.
The pair query itself uses n = 0. -/
def more : Nat → String
  | 0 => ""
  | n+1 => "dhyāye" ++ more n

def word (n : Nat) (q : Cue) (e : Event) :=
  region ++ more n ++ DrinkGrade.tail q ++ Sight.finite e .sg

theorem example_word : word 0 .place .see = "ākhānamadhyāyotrapaśyati" := rfl

private theorem read_pairs (b : Book) (q : Cue) (e : Event) :
    DeclQuery.read (machine b .pair) start (word 0 q e) =
      (pairs b).map fun zs => (zs,q,e,.sg) := by
  have h : DeclListen.header (word 0 q e) = some (region,q,e,.sg) :=
    (DeclListen.header_iff ..).mpr ((VerbTail.read_iff ..).mpr rfl)
  have ne : region ≠ "" := by decide
  simp [DeclQuery.read,DeclListen.read,h,ne,pairs,List.filter_map,Function.comp_def]

/-- Exact order and multiplicity for either cue and every event. -/
theorem readings (q : Cue) (e : Event) :
    DeclQuery.read (machine extended .pair) start (word 0 q e) =
      [(pair .early,q,e,.sg),(pair .late,q,e,.sg)] ∧
    DeclQuery.read (machine (book false) .pair) start (word 0 q e) =
      [(pair .late,q,e,.sg)] := by
  rw [read_pairs,read_pairs,table.1,table.2]
  exact ⟨rfl,rfl⟩

private def place : Tag := ⟨"dhyāy",.masc,.locus,.sg⟩

def tags (c : Cut) (n : Nat) := object c :: agent c :: List.replicate n place

private theorem places (n : Nat) :
    List.replicate n place ∈ DeclListen.blocks .sg false (more n) := by
  induction n with
  | zero => exact (DeclListen.empty ..).mpr rfl
  | succ n ih =>
    rw [List.replicate_succ,DeclListen.cons]
    exact ⟨"dhyāye",_,rfl,by decide +kernel,ih⟩

private theorem printed (c : Cut) (n : Nat) (q : Cue) (e : Event) :
    (tags c n,q,e,.sg) ∈ DeclListen.read (word n q e) := by
  rw [DeclListen.read_iff]
  refine ⟨List.cons_ne_nil _ _,region ++ more n,(VerbTail.read_iff ..).mpr rfl,?_⟩
  let x := match c with | .early => "ākhāna" | .late => "ākhānama"
  let y := match c with | .early => "madhyāyo" | .late => "dhyāyo"
  have split : region = x ++ y := by cases c <;> rfl
  have a : object c ∈ DeclChunk.read .sg true x := by
    cases c <;> simp only [x] <;> decide +kernel
  have b : agent c ∈ DeclChunk.read .sg false y := by
    cases c <;> simp only [y] <;> decide +kernel
  rw [split,String.append_assoc]
  exact (DeclListen.cons ..).mpr ⟨x,_,rfl,a,(DeclListen.cons ..).mpr ⟨y,_,rfl,b,places n⟩⟩

/-- The plural count k is used only by the early cut. Participant 0
is the single actor, 1 the object, and 2 the repeated locus. -/
def scene (c : Cut) (n k : Nat) (q : Cue) (e : Event) (t : Calendar) : Input :=
  let size := match c with | .early => k | .late => 1
  ⟨⟨0,⟨0,1⟩⟩,⟨⟨1,size⟩,.object,(object c).body,.masc⟩,
    ⟨⟨0,1⟩,.agent,(agent c).body,.masc⟩ :: List.replicate n (place.item 1),VowelScene.plain q,e,t⟩

variable (c : Cut) (n k : Nat) (q : Cue) (e : Event) (t : Calendar)

private theorem describes (hk : 3 ≤ k) :
    DeclRepresent.Matches (tags c n) (scene c n k q e t).items := by
  have last : DeclRepresent.Matches (List.replicate n place) (List.replicate n (place.item 1)) := by
    induction n with
    | zero => trivial
    | succ n ih =>
      rw [List.replicate_succ,List.replicate_succ]
      exact ⟨⟨rfl,rfl,rfl,rfl⟩,ih⟩
  cases c
  · exact ⟨⟨rfl,rfl,rfl,hk⟩,⟨rfl,rfl,rfl,rfl⟩,last⟩
  · exact ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,last⟩

private theorem compatible :
    let y := scene c n k q e t
    DeclReplay.Compatible y.frame y.head y.rest := by
  let y := scene c n k q e t
  change DeclReplay.Compatible y.frame y.head y.rest
  constructor
  · refine ⟨fun i => if i = 1 then y.head.focus.count else 1,rfl,?_⟩
    simp [y,scene,place,Tag.item,VowelClause.size]
  · simp [y,scene,place,Tag.item]

def firstTwo : Cut → Book
  | .early => [noun "ākha",extra]
  | .late => [noun "ākhāna",noun "adhyāya"]

theorem headwords :
    nouns true (scene c n k q e t).items = firstTwo c ++ List.replicate n (noun "adhyāya") := by
  have tail : nouns false (List.replicate n (place.item 1)) =
      List.replicate n (noun "adhyāya") := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,nouns,ih,List.replicate_succ]
      rfl
  simp only [Input.items,scene,nouns,tail]
  cases c <;> rfl

theorem numbers (hk : 3 ≤ k) :
    DeclRecover.numbers (scene c n k q e t).items =
      some (object c).num :: some Count.sg :: List.replicate n (some Count.sg) := by
  rw [DeclRecover.columns (describes c n k q e t hk)]
  simp only [tags,List.map_cons,List.map_replicate]
  cases c <;> rfl

private theorem eligible (b : Book) (hb : book false ⊆ b) (p : Plan) (h : p = .pair → n = 0) :
    DeclProgram.Eligible b p (scene c n k q e t).items ↔ (c = .early → extra ∈ b) := by
  have ok : DeclLexicon.Fits p ((scene c n k q e t).items.map Item.role) := by
    change DeclLexicon.Fits p (.object :: .agent :: (List.replicate n (place.item 1)).map Item.role)
    rw [List.map_replicate]
    change DeclLexicon.Fits p (.object :: .agent :: List.replicate n .locus)
    cases p with
    | free => exact .inl rfl
    | pair => rw [h rfl]; simp [DeclLexicon.Fits,List.count_cons]
    | core => simp [DeclLexicon.Fits,List.count_cons,List.count_replicate]
  rw [DeclProgram.Eligible,and_iff_left ok,headwords]
  have hx : noun "ākha" ∈ b := hb (by rw [DeclOrigins.vocabulary]; decide)
  have hy : noun "ākhāna" ∈ b := hb (by rw [DeclOrigins.vocabulary]; decide)
  have hz : noun "adhyāya" ∈ b := hb (by rw [DeclOrigins.vocabulary]; decide)
  cases c <;> simp [firstTwo,List.subset_def,hx,hy,hz]

/-- For every vocabulary containing the old one, the early reading requires
precisely the new headword. The late reading needs no extension. -/
theorem run_iff (hk : 3 ≤ k) (ht : Present t) (b : Book) (hb : book false ⊆ b)
    (p : Plan) (h : p = .pair → n = 0) (o : List Nat) :
    word n q e ∈ run b p (scene c n k q e t) o ↔
      o.Perm (List.range (n+2)) ∧ (c = .early → extra ∈ b) := by
  let y := scene c n k q e t
  have derives : word n q e ∈ DeclIdentity.run y.frame y.head y.rest y.adverb y.event y.time :=
    (DeclReplay.replay (x := y.head) (xs := y.rest) (describes c n k q e t hk)
      (printed c n q e) y.frame y.adverb y.event y.time).mpr
      ⟨VowelScene.genuine _,ht,rfl,rfl,rfl,compatible c n k q e t⟩
  rw [DeclProgram.output,eligible c n k q e t b hb p h,and_iff_left derives]
  simp only [Scheduled,Input.items,scene,List.length_cons,List.length_replicate]

private theorem larger : book false ⊆ extended := fun _ h => List.mem_cons_of_mem _ h

/-- The schedules can be chosen independently. The pair plan applies to
the two-word region, the core and free plans also allow the common tail. -/
-- connects: Panini.Whole.DeclProgram | Panini.Whole.DeclReplay | collision | One additional headword suffices to change both the ordered entries and grammatical numbers while preserving the full text for any contact schedules.
theorem collision (hk : 3 ≤ k) (ht : Present t) (p : Plan) (h : p = .pair → n = 0)
    {i j : List Nat} (a : i.Perm (List.range (n+2))) (d : j.Perm (List.range (n+2))) :
    let x := scene .early n k q e t
    let y := scene .late n k q e t
    word n q e ∈ run extended p x i ∧ word n q e ∈ run extended p y j ∧
    word n q e ∈ run (book false) p y j ∧
    (∀ o, word n q e ∉ run (book false) p x o) ∧
    nouns true x.items ≠ nouns true y.items ∧
    DeclRecover.numbers x.items ≠ DeclRecover.numbers y.items := by
  refine ⟨(run_iff .early n k q e t hk ht _ larger p h i).mpr ⟨a,fun _ => List.mem_cons_self⟩,
    (run_iff .late n k q e t hk ht _ larger p h j).mpr ⟨d,by simp⟩,
    (run_iff .late n k q e t hk ht _ (List.Subset.refl _) p h j).mpr ⟨d,by simp⟩,?_,?_,?_⟩
  · intro o g
    exact fresh (((run_iff .early n k q e t hk ht _ (List.Subset.refl _) p h o).mp g).2 rfl)
  · rw [headwords,headwords]
    exact fun eq => (by decide : firstTwo .early ≠ firstTwo .late) (List.append_cancel_right eq)
  · rw [numbers _ _ _ _ _ _ hk,numbers _ _ _ _ _ _ hk]
    exact fun eq => (by decide : some Count.pl ≠ some Count.sg) (List.cons.inj eq).1

/-- With the original entries, any interpretation producing the same
line must have the late cut's headwords and numbers. This allows different
participant assignments, role restrictions, and either origin policy. -/
theorem original {b : Bool} {p : Plan} {y : Input} {o : List Nat}
    (h : word n q e ∈ run (book b) p y o) :
    nouns true y.items = [noun "ākhāna",noun "adhyāya"] ++ List.replicate n (noun "adhyāya") ∧
    DeclRecover.numbers y.items = List.replicate (n+2) (some Count.sg) := by
  have ht := ((DeclReplay.exact ..).mp ((DeclProgram.output ..).mp h).2.2).2.1
  have old := (run_iff .late n 3 q e y.time (by decide) ht (book false)
    (List.Subset.refl _) .free (by simp) (List.range (n+2))).mpr ⟨List.Perm.refl _,by simp⟩
  obtain ⟨hw,hn,_⟩ := DeclRecover.determine h old
  rw [headwords] at hw
  rw [numbers _ _ _ _ _ _ (by decide)] at hn
  exact ⟨hw,hn⟩

/-- Repeating the common locative produces infinitely many distinct
spellings to which collision applies with the core plan. -/
theorem injective {i j : Nat} (h : word i q e = word j q e) : i = j := by
  have size (r : Nat) : (more r).data.length = 6 * r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [more,String.data_append,List.length_append,ih]
      change 6 + 6 * r = 6 * (r+1)
      omega
  have eq := congrArg (fun s : String => s.data.length) h
  simp only [word,String.data_append,List.length_append,size] at eq
  omega

/-- The two-word case needs just the agent and object. -/
theorem counterexample (hk : 3 ≤ k) {i j : List Nat} (a : i.Perm [0,1]) (d : j.Perm [0,1]) :
    let x := scene .early 0 k .place .see DeclIdentity.now
    let y := scene .late 0 k .place .see DeclIdentity.now
    let w := "ākhānamadhyāyotrapaśyati"
    w ∈ run extended .pair x i ∧ w ∈ run extended .pair y j ∧
    w ∈ run (book false) .pair y j ∧ (∀ o, w ∉ run (book false) .pair x o) ∧
    nouns true x.items ≠ nouns true y.items ∧
    DeclRecover.numbers x.items ≠ DeclRecover.numbers y.items := by
  have ht : Present DeclIdentity.now := by
    simp [Present,DeclIdentity.now,Tense.times,Tense.finish]
  exact collision 0 k .place .see DeclIdentity.now hk ht .pair (fun _ => rfl) a d

end Panini.Whole.DeclLimit
