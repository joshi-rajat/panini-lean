import Panini.Certified.CaseCompounds
import Panini.Certified.WordJoins
import Panini.Whole.EndingVeto
import Panini.Whole.CompoundEnd
import Panini.Grammar.Phonemes

/-!
# The two positions of mahat and the two stems in mahā-brahman

Two positive nominative subantas, one primary mahat and one other
lexeme. The input distinguishes the occurrences by their lexical roles,
without choosing their order. A commendation can lead to mahā-puruṣa.
When the second predicate is a literal equality word or a kṛtya and
mahat does not denote a class, it takes precedence even over praise.
Compare tulya-mahān. The underlying final stem there is still mahat.
Only the joined branch is requested.

* Kāśikā and Bālamanoramā on 2.1.61, including the link to 6.3.46
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.60.htm
* Nyāsa on 2.1.68, the collision with praise and the lexical equality test
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.67.htm
* Kāśikā and Bālamanoramā on the two options and ṭi loss for 5.4.105
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.105.htm
* Kāśikā on primary mahat with an immediately following coreferent member
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.46.htm
* General nasal cut in the ordinary bha environment used by CompoundEnd
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.144.htm

Scope assumes ordinary internal ending loss, supplied word senses,
lexical identities, reference and suffix histories. We compare these
two formation routes and only the brahman samāsānta. An untouched
right member means no change in this fragment. No general attribute
route, territorial reading, subordinate senses of mahat, other lexical
changes, accent, junction sandhi or external inflection. Output pieces
are IAST. The two encodings of the companion use the same phone list.
-/

namespace Panini.Whole.PraiseJoin

open Certified Grammar.Phonemes
open CaseCompounds (Member Sense Affix)
open Batch.B163 (Stem)
open Integration.Nasal (spell)

structure Facts where
  unitId : Nat
  referent : Nat
  ground : Nat
  senses : List Sense := []

structure Input where
  great : Facts
  companion : Facts
  stem : Stem
  history : List Affix := []
  brahmin : Bool := false

def Facts.nom (a : Facts) (key : String) (history : List Affix) : Member :=
  {key, unitId := a.unitId, vibhakti := .nom, object := a.referent,
   ground := a.ground, senses := a.senses, affixes := history}

def Input.m (i : Input) := i.great.nom "mahat" []
def Input.x (i : Input) := i.companion.nom (spell i.stem) i.history

/-- Position of the mahat occurrence in the resulting node. -/
inductive Position where
  | initial | final
  deriving DecidableEq, Repr

def query (i : Input) (p : Position) : CaseCompounds.Query :=
  {left := i.m, right := i.x, result := match p with
    | .initial => .tatpurusa .left .right
    | .final => .tatpurusa .right .left}

def test (i : Input) (p : Position) :=
  i.stem != [] && spell i.stem != "mahat" &&
  match p with
  | .initial => CaseCompounds.run .shared CaseCompounds.praiseFirst (query i p)
  | .final => CaseCompounds.run .shared CaseCompounds.nonClass (query i p)

def Together (i : Input) :=
  i.stem ≠ [] ∧ spell i.stem ≠ "mahat" ∧
  i.great.unitId = i.companion.unitId ∧ i.great.referent = i.companion.referent ∧
  i.great.ground ≠ i.companion.ground

def Praise (i : Input) :=
  .praise i.companion.ground ∈ i.great.senses ∨
  .conventionalPraise i.companion.ground ∈ i.great.senses

def Reversal (i : Input) :=
  .classNoun ∉ i.great.senses ∧
    ((∃ pre, i.history = pre ++ [.yat]) ∨
     (∃ pre k, i.history = pre ++ [.otherKrtya k]) ∨ .like ∈ i.companion.senses)

def Joined (i : Input) (p : Position) :=
  Together i ∧ match p with
  | .initial => Praise i ∧ ¬ Reversal i
  | .final => Reversal i

def Domain (i : Input) := Together i ∧ (Praise i ∨ Reversal i)

private theorem slots (p : CaseCompounds.Slot → Prop) :
    (∃ s, p s) ↔ p .left ∨ p .right := by
  constructor
  · rintro ⟨s,h⟩
    cases s <;> simp [h]
  · rintro (h|h)
    · exact ⟨.left,h⟩
    · exact ⟨.right,h⟩

theorem test_iff (i : Input) (p : Position) : test i p = true ↔ Joined i p := by
  cases p with
  | initial =>
    simp [test,CaseCompounds.exactPraiseFirst.iff_spec,CaseCompounds.Licenses,
      query,CaseCompounds.Query.get,CaseCompounds.InFrame,CaseCompounds.PraiseFirst,
      CaseCompounds.Named,CaseCompounds.Praises,CaseCompounds.NonClass,
      Input.m,Input.x,Facts.nom,Joined,Together,Praise,Reversal,and_assoc,slots,
      eq_comm (a := i.companion.referent)]
  | final =>
    simp [test,CaseCompounds.exactNonClass.iff_spec,CaseCompounds.Licenses,
      query,CaseCompounds.Query.get,CaseCompounds.InFrame,CaseCompounds.NonClass,
      Input.m,Input.x,Facts.nom,Joined,Together,Reversal,and_assoc,slots,
      eq_comm (a := i.companion.unitId),eq_comm (a := i.companion.ground)]

theorem exclusive (i : Input) (p q : Position) (hp : Joined i p) (hq : Joined i q) :
    p = q := by
  cases p <;> cases q
  · rfl
  · exact (hp.2.2 hq.2).elim
  · exact (hq.2.2 hp.2).elim
  · rfl

theorem admits (i : Input) : Domain i ↔ ∃ p, Joined i p := by
  constructor
  · rintro ⟨h,v⟩
    by_cases r : Reversal i
    · exact ⟨.final,h,r⟩
    · exact ⟨.initial,h,v.resolve_right r,r⟩
  · rintro ⟨p,h,s⟩
    cases p with
    | initial => exact ⟨h,.inl s.1⟩
    | final => exact ⟨h,.inr s⟩

/-- A common ordered pair feeds both junctions. The first replacement
reads lexical IAST keys. The ending uses the pre-replacement SLP1 keys. -/
structure Node where
  left : Member
  right : Member
  frame : CompoundsFinal.Frame

def order (i : Input) : Position → Node
  | .initial => ⟨i.m,i.x,{kind := .tat,left := "mahat",right := slp i.stem,
                            brahmin := i.brahmin}⟩
  | .final => ⟨i.x,i.m,{kind := .tat,left := slp i.stem,right := "mahat"}⟩

def proposal (n : Node) : WordJoins.Query :=
  ⟨{left := n.left.key,right := n.right.key,site := .member .karmadharaya,
    firstRef := n.left.object,nextRef := n.right.object},"mahā"⟩

def front (n : Node) :=
  if WordJoins.form "mahat" WordJoins.great "mahā" false (proposal n)
  then (proposal n).out else n.left.key

-- connects: Panini.Certified.CaseCompounds | Panini.Certified.WordJoins | front_iff | The winning order controls which occurrence actually has a coreferent following member.
theorem front_iff (i : Input) (p : Position) (h : test i p = true) (s : String) :
    front (order i p) = s ↔
    (p = .initial ∧ s = "mahā") ∨ (p = .final ∧ s = spell i.stem) := by
  have u := ((test_iff i p).mp h).1
  have neq := u.2.1
  have ref := u.2.2.2.1
  cases p <;>
    simp [front,WordJoins.exactGreat.iff_spec,WordJoins.Great,WordJoins.Takes,
      WordJoins.Inside,proposal,order,Input.m,Input.x,Facts.nom,ref,neq,eq_comm]

def context (n : Node) : Samasanta.Input := {f := n.frame,attitude := .praise}

def Priest (i : Input) (p : Position) :=
  p = .initial ∧ slp i.stem = "brahman" ∧ i.brahmin = true

theorem priest_iff (i : Input) (p : Position) :
    Samasanta.active (context (order i p)) .priest = true ↔ Priest i p := by
  rw [Samasanta.active,Samasanta.source]
  cases p <;> simp [Samasanta.Grants,CompoundsFinal.priestSpec,CompoundsFinal.Tat,
    CompoundsFinal.Ends,CompoundsFinal.attach,CompoundsFinal.bare,
    CompoundsFinal.members,Samasanta.affix,context,order,Priest]

/-- A declined optional ending and absence of the prescription are
different histories. A veto is tested on the actual ordered pair. -/
abbrev Choice := Option Samasanta.Path

def alternatives (n : Node) : List Choice :=
  if Samasanta.active (context n) .priest then
    (Samasanta.decision (context n) .priest).map some
  else [none]

def Branch (i : Input) (p : Position) (c : Choice) :=
  (Priest i p ∧ (c = some .append ∨ c = some .skip)) ∨ (¬ Priest i p ∧ c = none)

theorem alternatives_eq (i : Input) (p : Position) :
    alternatives (order i p) =
      if Samasanta.active (context (order i p)) .priest then
        [some .append,some .skip] else [none] := by
  unfold alternatives
  split
  · rename_i h
    obtain ⟨rfl,_⟩ := (priest_iff i p).mp h
    have unblocked : ¬ Samasanta.Blocked (context (order i .initial)) := by
      simp [Samasanta.Blocked,Samasanta.PraiseBlock,Samasanta.KimBlock,
        CompoundSuffixes.NegativeTat,context,order]
    have clear := mt (Samasanta.blocked (context (order i .initial)) .priest).mp unblocked
    simp [Samasanta.decision,clear,Samasanta.optional]
  · rfl

theorem branches (i : Input) (p : Position) (c : Choice) :
    c ∈ alternatives (order i p) ↔ Branch i p c := by
  rw [alternatives_eq]
  by_cases h : Priest i p <;> simp [priest_iff,Branch,h]

def edge (n : Node) (c : Choice) : CompoundEnd.Edge :=
  {stem := n.frame.right,
   affix := if c.any Samasanta.added then some .tac else none}

/-- The only possible affix here has the single surviving vowel a.
The suffix-free edge has an empty ending. -/
def render (e : CompoundEnd.Edge) :=
  let r := CompoundEnd.spell e
  let code := String.mk (r.body ++ r.ending.map fun _ => 'a')
  (slpToIAST? code).getD ""

theorem keep (xs : Stem) :
    render {stem := slp xs,affix := none} = spell xs := by
  simp [render,CompoundEnd.spell,slpToIAST?]
  change ((readSLP? (slp xs)).map spell).getD "" = _
  rw [slp_roundtrip]
  rfl

theorem shorten :
    render {stem := "brahman",affix := some .tac} = "brahma" := by
  have cut : CompoundEnd.edit .tac "brahman".toList = "brahm".toList :=
    (CompoundEnd.edit_iff ..).mpr (.inl (.inl ⟨'a',rfl,by decide⟩))
  simp only [render,CompoundEnd.spell,cut,CompoundEnd.sole_vowel]
  decide

def back (n : Node) (c : Choice) := render (edge n c)

def Tail (i : Input) (p : Position) (c : Choice) (s : String) :=
  (p = .final ∧ s = "mahat") ∨
  (p = .initial ∧ ((c = some .append ∧ s = "brahma") ∨
    (c ≠ some .append ∧ s = spell i.stem)))

-- connects: Panini.Whole.EndingSources | Panini.Whole.CompoundEnd | exact_run | Only a priestly brahman ordered after mahat can receive the ṭac that removes its final an.
theorem back_iff (i : Input) (p : Position) (c : Choice) (h : Branch i p c) (s : String) :
    back (order i p) c = s ↔ Tail i p c s := by
  rcases h with ⟨⟨rfl,k,_⟩,rfl|rfl⟩ | ⟨_,rfl⟩
  · simp [back,edge,order,k,Samasanta.added,shorten,Tail,eq_comm]
  · simp [back,edge,order,Samasanta.added,keep,Tail,eq_comm]
  · cases p with
    | initial => simp [back,edge,order,keep,Tail,eq_comm]
    | final =>
      have mh : render {stem := "mahat",affix := none} = "mahat" := by decide
      simp [back,edge,order,mh,Tail,eq_comm]

abbrev Trace := Position × Choice
abbrev Output := String × String

def Allows (i : Input) (t : Trace) (o : Output) :=
  Joined i t.1 ∧ Branch i t.1 t.2 ∧
  ((t.1 = .initial ∧ o.1 = "mahā") ∨ (t.1 = .final ∧ o.1 = spell i.stem)) ∧
  Tail i t.1 t.2 o.2

def paths (i : Input) (p : Position) : List (Trace × Output) :=
  let n := order i p
  (alternatives n).map fun c => ((p,c),(front n,back n c))

def run (i : Input) :=
  if test i .final then paths i .final
  else if test i .initial then paths i .initial else []

theorem paths_iff (i : Input) (p : Position) (t : Trace) (o : Output)
    (h : test i p = true) :
    (t,o) ∈ paths i p ↔ Allows i t o := by
  obtain ⟨q,c⟩ := t
  obtain ⟨x,y⟩ := o
  simp only [paths,List.mem_map,Prod.mk.injEq,branches,Allows]
  constructor
  · rintro ⟨a,b,⟨rfl,rfl⟩,u,v⟩
    exact ⟨(test_iff ..).mp h,b,(front_iff _ _ h _).mp u,(back_iff _ _ _ b _).mp v⟩
  · rintro ⟨j,b,u,v⟩
    obtain rfl := exclusive i p q ((test_iff ..).mp h) j
    exact ⟨c,b,⟨rfl,rfl⟩,(front_iff _ _ h _).mpr u,(back_iff _ _ _ b _).mpr v⟩

-- connects: Panini.Certified.CaseCompounds | Panini.Whole.EndingVeto | exact_run | A winning praise or equality analysis feeds the ordered lexical pair into the optional ending and veto decisions.
-- connects: Panini.Certified.WordJoins | Panini.Whole.CompoundEnd | exact_run | First-member replacement and suffix-conditioned right-edge loss yield the two segmented stems on the same derivation.
theorem exact_run (i : Input) (t : Trace) (o : Output) :
    (t,o) ∈ run i ↔ Allows i t o := by
  unfold run
  split
  · exact paths_iff _ _ _ _ (by assumption)
  · split
    · exact paths_iff _ _ _ _ (by assumption)
    · rename_i a b
      simp only [List.not_mem_nil,false_iff]
      intro h
      have := (test_iff i t.1).mpr h.1
      cases e : t.1 <;> rw [e] at this <;> contradiction

theorem continues (i : Input) (p : Position) (j : Joined i p)
    (c : Choice) (b : Branch i p c) :
    ((p,c),(front (order i p),back (order i p) c)) ∈ run i :=
  (exact_run ..).mpr ⟨j,b,(front_iff _ _ ((test_iff ..).mpr j) _).mp rfl,
    (back_iff _ _ _ b _).mp rfl⟩

theorem progress (i : Input) : Domain i ↔ ∃ t o, Allows i t o := by
  rw [admits]
  constructor
  · rintro ⟨p,j⟩
    have branch : ∃ c, Branch i p c := by
      by_cases h : Priest i p
      · exact ⟨some .append,.inl ⟨h,.inl rfl⟩⟩
      · exact ⟨none,.inr ⟨h,rfl⟩⟩
    obtain ⟨c,b⟩ := branch
    exact ⟨_,_,(exact_run ..).mp (continues _ _ j _ b)⟩
  · rintro ⟨t,_,h⟩
    exact ⟨t.1,h.1⟩

def grammar : Pass Input Trace Output := ⟨Domain,Allows,run,exact_run,progress⟩

/-- At most two order probes and one surviving node. A single optional
suffix doubles its continuation at most. All scans are structural on
the supplied finite lists or their encodings. There is no feedback. -/
theorem bounded (i : Input) : (run i).length ≤ 2 := by
  have bound (p : Position) : (paths i p).length ≤ 2 := by
    simp only [paths,List.length_map,alternatives_eq]
    split <;> decide
  unfold run
  split
  · exact bound _
  · split
    · exact bound _
    · decide

section Examples
open Sound
local instance : Coe Sound Batch.B163.Phone := ⟨Batch.B163.Phone.listed⟩

private def person : Input :=
  {great := ⟨1,3,7,[.praise 8]⟩,companion := ⟨1,3,8,[.classNoun]⟩,
   stem := [p,u,r,u,«ṣ»,a]}

private def equal : Input :=
  {person with stem := [t,u,l,y,a], companion := {person.companion with senses := [.like]}}

private def priest : Input :=
  {person with stem := [b,r,a,h,m,a,n],brahmin := true}

theorem order_controls :
    run person = [((.initial,none),("mahā","puruṣa"))] ∧
    run equal = [((.final,none),("tulya","mahat"))] ∧
    run {person with great := {person.great with senses := [.praise 7]}} = [] ∧
    run {equal with companion := {equal.companion with referent := 9}} = [] := by decide

theorem ending_controls :
    run priest = [((.initial,some .append),("mahā","brahma")),
                  ((.initial,some .skip),("mahā","brahman"))] ∧
    run {priest with brahmin := false} = [((.initial,none),("mahā","brahman"))] ∧
    run {priest with companion := {priest.companion with ground := 7}} = [] := by decide

end Examples
end Panini.Whole.PraiseJoin
