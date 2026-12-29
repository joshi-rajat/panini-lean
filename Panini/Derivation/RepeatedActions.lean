import Panini.Batch.B058
import Panini.Batch.B154
import Panini.Batch.B160
import Panini.Batch.B194
import Panini.Derivation.Tense
import Panini.Derivation.VerbalStem

/-!
# Two overt copies, one agreeing verb, and linked tense choices

For 3.4.2–5 follow the Kāśikā's aṭ, lū and adhi-i examples in
the present, with a uniform plan across coordinated actions as in B057.
A separate mixed example uses the named actions subordinate to consuming.
The output is the sequence of verbal words before external sandhi, with
final s in place. Quotation particles, the pronoun and object strings are
omitted. The argument identifiers remain inputs to semantic selection.
We assume the relevant meanings, the stated pada, a thematic stem for aṭ,
and śnā after the shortened lu. No claim about other senses or stems.

For 3.4.1 and 6 take a present baseline and test linked Vedic occurrences
of the three additional past categories on the bhid fragment of Tense.
For 7–8 consider regular third singular active ending material. The two
Vedic tests are separate constructions. No general identification of
a Vedic utterance or a resulting word from an ending is assumed.

Sources
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
  including the uniform plural options of the coordinated study example
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.2.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.8.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.91.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.97.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.77.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.105.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.112.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.59.htm
-/

namespace Panini.Derivation.RepeatedActions

open Batch Grammar
open B057 (Slot FiniteVerb Action Clause secondPlural)

inductive Verb where
  | cut | study | walk
  deriving DecidableEq, Repr

def Verb.root : Verb → B057.Root
  | .cut => .lu | .study => .adhi | .walk => .wander

def Verb.voice (r : Verb) : B018.Pada :=
  match B057.pada r.root with
  | .atmane => .atmane | .parasmai => .parasmai

def agreement (s : Slot) : Personal.Agreement :=
  ⟨match s.person with
    | .third => .prathama | .addressee => .madhyama | .speaker => .uttama,
   match s.number with
    | .singular => .eka | .dual => .dvi | .plural => .bahu⟩

/-- Retrieve the shape and marker status of the corresponding loṭ
ending. This does not change the agreement of the following verb. -/
def replacement : B057.Ending → Personal.Material
  | .hi => Personal.realize .lot ⟨.madhyama, .eka⟩ .parasmai
  | .sva => Personal.realize .lot ⟨.madhyama, .eka⟩ .atmane
  | .ta => Personal.realize .lot ⟨.madhyama, .bahu⟩ .parasmai
  | .dhvam => Personal.realize .lot ⟨.madhyama, .bahu⟩ .atmane

def spell (w : List Char) :=
  VerbalStem.spellEnding (w.map fun c => if c = 'I' then 'ī' else c)

/-- In this grid the non-pit sārvadhātuka endings are ṅit. Expand
jhi before testing the consonant condition at the edge of śnā. -/
def cut (e : Personal.Material) : String :=
  match VerbalStem.expanded e with
  | [] => ""
  | c :: cs =>
    let t : B156.Ending := ⟨c, String.mk cs, if e.pit then .plain else .ngit, true⟩
    String.join ((B156.derive (.sna "lu") t).map fun s => spell s.toList)

def middleEnding (e : Personal.Material) :=
  match VerbalStem.encode e.ending.toList with
  | 'J' :: cs => (B160.rewriteJh .ordinary .present .middle (.regular ['i']) cs).flatten
  | xs => xs

/-- Start at adhi + i with the root in its unstrengthened form.
Apply the root glide before contracting the two i's at the prefix
junction. Only a suffixal s immediately after ī is at issue here. -/
def study (e : Personal.Material) : String :=
  match middleEnding e with
  | [] => ""
  | c :: cs =>
    let body := B154.glide .root [] 'i' c cs
    let tail := match body.tail with
      | 's' :: rest =>
        let mode := B194.internal .affix [.sound .i] []
        (if mode.pick false = .«ṣ» then 'ṣ' else 's') :: rest
      | ys => ys
    spell (B128.homogeneous ['a', 'D'] .i .short .i .short tail)

def verbal (r : Verb) (e : Personal.Material) : String :=
  match r with
  | .cut => cut e
  | .study => study e
  | .walk => "aṭ" ++ VerbalStem.boundary e

def present (r : Verb) (s : Slot) :=
  verbal r (Personal.realize .lat (agreement s) r.voice)

def fixed (r : Verb) (retain : Bool) : String :=
  let d := B057.pada r.root
  verbal r (replacement (if retain then B057.retained d else B057.replacement d))

-- coverage: 3.4.87 | fixed_words | The ordinary active hi used as a shape model is apit and leaves śnā weak.
-- coverage: 3.4.91 | fixed_words | The two middle shapes sva and dhvam have distinct outcomes on adhi-i.
-- coverage: 6.4.105 | fixed_words | Hi is lost from aṭa and remains on lunī.
-- coverage: 8.3.59 | fixed_words | The s of sva becomes ṣ after the i class vowel in adhīṣva.
-- connects: Panini.Batch.B057 | Panini.Grammar.Personal | fixed_words | The abstract replacements are realized by the associated imperative material in the correct pada.
-- connects: Panini.Batch.B062 | Panini.Batch.B156 | fixed_words | The marker state of the imperative supplies the weak ending condition on śnā.
theorem fixed_words :
    replacement .hi = ⟨"", "hi", false⟩ ∧ replacement .sva = ⟨"", "sva", false⟩ ∧
    fixed .cut false = "lunīhi" ∧ fixed .cut true = "lunīta" ∧
    fixed .study false = "adhīṣva" ∧ fixed .study true = "adhīdhvam" ∧
    fixed .walk false = "aṭa" ∧ fixed .walk true = "aṭata" := by decide

/-- An independent check against the nine followers in each paradigm.
The explicit table is also a small search index for the inverse. -/
def row : Verb → B057.Person → String × String × String
  | .cut, .third => ("lunāti","lunītas","lunanti")
  | .cut, .addressee => ("lunāsi","lunīthas","lunītha")
  | .cut, .speaker => ("lunāmi","lunīvas","lunīmas")
  | .study, .third => ("adhīte","adhīyāte","adhīyate")
  | .study, .addressee => ("adhīṣe","adhīyāthe","adhīdhve")
  | .study, .speaker => ("adhīye","adhīvahe","adhīmahe")
  | .walk, .third => ("aṭati","aṭatas","aṭanti")
  | .walk, .addressee => ("aṭasi","aṭathas","aṭatha")
  | .walk, .speaker => ("aṭāmi","aṭāvas","aṭāmas")

def index (r : Verb) (s : Slot) : String :=
  let line := row r s.person
  match s.number with
  | .singular => line.1 | .dual => line.2.1 | .plural => line.2.2

-- coverage: 6.4.112 | present_eq | Jh expansion to anti produces a vowel onset and suppresses the final ā of śnā.
-- coverage: 6.4.113 | present_eq | Non-pit consonantal tiṅ in the lū grid gives ī in place of the final ā.
-- coverage: 7.1.5 | present_eq | After the non-a-final middle root of study, jh gives at rather than ant.
-- coverage: 6.4.77 | present_eq | Root i of study acquires a glide before vowel-initial endings.
-- connects: Panini.Batch.B159 | Panini.Batch.B156 | present_eq | Expanding jhi before śnā alternation distinguishes lunanti from lunītas.
-- connects: Panini.Batch.B160 | Panini.Batch.B154 | present_eq | The middle plural expansion produces the environment for the root glide of adhīyate.
theorem present_eq (r : Verb) (s : Slot) : present r s = index r s := by
  rcases s with ⟨p,n⟩
  cases r <;> cases p <;> cases n <;> rfl

/-! ## From B057 plans to word sequences -/

structure Phrase where
  before : List String
  following : String
  deriving DecidableEq, Repr

private def spoken (r : Verb) : B057.Mark → String
  | .ordinary s _ => present r s
  | .lot e => verbal r (replacement e)

private def render (r : Verb) (c : Clause) : Phrase :=
  ⟨c.preliminary.map (fun x => spoken r x.2), present r c.following.slot⟩

def iterate (r : Verb) (arg extra : Nat) (intensity : Bool) (v : FiniteVerb) : List Phrase :=
  if v.time = .present then
    (B057.iterated ⟨r.root, arg⟩ extra intensity v).map (render r)
  else []

def group (r : Verb) (x y : Nat) (others : List Nat) (v : FiniteVerb) : List Phrase :=
  if v.time = .present then
    (B057.coordinated ⟨r.root,x⟩ ⟨r.root,y⟩
      (others.map (fun i => ⟨r.root,i⟩)) v).map (render r)
  else []

def utter (n : Nat) (first last : String) : Phrase := ⟨List.replicate n first, last⟩

def substitutes (r : Verb) (s : Slot) (n : Nat) : List Phrase :=
  [utter n (fixed r false) (present r s)] ++
    if s = secondPlural then [utter n (fixed r true) (present r s)] else []

private theorem projected (r : Verb) (v : FiniteVerb) (args : List Nat) (p : B057.Plan) :
    render r (B057.realize v (args.map (fun i => ⟨r.root,i⟩)) p) =
      utter args.length (match p with
        | .ordinary => present r v.slot
        | .substitute => fixed r false
        | .retainPlural => fixed r true) (present r v.slot) := by
  have const (x : String) :
      args.map (fun _ => x) = List.replicate args.length x := by
    induction args <;> simp_all [List.replicate_succ]
  cases p <;> simp only [render, B057.realize, List.map_map, Function.comp_def,
    B057.mark, spoken, utter, const] <;> rfl

private theorem plans (r : Verb) (v : FiniteVerb) (args : List Nat) :
    ((B057.lotPlans v.slot).map
      (B057.realize v (args.map (fun i => ⟨r.root,i⟩)))).map (render r) =
      substitutes r v.slot args.length := by
  by_cases h : v.slot = secondPlural <;>
    simp only [B057.lotPlans, substitutes, if_pos, if_neg, if_false, h, List.map_cons, List.map_nil,
      projected, List.cons_append, List.nil_append]

-- coverage: 3.4.2 | iterate_eq | Further performance or intensity yields two copies with the retained ending optional only for second plural.
-- coverage: 3.4.4 | iterate_eq | The agreeing present follower must have the identical lexical root throughout the three-root sample.
-- connects: Panini.Batch.B057 | Panini.Derivation.VerbalStem | iterate_eq | The preserved agreement index inflects the following verb while both earlier tokens have fixed shape.
theorem iterate_eq (r : Verb) (arg extra : Nat) (intensity : Bool) (v : FiniteVerb) :
    iterate r arg extra intensity v =
      if v.time = .present ∧ (extra > 0 ∨ intensity = true) ∧ r.root = v.root then
        substitutes r v.slot 2 else [] := by
  unfold iterate B057.iterated
  by_cases h : v.time = .present
  · simp only [h, true_and, if_true]
    split
    · exact plans r v [arg,arg]
    · rfl
  · simp [h]

private theorem covers_iff (r : Verb) (g : B057.Root) :
    B057.covers g r.root = true ↔ r.root = g := by
  cases r <;> cases g <;> decide

private theorem group_test (r : Verb) (x y : Nat) (others : List Nat) (g : B057.Root) :
    B057.properGroup ⟨r.root,x⟩ ⟨r.root,y⟩ (others.map (fun i => ⟨r.root,i⟩)) g = true ↔
      x ≠ y ∧ r.root = g := by
  simp [B057.properGroup, List.all_eq_true, covers_iff, List.mem_map]
  exact fun _ h _ _ => h

-- coverage: 3.4.3 | group_eq | Distinct initial arguments admit ordinary agreement alongside hi or sva, with a further uniform option for second plural.
-- coverage: 3.4.5 | group_eq | One verb covers different objects of its action. A different following root cannot summarize these three verbs.
-- connects: Panini.Batch.B057 | Panini.Grammar.Personal | group_eq | The ordinary choice repeats all inflectional material while the loṭ alternatives keep the head's agreement only in the follower.
theorem group_eq (r : Verb) (x y : Nat) (others : List Nat) (v : FiniteVerb) :
    group r x y others v =
      if v.time = .present ∧ x ≠ y ∧ r.root = v.root then
        utter (others.length + 2) (present r v.slot) (present r v.slot) ::
          substitutes r v.slot (others.length + 2)
      else [] := by
  unfold group B057.coordinated
  simp only [group_test]
  by_cases ht : v.time = .present
  · simp only [ht, true_and, if_true]
    split
    · rw [List.map_cons, List.map_cons]
      exact congr (congrArg List.cons (projected r v (x :: y :: others) .ordinary))
        (plans r v (x :: y :: others))
    · rfl
  · simp [ht]

/-- A supplied agreement slot can be read from the following word
without the repeated words, the argument references or the intensity. -/
def slots : List Slot :=
  [B057.Person.third, .addressee, .speaker].flatMap fun p =>
    [⟨p, .singular⟩, ⟨p, .dual⟩, ⟨p, .plural⟩]

def readHead (w : String) : Option (Verb × Slot) :=
  (([Verb.cut, .study, .walk].flatMap fun r => slots.map (r, ·))).find?
    (fun (r,s) => index r s == w)

theorem read_present (r : Verb) (s : Slot) : readHead (present r s) = some (r,s) := by
  rw [present_eq]
  rcases s with ⟨p,n⟩
  cases r <;> cases p <;> cases n <;> decide +kernel

theorem read_substitute (r : Verb) (s : Slot) (n : Nat) (x : Phrase)
    (hx : x ∈ substitutes r s n) : readHead x.following = some (r,s) := by
  unfold substitutes at hx
  split at hx <;> simp only [List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl <;> exact read_present _ _
  · subst x; exact read_present _ _

/-- The preliminary words must be replayed. Recognizing a head does
not license two different earlier forms or a plural retention elsewhere. -/
def decode (x : Phrase) : List (Verb × Slot) :=
  (readHead x.following).toList.filter fun rs => x ∈ substitutes rs.1 rs.2 2

theorem decode_iff (x : Phrase) (r : Verb) (s : Slot) :
    (r,s) ∈ decode x ↔ x ∈ substitutes r s 2 := by
  simp only [decode, List.mem_filter, Option.mem_toList, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨read_substitute r s 2 x h,h⟩⟩

theorem inverse (r : Verb) (arg extra : Nat) (intensity : Bool) (v : FiniteVerb) (x : Phrase) :
    x ∈ iterate r arg extra intensity v ↔
      v.time = .present ∧ (extra > 0 ∨ intensity = true) ∧
      r.root = v.root ∧ (r,v.slot) ∈ decode x := by
  rw [iterate_eq, decode_iff]
  split <;> rename_i h
  · simp [h.1, h.2.1, h.2.2]
  · simp only [List.not_mem_nil]
    exact iff_of_false id (fun a => h ⟨a.1, a.2.1, a.2.2.1⟩)

theorem unique (x : Phrase) {r r' : Verb} {s s' : Slot}
    (h : (r,s) ∈ decode x) (h' : (r',s') ∈ decode x) : r = r' ∧ s = s' := by
  have a := read_substitute _ _ _ _ ((decode_iff ..).mp h)
  have b := read_substitute _ _ _ _ ((decode_iff ..).mp h')
  exact Prod.mk.inj (Option.some.inj (a.symm.trans b))

/-- Even a successful full replay does not identify repetition
as opposed to intensity, or a distinct-object coordination whose
argument words have been omitted. -/
theorem overlap (r : Verb) (s : Slot) (i j : Nat) (h : i ≠ j) :
    let v : FiniteVerb := ⟨r.root,s,.present⟩
    iterate r i 0 true v = iterate r j 1 false v ∧
    group r i j [] v =
      utter 2 (present r s) (present r s) :: iterate r i 0 true v ∧
    iterate r i 0 true v ≠ [] ∧ group r i i [] v = [] := by
  simp [iterate_eq, group_eq, h, substitutes]

theorem distinguish (r : Verb) (s : Slot) :
    fixed r false ≠ fixed r true ∧ present r s ≠ fixed r false ∧
      present r s ≠ fixed r true := by
  rw [present_eq]
  rcases s with ⟨p,n⟩
  cases r <;> cases p <;> cases n <;> decide +kernel

theorem alternatives (r : Verb) (s : Slot) (i j : Nat) (others : List Nat) (h : i ≠ j) :
    let v : FiniteVerb := ⟨r.root,s,.present⟩
    (group r i j others v).Nodup ∧
    (group r i j others v).length = if s = secondPlural then 3 else 2 := by
  have hs := distinguish r s
  have rep (x y : String) :
      utter (others.length + 2) x (present r s) = utter (others.length + 2) y (present r s) ↔
        x = y := by
    simp only [utter, Phrase.mk.injEq, and_true, List.replicate_succ, List.cons.injEq]
    exact ⟨fun a => a.1, by rintro rfl; simp⟩
  by_cases hp : s = secondPlural
  · subst s
    simp [group_eq, h, substitutes, rep, hs.1, hs.2.1, hs.2.2]
  · simp [group_eq, h, hp, substitutes, rep, hs.1, hs.2.1, hs.2.2]

/-! ## Coordination across roots

For the three foods we supply the athematic pair bhuṅkte and
bhuṅkṣva from the lexicon. We compute the others from their thematic
bases and present third singular or active hi as selected. This small
renderer is only called on the specified actions in that slot.
-/

private def foodWord (a : Action) (m : B057.Mark) : String :=
  if a.root = .bhuj then
    match m with | .lot .sva => "bhuṅkṣva" | _ => "bhuṅkte"
  else
    let front := if a.root = .pa then "pib" else "khād"
    let ender := match m with
      | .lot e => replacement e
      | .ordinary s _ => Personal.realize .lat (agreement s) .parasmai
    front ++ VerbalStem.boundary ender

def third : Slot := ⟨.third,.singular⟩

def eating (head : B057.Root) : List Phrase :=
  (B057.coordinated ⟨.bhuj,1⟩ ⟨.pa,2⟩ [⟨.khad,3⟩] ⟨head,third,.present⟩).map fun c =>
    ⟨c.preliminary.map fun (a,m) => foodWord a m,
     "abhyavahar" ++ VerbalStem.boundary
       (Personal.realize .lat (agreement c.following.slot) .parasmai)⟩

-- coverage: 3.4.5 | food_words | The given eating, drinking and chewing group needs the inclusive abhyavahāra head and keeps each member's individual pada.
-- connects: Panini.Batch.B057 | Panini.Derivation.VerbalStem | food_words | The shared covering predicate controls actual thematic piba and khāda beside the supplied middle bhuṅkṣva.
theorem food_words (head : B057.Root) :
    eating head = if head = .consume then
      [⟨["bhuṅkte","pibati","khādati"], "abhyavaharati"⟩,
       ⟨["bhuṅkṣva","piba","khāda"], "abhyavaharati"⟩] else [] := by
  cases head <;> rfl

example : iterate .cut 2 3 false ⟨.lu,secondPlural,.present⟩ =
      [⟨["lunīhi","lunīhi"], "lunītha"⟩, ⟨["lunīta","lunīta"], "lunītha"⟩] ∧
    iterate .study 1 0 true ⟨.adhi,third,.present⟩ = [⟨["adhīṣva","adhīṣva"], "adhīte"⟩] ∧
    iterate .study 1 0 true ⟨.path,third,.present⟩ = [] ∧
    iterate .cut 2 1 false ⟨.chid,third,.present⟩ = [] := by exact ⟨rfl,rfl,rfl,rfl⟩

example : decode ⟨["adhīdhvam","adhīdhvam"],"adhīdhve"⟩ = [(.study,secondPlural)] ∧
    decode ⟨["adhīdhvam","adhīdhvam"],"adhīte"⟩ = [] ∧
    decode ⟨["lunīhi","lunīta"],"lunītha"⟩ = [] ∧
    decode ⟨["aṭa","aṭa"],"aṭanti"⟩ = [(.walk,⟨.third,.plural⟩)] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-! ## Linked Vedic tense alternatives

The baseline modifier is present. We test its additional alternatives
against the actual third-person outputs for bhid. The perfect is fully
spelled, and the remaining records are the intermediate results of
Tense. A linked past form can still be interpreted at a nonpast head.
-/

def mapTense : B057.Lakara → Option Tense.Selection
  | .lat => some .lat | .lung => some .lung
  | .lang => some .lang | .lit => some .lit
  | _ => none

def times (reg : B057.Register) (link : Option Nat) (a : B057.Anchor) :
    List Tense.Selection :=
  (B057.vedicTenses reg ⟨link, .present⟩ a [.lat]).filterMap mapTense

def bhid (reg : B057.Register) (link : Option Nat) (a : B057.Anchor) (n : B063.Count) :=
  (times reg link a).flatMap (Tense.realize n)

def sense (link : Option Nat) (a : B057.Anchor) (x : Tense.Outcome) :=
  B057.interpret ⟨link, if Tense.kind x = .lat then .present else .past⟩ a

theorem times_eq (reg : B057.Register) (link : Option Nat) (a : B057.Anchor) :
    times reg link a = if reg = .vedic ∧ link = some a.id then
      [.lat,.lung,.lang,.lit] else [.lat] := by
  unfold times B057.vedicTenses
  split <;> rfl

-- coverage: 3.4.6 | bhid_iff | Across head times, a linked Vedic bhid alternative retains the present and gains the two aorist paths, imperfect and perfect.
-- connects: Panini.Batch.B057 | Panini.Derivation.Tense | bhid_iff | The added tense choices admit exactly the independently recoverable outputs at each third-person number.
theorem bhid_iff (reg : B057.Register) (link : Option Nat) (a : B057.Anchor) (n : B063.Count)
    (x : Tense.Outcome) :
    x ∈ bhid reg link a n ↔
      Tense.numbers x = [n] ∧ (Tense.kind x = .lat ∨
        (reg = .vedic ∧ link = some a.id ∧ Tense.kind x ∈ [.lung,.lang,.lit])) := by
  have eligible : Tense.kind x ∈ times reg link a ↔
      Tense.kind x = .lat ∨
        (reg = .vedic ∧ link = some a.id ∧ Tense.kind x ∈ [.lung,.lang,.lit]) := by
    rw [times_eq]
    by_cases h : reg = .vedic ∧ link = some a.id
    · simp [h.1,h.2]
    · rw [if_neg h, ← and_assoc]
      simp [h]
  rw [bhid, List.mem_flatMap, ← eligible]
  constructor
  · rintro ⟨s,hs,hx⟩
    obtain ⟨ht,hn⟩ := Tense.recover _ _ _ hx
    exact ⟨hn, ht.symm ▸ hs⟩
  · rintro ⟨hn,hs⟩
    have hm : n ∈ Tense.numbers x := hn.symm ▸ List.mem_cons_self
    exact ⟨_,hs,of_decide_eq_true (List.mem_filter.mp hm).2⟩

-- coverage: 3.4.1 | past_at_head | The generated past-category modifiers all agree with their syntactic governor even across different default times.
-- connects: Panini.Batch.B057 | Panini.Derivation.Tense | past_at_head | Interpreting the recovered past category at the head requires its actual Vedic licensing link.
theorem past_at_head {reg : B057.Register} {link : Option Nat} {a : B057.Anchor}
    {n : B063.Count} {x : Tense.Outcome} (hx : x ∈ bhid reg link a n)
    (past : Tense.kind x ≠ .lat) :
    reg = .vedic ∧ link = some a.id ∧ sense link a x = a.time := by
  obtain ⟨hr,hl,_⟩ := ((bhid_iff ..).mp hx).2.resolve_left past
  exact ⟨hr,hl,by simp [sense, B057.interpret, hl]⟩

theorem bhid_count (reg : B057.Register) (link : Option Nat) (a : B057.Anchor)
    (n : B063.Count) :
    (bhid reg link a n).length = if reg = .vedic ∧ link = some a.id then 5 else 1 := by
  rw [bhid, times_eq]
  split <;> cases n <;> rfl

example : Tense.Outcome.perfect "bibheda" ∈ bhid .vedic (some 3) ⟨3,.present⟩ .sg ∧
    Tense.Outcome.perfect "bibheda" ∉ bhid .vedic (some 4) ⟨3,.present⟩ .sg ∧
    Tense.Outcome.perfect "bibheda" ∉ bhid .ordinary (some 3) ⟨3,.present⟩ .sg := by
  decide +kernel

/-! ## Liṅ and leṭ in an independently established liṅ sense

The ordinary alternative comes from a supplied liṅ license. In Vedic
usage B057 first extends it, then B058 filters those candidates by
meaning. The two tested slots are the patāti and patāma examples under
3.4.7–8. Take pat as supplied verbal material only in the citations.
For general leṭ we expose the augment and ending options separately,
without generalizing the attestation of any combination to all roots.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.98.htm
-/

def label : B057.Affix → String
  | .finite .ling => "लिङ्"
  | .finite .letVedic => "लेट्"
  | _ => ""

def moods (reg : B057.Register) (m : B058.Modality) : List B057.Affix :=
  let xs := B057.vedicMood reg [.finite .ling]
  match reg with
  | .ordinary => xs
  | .vedic => xs.filter fun x => label x ∈ B058.vedicMoods .vedic m

-- coverage: 3.4.7 | mood_exact | With a liṅ reading, Vedic leṭ coexists with liṅ outside the special meanings.
-- coverage: 3.4.8 | mood_exact | A conditional bargain or feared consequence retains only leṭ in Vedic usage, with ordinary liṅ unchanged.
-- connects: Panini.Batch.B057 | Panini.Batch.B058 | mood_exact | Resolve the optional leṭ offer against the two later obligatory cases.
theorem mood_exact (reg : B057.Register) (m : B058.Modality) :
    moods reg m =
      if reg = .ordinary then [.finite .ling]
      else if m = .otherLin then [.finite .ling, .finite .letVedic]
      else [.finite .letVedic] := by
  cases reg <;> cases m <;> rfl

inductive Position where
  | thirdSingular | firstPlural
  deriving DecidableEq

def letBody (pos : Position) (long drop : Bool) : B062.Sounds :=
  match pos with
  | .thirdSingular => B062.subjunctive long false drop false .para .prathama .sg
  | .firstPlural => B062.subjunctive long false false drop .para .uttama .pl

/-- Preserve optative marker information, as later liṅ operations
need not concern leṭ. These are ending records before stem attachment. -/
inductive Ending where
  | opt (o : B062.Optative)
  | subj (w : B062.Sounds)
  deriving DecidableEq

def endings (reg : B057.Register) (m : B058.Modality) (p : Position) : List Ending :=
  (moods reg m).flatMap fun x =>
    match x with
    | .finite .ling => [.opt (match p with
      | .thirdSingular => B062.ling .potential .para .prathama .sg
      | .firstPlural => B062.ling .potential .para .uttama .pl)]
    | .finite .letVedic =>
      [false,true].flatMap fun l => [false,true].map fun d => .subj (letBody p l d)
    | _ => []

-- coverage: 3.4.94 | mood_recovery | Both augment quantities give distinct leṭ ending records in two slots.
-- coverage: 3.4.97 | mood_recovery | Third singular permits both retention and removal of i.
-- coverage: 3.4.98 | mood_recovery | First plural permits both retention and removal of s.
-- connects: Panini.Batch.B058 | Panini.Batch.B062 | mood_recovery | The licensed endings distinguish optional from compulsory leṭ, but a leṭ ending alone cannot identify the special meaning.
theorem mood_recovery (reg : B057.Register) (m : B058.Modality) (p : Position) :
    let xs := endings reg m p
    xs.Nodup ∧ xs.length = (if reg = .ordinary then 1 else if m = .otherLin then 5 else 4) ∧
      ((∀ q, Ending.opt q ∉ xs) ↔ reg = .vedic ∧ m ≠ .otherLin) ∧
      (∀ l d, Ending.subj (letBody p l d) ∈ xs ↔ reg = .vedic) := by
  have absent (xs : List Ending) :
      (∀ q, Ending.opt q ∉ xs) ↔ xs.all (fun e => match e with
        | .opt _ => false | .subj _ => true) = true := by
    rw [List.all_eq_true]
    constructor
    · intro h e he
      cases e with
      | opt q => exact (h q he).elim
      | subj _ => rfl
    · intro h q hq
      cases h _ hq
  dsimp only
  rw [absent]
  cases reg <;> cases m <;> cases p <;> decide +kernel

def patCitation (reg : B057.Register) (m : B058.Modality) (p : Position) : Option String :=
  let word := letBody p true (decide (p = .firstPlural))
  if .subj word ∈ endings reg m p then some ("pat" ++ Personal.spell word) else none

example : patCitation .vedic .otherLin .thirdSingular = some "patāti" ∧
    patCitation .vedic .fearedConsequence .firstPlural = some "patāma" ∧
    patCitation .ordinary .otherLin .thirdSingular = none := by decide

end Panini.Derivation.RepeatedActions
