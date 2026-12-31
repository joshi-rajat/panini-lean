import Panini.Whole.CopyStem
import Panini.Certified.RootFormation
import Panini.Certified.AugmentChoices
import Panini.Certified.Retention
import Panini.Certified.StemChanges

/-!
# How iṭ changes both the copy and the nasal of desiderative dambh

Scope is the synthetic branch of 3.1.7 for the simple root dambh. Its
dictionary key is "dambh" (SLP1 "damB" in AugmentChoices). In the
derivation we retain the underlying dental n of danbhu, cf. the Nyāsa
on 7.4.56 and 1.2.10. The san suffix is ārdhadhātuka and has already
lost its marker n. The analysis supplies the semantic relation and the
two participants. Analytic desire, other roots in 7.2.49, the rest of
7.2.37–48 and repeated or lexical san are outside this construction.

The Kāśikā contrasts didambhiṣati with dhipsati and dhīpsati. Our
outputs stop before the tripādī and inflection. Thus bh still appears
and the augmented form still has n and dental s. A bare s permits both
root substitutions. Only an actual substitution licenses erasing the
copy, then the new iK nucleus before the cluster licenses kit and hence
loss of n. Initial iṭ instead leaves the copy for regular reduction
and 7.4.79. In both paths the selected host includes the whole suffix.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.56.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.79.htm
-/

namespace Panini.Whole.SanIt

open Certified Batch
open B126 (Form Phone)
open RootFormation (Context Step)

inductive Ending where
  | bare | augmented
  deriving DecidableEq

def Ending.text : Ending → List Char
  | .bare => ['s','a']
  | .augmented => ['i','s','a']

def Ending.phones : Ending → Form
  | .bare => [.p .s,.p .a]
  | .augmented => [.p .i,.p .s,.p .a]

def proposed (x : Context) : Step := .add x.word .san

def site (a : Step) (s : Ending) : AugmentChoices.Query :=
  match a with
  | .add w .san =>
    {root := if w == "dambh" then "damB" else "", affix := .san,
     onset := 's', tail := ['a'], out := s.text}
  | _ => {root := "", onset := 's', tail := ['a'], out := s.text}

def Domain (x : Context) : Prop :=
  x.word = "dambh" ∧ x.history = .other ∧ x.unit = .root ∧
    x.predicate = .want ∧ x.agent = x.innerAgent ∧ x.relation = .object

def grant (x : Context) :=
  x.word == "dambh" && x.history == .other &&
    RootFormation.run RootFormation.desire ⟨x,proposed x⟩

theorem grant_iff (x : Context) : grant x ↔ Domain x := by
  simp +contextual [grant, RootFormation.exactDesire.iff_spec, RootFormation.verbalWish,
    RootFormation.OptionOf, proposed, Domain, and_assoc]

def Issued (x : Context) (a : Step) (s : Ending) :=
  x.word = "dambh" ∧ x.history = .other ∧ a = .add x.word .san ∧
    RootFormation.verbalWish ⟨x,a⟩ ∧ AugmentChoices.SanOption (site a s)

def issue (x : Context) : List (Step × Ending) :=
  if grant x then
    ([Ending.bare, .augmented].filter fun s =>
      AugmentChoices.sanOptionRun (site (proposed x) s)).map (proposed x, ·)
  else []

-- connects: Panini.Certified.RootFormation | Panini.Certified.AugmentChoices | issue_iff | A licensed synthetic san at the desire boundary supplies the host for the optional iṭ test.
theorem issue_iff (x : Context) (a : Step) (s : Ending) :
    (a,s) ∈ issue x ↔ Issued x a s := by
  have both : s ∈ [Ending.bare,.augmented] := by cases s <;> simp
  simp only [issue,List.mem_ite_nil_right,List.mem_map,List.mem_filter,Prod.mk.injEq,
    AugmentChoices.exactSanOption.iff_spec,grant,Bool.and_eq_true,beq_iff_eq,
    RootFormation.exactDesire.iff_spec,Issued]
  constructor
  · rintro ⟨⟨⟨hw,hh⟩,hd⟩,_,⟨_,ok⟩,rfl,rfl⟩
    exact ⟨hw,hh,rfl,hd,ok⟩
  · rintro ⟨hw,hh,rfl,hd,ok⟩
    exact ⟨⟨⟨hw,hh⟩,hd⟩,s,⟨both,ok⟩,rfl,rfl⟩

theorem issue_progress {x : Context} (h : Domain x) :
    issue x = [(proposed x,.bare),(proposed x,.augmented)] := by
  rw [issue,if_pos ((grant_iff x).mpr h)]
  unfold proposed
  rw [h.1]
  rfl

def affix : Pass Context Step Ending where
  accepts := Domain
  allows := Issued
  run := issue
  checked := issue_iff
  progress := by
    intro x
    constructor
    · intro h
      exact ⟨proposed x,.bare,(issue_iff _ _ _).mp (by simp [issue_progress h])⟩
    · rintro ⟨_,_,hw,hh,_,⟨hu,hp,ha,hr,_⟩,_⟩
      exact ⟨hw,hh,hu,hp,ha,hr⟩

/-! The new nucleus of iṭ moves the s out of the first ekāc. -/

def original : Form := [.p .d,.p .a,.p .n,.p .bh]

def host : Ending → B123.Host
  | .bare => .two [.d] .a [.n,.bh,.s] .a []
  | .augmented => .many [.d] .a [.n,.bh] .i [.s] (some (.a,[]))

def source (s : Ending) : CopyStem.Input := ({inside := .san},.root 0 (host s))

theorem joined (s : Ending) : CopyStem.render (host s).text = original ++ s.phones := by
  cases s <;> rfl

inductive Quantity where
  | short | long
  deriving DecidableEq

def Quantity.phone : Quantity → Phone
  | .short => .p .i
  | .long => .ii

def Quantity.slp : Quantity → Char
  | .short => 'i'
  | .long => 'I'

def event (s : Ending) (b : CopyStem.Pair) (v : Quantity) : RepeatedBase.Desire :=
  {root := .dambh, trigger := b.why, right := s.phones, proposed := .vowel [v.phone]}

def afterChange (s : Ending) (v : Quantity) : Form :=
  [.p .d,v.phone,.p .n,.p .bh] ++ s.phones

def erase (s : Ending) (b : CopyStem.Pair) (v : Quantity) : RepeatedBase.Loss :=
  ⟨event s b v,CopyStem.render b.raw.abhyaasa,afterChange s v,afterChange s v⟩

/-- The retention classifier uses the representative for each vowel length.
The actual phoneme and its length are kept separately for the nasal edit. -/
def mark (s : Ending) (v : Phone) : Retention.Request :=
  {left := [some {entry := .other, first := .d, rest := [v.radical,.n,.bh]}],
   suffix := .san, front := match s with
     | .bare => .ordinary .s
     | .augmented => .itAugment
   result := .asK, markers := [.n]}

def nasal (s : Ending) (v : Char) (kit : Bool) : StemChanges.Middle :=
  {left := ['d',v], penult := 'n', last := 'B', out := ['d',v,'B'],
   following := {
     tag := .san, sounds := s.text, secondary := true,
     it := s == .augmented, marks := if kit then ['k','n'] else ['n']}}

def dropN (s : Ending) (v : Quantity) : Form :=
  [.p .d,v.phone,.p .bh] ++ s.phones

/-- Compare the actual phone strings with the SLP1 queries. This decoder
is deliberately restricted to the sounds in the current derivation. -/
def decodeSegment : Char → Option Phone
  | 'd' => some (.p .d)
  | 'a' => some (.p .a)
  | 'n' => some (.p .n)
  | 'B' => some (.p .bh)
  | 's' => some (.p .s)
  | 'i' => some (.p .i)
  | 'I' => some .ii
  | _ => none

theorem transport (s : Ending) (v : Quantity) (b : CopyStem.Pair) :
    let m := nasal s v.slp true
    s.text.mapM decodeSegment = some s.phones ∧
    (m.old ++ m.following.sounds).mapM decodeSegment = some (erase s b v).result ∧
    (m.out ++ m.following.sounds).mapM decodeSegment = some (dropN s v) := by
  cases s <;> cases v <;> exact ⟨rfl,rfl,rfl⟩

def change (s : Ending) (b : CopyStem.Pair) (v : Quantity) :=
  let kit := Retention.sanMark Retention.closedIk (mark s v.phone)
  RepeatedBase.twoQuantities (event s b v) && RepeatedBase.removeCopy (erase s b v) &&
    kit && StemChanges.edit StemChanges.Middle.applicable .drop (nasal s v.slp kit)

def Changed (s : Ending) (b : CopyStem.Pair) (v : Quantity) : Prop :=
  RepeatedBase.TwoSpec (event s b v) ∧ RepeatedBase.LossSpec (erase s b v) ∧
  Retention.sanSpec Retention.Closed (mark s v.phone) ∧
  StemChanges.RegularN (nasal s v.slp true)

-- connects: Panini.Certified.RepeatedBase | Panini.Certified.Retention | change_iff | The substituted i or ī supplies the iK nucleus before n and bh in the kit test of the surviving suffix.
-- connects: Panini.Certified.Retention | Panini.Certified.StemChanges | change_iff | Feed the computed kit status to the penultimate n deletion after the root substitution.
theorem change_iff (s : Ending) (b : CopyStem.Pair) (v : Quantity) :
    change s b v ↔ Changed s b v := by
  simp only [change,Changed,Bool.and_eq_true,RepeatedBase.exactDambh.iff_spec,
    RepeatedBase.exactCopyLoss.iff_spec,StemChanges.exactRegularN.iff_spec,
    ← Retention.exactSanClosed.iff_spec,and_assoc]
  cases Retention.sanMark Retention.closedIk (mark s v.phone) <;> simp

/-- Reduction is a fallback only if no exceptional root substitution
was licensed. Failure of a later step on one candidate cannot enable it. -/
def regular (s : Ending) (b : CopyStem.Pair) :=
  !RepeatedBase.twoQuantities (event s b .short) &&
  !RepeatedBase.twoQuantities (event s b .long) &&
  !Retention.sanMark Retention.closedIk (mark s (.p .a)) &&
  !StemChanges.edit StemChanges.Middle.applicable .drop (nasal s 'a' false)

def Regular (s : Ending) (b : CopyStem.Pair) : Prop :=
  (∀ v, ¬ RepeatedBase.TwoSpec (event s b v)) ∧
  ¬ Retention.sanSpec Retention.Closed (mark s (.p .a)) ∧
  ¬ StemChanges.RegularN (nasal s 'a' false)

theorem regular_iff (s : Ending) (b : CopyStem.Pair) :
    regular s b ↔ Regular s b := by
  simp only [regular,Regular,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    RepeatedBase.exactDambh.iff_spec,Retention.exactSanClosed.iff_spec,
    StemChanges.exactRegularN.iff_spec]
  constructor
  · rintro ⟨⟨⟨h,k⟩,m⟩,n⟩
    exact ⟨fun v => by cases v <;> assumption,m,n⟩
  · rintro ⟨h,m,n⟩
    exact ⟨⟨⟨h .short,h .long⟩,m⟩,n⟩

def retouch (s : Ending) (b : CopyStem.Pair) (e : CopyStem.Edit) : RepeatedBase.Copy :=
  {trigger := b.why, root := "dambh", form := e.2, base := original ++ s.phones,
   out := e.2.dropLast ++ [.p .i]}

inductive Edit where
  | loss (v : Quantity)
  | retained (e : CopyStem.Edit) (w : Form)
  deriving DecidableEq

def edits (s : Ending) (b : CopyStem.Pair) : List (Edit × Form) :=
  (([Quantity.short,.long].filter (change s b)).map fun v =>
    (Edit.loss v,dropN s v)) ++
  (if regular s b then
    ((CopyStem.finish.run b).filter fun z => RepeatedBase.sanA (retouch s b z.1)).map
      fun z => (Edit.retained z.1 z.2,(retouch s b z.1).out ++ z.2.drop z.1.2.length)
   else [])

def Edited (s : Ending) (b : CopyStem.Pair) (t : Edit) (o : Form) : Prop :=
  match t with
  | .loss v => Changed s b v ∧ o = dropN s v
  | .retained e w => Regular s b ∧ CopyStem.Written b e w ∧
    RepeatedBase.SanASpec (retouch s b e) ∧
    o = (retouch s b e).out ++ w.drop e.2.length

-- connects: Panini.Whole.CopyStem | Panini.Certified.RepeatedBase | edits_iff | Delete the selected copy only on an exceptional root edit. Otherwise reduce the same raw copy and replace its final short a.
theorem edits_iff (s : Ending) (b : CopyStem.Pair) (t : Edit) (o : Form) :
    (t,o) ∈ edits s b ↔ Edited s b t o := by
  have allV (v : Quantity) : v ∈ [Quantity.short,.long] := by cases v <;> simp
  cases t <;> simp [edits,Edited,List.mem_ite_nil_right,List.mem_map,List.mem_filter,
    CopyStem.finish,CopyStem.transcribe_iff,change_iff,regular_iff,allV,
    RepeatedBase.exactSanA.iff_spec,and_assoc,eq_comm (a := o)]
  · constructor
    · rintro ⟨_,hc,rfl,ho⟩
      exact ⟨hc,ho⟩
    · rintro ⟨hc,ho⟩
      exact ⟨_,hc,rfl,ho⟩
  · intro _
    constructor
    · rintro ⟨_,_,_,hw,ha,rfl,rfl,ho⟩
      exact ⟨hw,ha,ho⟩
    · rintro ⟨hw,ha,ho⟩
      exact ⟨_,_,_,hw,ha,rfl,rfl,ho⟩

abbrev Path := CopyStem.Position × CopyStem.Pair × Edit

def expand (s : Ending) : List (Path × Form) :=
  (CopyStem.select.run (source s)).flatMap fun (p,b) =>
    (edits s b).map fun (t,o) => ((p,b,t),o)

def Expanded (s : Ending) (p : Path) (o : Form) : Prop :=
  CopyStem.Issued (source s) p.1 p.2.1 ∧ Edited s p.2.1 p.2.2 o

theorem expand_iff (s : Ending) (p : Path) (o : Form) :
    (p,o) ∈ expand s ↔ Expanded s p o := by
  rcases p with ⟨l,b,t⟩
  simp only [expand,List.mem_flatMap,List.mem_map,Prod.exists,Prod.mk.injEq,
    CopyStem.select,CopyStem.start_iff,edits_iff,Expanded]
  constructor
  · rintro ⟨_,_,h,_,_,k,⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨h,k⟩
  · rintro ⟨h,k⟩
    exact ⟨l,b,h,t,o,k,⟨rfl,rfl,rfl⟩,rfl⟩

def kept : Form := [.p .d,.p .i] ++ original ++ Ending.augmented.phones

theorem bare_outputs :
    (expand .bare).map Prod.snd = [dropN .bare .short,dropN .bare .long] := by rfl

theorem augmented_outputs : (expand .augmented).map Prod.snd = [kept] := by rfl

def reduce : Pass Ending Path Form where
  accepts _ := True
  allows := Expanded
  run := expand
  checked := expand_iff
  progress := by
    intro s
    constructor
    · intro _
      have h : expand s ≠ [] := by
        intro eq
        cases s with
        | bare => have := bare_outputs; simp [eq] at this
        | augmented => have := augmented_outputs; simp [eq] at this
      obtain ⟨⟨p,o⟩,tail,hp⟩ := List.exists_cons_of_ne_nil h
      exact ⟨p,o,(expand_iff _ _ _).mp (by simp [hp])⟩
    · exact fun _ => trivial

abbrev Trace := Step × Ending × Path

def pipeline : Pass Context Trace Form := affix.chain reduce (fun _ _ _ _ => True.intro)

def Derivation (x : Context) (t : Trace) (o : Form) : Prop :=
  Issued x t.1 t.2.1 ∧ Expanded t.2.1 t.2.2 o

-- connects: Panini.Certified.AugmentChoices | Panini.Whole.CopyStem | sound_complete | The realized san with or without iṭ changes the end of the first ekāc and licenses different continuations on the selected occurrence.
-- connects: Panini.Certified.AugmentChoices | Panini.Certified.RepeatedBase | sound_complete | On dambh the bare suffix feeds two root changes and loss, while iṭ keeps the reduplicant for its own vowel replacement.
theorem sound_complete (x : Context) (t : Trace) (o : Form) :
    (t,o) ∈ pipeline.run x ↔ Derivation x t o := pipeline.checked x t o

theorem progress {x : Context} (h : Domain x) :
    pipeline.outputs x = [dropN .bare .short,dropN .bare .long,kept] := by
  rw [pipeline,Pass.outputs_chain]
  change ((issue x).map Prod.snd).flatMap (fun s => (expand s).map Prod.snd) = _
  rw [issue_progress h]
  simp [bare_outputs,augmented_outputs]

theorem rejection (x : Context) : pipeline.run x = [] ↔ ¬ Domain x := by
  change pipeline.run x = [] ↔ ¬ pipeline.accepts x
  rw [pipeline.productive]
  simp

/-- Eliminate the search and its histories. The characterization uses
only the desire context and spelled sounds at this intermediate stage. -/
theorem forms_iff (x : Context) (o : Form) :
    o ∈ pipeline.outputs x ↔ Domain x ∧
      (o = [.p .d,.p .i,.p .bh,.p .s,.p .a] ∨
       o = [.p .d,.ii,.p .bh,.p .s,.p .a] ∨
       o = [.p .d,.p .i,.p .d,.p .a,.p .n,.p .bh,.p .i,.p .s,.p .a]) := by
  by_cases h : Domain x
  · rw [progress h,and_iff_right h]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rfl
  · simp [Pass.outputs,(rejection x).mpr h,h]

def lost : Edit → Bool
  | .loss _ => true
  | .retained .. => false

def witness (z : Path × Form) : Form × Bool :=
  (CopyStem.render z.1.2.1.raw.abhyaasa,lost z.1.2.2)

/-- The s in the longer raw copy disappears with that entire copy.
In the augmented branch the first ekāc ends just before iṭ. -/
theorem copy_fate {x : Context} {a : Step} {s : Ending} {p : Path} {o : Form}
    (h : ((a,s,p),o) ∈ pipeline.run x) :
    witness (p,o) =
      match s with
      | .bare => (original ++ [.p .s],true)
      | .augmented => (original,false) := by
  have he := ((sound_complete _ _ _).mp h).2
  have hm := List.mem_map_of_mem (f := witness) ((expand_iff s p o).mpr he)
  cases s with
  | bare =>
    change witness (p,o) ∈ [(original ++ [.p .s],true),(original ++ [.p .s],true)] at hm
    simpa using hm
  | augmented =>
    change witness (p,o) ∈ [(original,false)] at hm
    exact List.mem_singleton.mp hm

/-- Two suffixes, one doubling per suffix and a fixed finite edit menu.
Only terminating list operations occur. All three completed paths differ. -/
theorem bound (x : Context) :
    (pipeline.run x).length ≤ 3 ∧ (pipeline.outputs x).Nodup := by
  by_cases h : Domain x
  · have len := congrArg List.length (progress h)
    simp [Pass.outputs] at len
    rw [len,progress h]
    decide
  · simp [Pass.outputs,(rejection x).mpr h]

private def seek : Context := {word := "dambh", unit := .root, agent := 4, innerAgent := 4}

theorem examples :
    pipeline.outputs seek =
      [[.p .d,.p .i,.p .bh,.p .s,.p .a],
       [.p .d,.ii,.p .bh,.p .s,.p .a],
       [.p .d,.p .i,.p .d,.p .a,.p .n,.p .bh,.p .i,.p .s,.p .a]] ∧
    pipeline.run {seek with innerAgent := 5} = [] ∧
    pipeline.run {seek with history := .desiderative} = [] ∧
    pipeline.run {seek with relation := .instrument} = [] ∧
    pipeline.run {seek with word := "muc"} = [] := by
  exact ⟨progress (by repeat constructor),rfl,rfl,rfl,rfl⟩

theorem no_mixing {x : Context} (h : Domain x) :
    [.p .d,.p .i,.p .bh,.p .i,.p .s,.p .a] ∉ pipeline.outputs x ∧
    [.p .d,.p .i,.p .n,.p .bh,.p .s,.p .a] ∉ pipeline.outputs x ∧
    [.p .d,.p .i,.p .d,.p .a,.p .n,.p .bh,.p .s,.p .a] ∉ pipeline.outputs x := by
  rw [progress h]
  decide

end Panini.Whole.SanIt
