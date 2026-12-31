import Panini.Certified.CompoundLimits
import Panini.Certified.CompoundTails
import Panini.Certified.CompoundSuffixes
import Panini.Whole.Pass

/-!
# From an external referent to the surviving compound ending

The joined branch of 2.2.24 supplies the ordinary śeṣa bahuvrīhi.
The very same ordered tokens supply *all* the constituents tested by
5.4.141–160. A samāsānta can be a replacement or lopa. Even the unchanged
alternative of an optional prescription leaves an entry for this node.
A withdrawn kap never triggers another search for a residual ending.

Readings and controls follow the Kāśikā and the Bālamanoramā on the two
uses of śeṣa, the Nyāsa on non-affix operations under 154, the option
under 149, and the different scopes of 155 and 156.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.24.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.149.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.154.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.155.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.156.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/

Scope. The underlying analysis uses ordered nominal tokens, their cases,
referents and distinct occurrence IDs. Keys are unaccented SLP1 throughout
(the structural 2.2.24 test ignores the spelling). Only the joined reading
is requested. No free phrase, special bahuvrīhi extension, independent
samāsānta from 5.4.68–140, general prohibition outside this window or
later marker deletion, shortening, sandhi, inflection or accent is modeled.
The inputs assume accurate lexical keys, number, technical classes and
senses. The disputed use of lakṣmī as an exclusive singular restriction
overriding nadī (Tattvabodhinī on 151) is outside the linguistic claim.
In particular an ordinary danta, kakuda, kākuda or hṛdaya is not
a nadī stem. On inconsistent metadata the program gives the earlier
replacement phase precedence. Distinct grounds for the same edit remain
distinct explanations. An explicit later dental option licenses retention.
The tail calculation can also be used separately on a formed compound,
including a member whose formation requires a special extension such as
a prādi analysis. Such formation is outside the 2.2.24 wrapper.
-/

namespace Panini.Whole.FinalKap

open Certified
open CompoundsFinal (Frame bare attach)
open CompoundTails

abbrev Token := Coordination.Word × Nat

structure Input where
  left : Token
  right : Token
  before : List Token := []
  target : Nat
  links : List (Nat × Nat × Batch.B023.Vibhakti)
  prior : Coordination.Record := []
  numeral : Bool := false
  name : Bool := false
  vedic : Bool := false
  a : Facts := {}

def group (i : Input) : CompoundLimits.Group :=
  ⟨i.before ++ [i.left,i.right],i.target,i.links,i.prior⟩

def frame (i : Input) : Frame :=
  {kind := .bahu, left := i.left.1.key, right := i.right.1.key,
   earlier := i.before.map (·.1.key), numeral := i.numeral, name := i.name, vedic := i.vedic}

theorem same_members (i : Input) :
    CompoundsFinal.members (frame i) =
      (group i).items.map (fun x => CompoundsFinal.Piece.member x.1.key) := by
  simp [CompoundsFinal.members,group,frame,Function.comp_def]

def valid (i : Input) : Bool :=
  CompoundLimits.manyToOne ⟨group i,.join .bahuvrihi (group i).ids⟩

def Valid (i : Input) : Prop :=
  CompoundLimits.Internal (group i) ∧ (group i).ids.Nodup ∧
    Coordination.Residual i.prior (group i).ids

theorem valid_iff (i : Input) : valid i = true ↔ Valid i := by
  rw [valid,CompoundLimits.exactExternal.iff_spec]
  simp [CompoundLimits.ManyToOne,Coordination.Choice,Valid,group]

def ask (i : Input) (o : Output) : Query := ⟨frame i,o,i.a⟩

def changed (i : Input) (key : String) (m : Substitute) : Output :=
  (bare {frame i with right := key},some m)

def appended (i : Input) : Output := (attach (frame i) kap,none)

private theorem replaces (i : Input) (o : Output) (k : String) (m : Substitute) :
    Replaced (ask i o) k m ↔ o = changed i k m := by
  obtain ⟨x,y⟩ := o
  simp only [Replaced,Realizes,ask,changed,Prod.mk.injEq]
  change (y = some m ∧ CompoundsFinal.Bare ⟨{frame i with right := k},x⟩) ↔ _
  rw [← CompoundSuffixes.unchanged_iff,and_comm]

private theorem keeps (i : Input) (o : Output) :
    Unchanged (ask i o) ↔ o = retain (frame i) := by
  obtain ⟨x,y⟩ := o
  change (y = none ∧ CompoundsFinal.Bare ⟨frame i,x⟩) ↔ _
  rw [← CompoundSuffixes.unchanged_iff,and_comm]
  exact Prod.mk.injEq .. |>.symm |> iff_of_eq

private theorem adds (i : Input) (o : Output) :
    Added (ask i o) kap ↔ o = appended i := by
  obtain ⟨x,y⟩ := o
  change (y = none ∧ CompoundsFinal.Ends ⟨frame i,x⟩ kap) ↔ _
  rw [← CompoundSuffixes.extension_iff,and_comm]
  exact Prod.mk.injEq .. |>.symm |> iff_of_eq

/-! Each probe tests a *whole result*. The second candidate is deliberately
tried even for an obligatory prescription. Its failure is checked locally. -/

inductive Trait where
  | age | verse | feminineName | colorName | dental
  | hump | mountain | palate | full | relation
  deriving DecidableEq

def traits : List Trait :=
  [.age,.verse,.feminineName,.colorName,.dental,.hump,.mountain,.palate,.full,.relation]

def issuer : Trait → Fin 83
  | .age => 73 | .verse => 74 | .feminineName => 75 | .colorName => 76
  | .dental => 77 | .hump => 78 | .mountain => 79 | .palate => 80
  | .full => 81 | .relation => 82

def edit (i : Input) : Trait → Output
  | .age | .verse | .feminineName | .colorName | .dental => changed i "dat" .datr
  | .hump | .mountain => changed i "kakud" .lopa
  | .palate | .full => changed i "kAkud" .lopa
  | .relation => changed i "hfd" .hrd

def test : Trait → Query → Bool
  | .age => teeth (fun f a => countOrSu f && a.indicatesAge)
  | .verse => teeth (fun f _ => f.vedic)
  | .feminineName => teeth (fun f a => a.feminine && f.name)
  | .colorName => varyTeeth colorNames
  | .dental => varyTeeth dentalWords
  | .hump => run .bahu (.change .lopa) false (ending "kakuda" physical)
  | .mountain => run .bahu (.change .lopa) false (ending "kakuda" peak)
  | .palate => run .bahu (.change .lopa) false (ending "kAkuda" (palate ["ud","vi"]))
  | .full => run .bahu (.change .lopa) true (ending "kAkuda" (palate ["pUrRa"]))
  | .relation => run .bahu (.change .hrd) false (ending "hfdaya" heart)

def Evidence : Trait → Query → Prop
  | .age => ageSpec | .verse => verseSpec | .feminineName => toothNameSpec
  | .colorName => colorSpec | .dental => dentalWordsSpec | .hump => humpSpec
  | .mountain => mountainSpec | .palate => palateSpec | .full => fullSpec
  | .relation => heartSpec

private theorem test_iff (t : Trait) (q : Query) : test t q = true ↔ Evidence t q := by
  cases t
  · exact exactAge.iff_spec q
  · exact exactVerse.iff_spec q
  · exact exactToothName.iff_spec q
  · exact exactColors.iff_spec q
  · exact exactDentalWords.iff_spec q
  · exact exactHump.iff_spec q
  · exact exactPeak.iff_spec q
  · exact exactPalate.iff_spec q
  · exact exactFull.iff_spec q
  · exact exactHeart.iff_spec q

private theorem discharge (i : Input) (t : Trait) (o : Output)
    (h : Evidence t (ask i o)) : o = edit i t ∨ o = retain (frame i) := by
  cases t <;>
    simp only [Evidence,ageSpec,verseSpec,toothNameSpec,colorSpec,dentalWordsSpec,
      humpSpec,mountainSpec,palateSpec,fullSpec,heartSpec,edit,replaces,keeps] at h ⊢
  · exact .inl h.2.2.2.2
  · exact .inl h.2.2.2
  · exact .inl h.2.2.2.2
  · exact h.2.2.2.2
  · exact h.2.2.2
  · exact .inl h.2.2.2
  · exact .inl h.2.2.2.2.2.2
  · exact .inl h.2.2.2.2
  · exact h.2.2.2.2
  · exact .inl h.2.2.2.2

def trial (i : Input) (t : Trait) :=
  [edit i t,retain (frame i)].filter (fun o => test t (ask i o))

def early (i : Input) : List (Trait × Output) :=
  traits.flatMap (fun t => (trial i t).map (t,·))

theorem early_iff (i : Input) (t : Trait) (o : Output) :
    (t,o) ∈ early i ↔ Evidence t (ask i o) := by
  have all (s : Trait) : s ∈ traits := by cases s <;> decide
  simp only [early,List.mem_flatMap,List.mem_map,Prod.mk.injEq,trial,
    List.mem_filter,List.mem_cons,List.not_mem_nil,or_false,test_iff]
  constructor
  · rintro ⟨_,_,_,⟨_,h⟩,rfl,rfl⟩
    exact h
  · exact fun h => ⟨t,all t,o,⟨discharge i t o h,h⟩,rfl,rfl⟩

/-- Single node history, indexed by the final token within this call.
It is generated internally. No upstream flag can declare the node residual. -/
def log (i : Input) : History :=
  ⟨i.right.1.id,(early i).map fun p => ⟨i.right.1.id,issuer p.1,p.2⟩⟩

def Unprescribed (i : Input) := ∀ t o, ¬ Evidence t (ask i o)

theorem empty_iff (i : Input) : (early i).isEmpty = true ↔ Unprescribed i := by
  simp only [List.isEmpty_iff,Unprescribed,← early_iff]
  constructor
  · intro h t o
    simp [h]
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun p => h p.1 p.2

theorem log_iff (i : Input) :
    (∀ e ∈ (log i).earlier, e.occurrence ≠ (log i).current) ↔ Unprescribed i := by
  rw [← empty_iff,List.isEmpty_iff,List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h p hp
    exact h _ (List.mem_map_of_mem (f := fun x : Trait × Output =>
      (⟨i.right.1.id,issuer x.1,x.2⟩ : Proposal)) hp) rfl
  · intro h e he
    obtain ⟨p,hp,_⟩ := List.mem_map.mp he
    exact (h p hp).elim

/-! The residual test uses the generated log. The direct tests share the
same unmodified frame, including final number and derivational history. -/

def origins : List Origin := [.series,.inFinal,.nadiOrR,.residual]

def offer (i : Input) (s : Origin) : Bool :=
  let q := ask i (appended i)
  match s with
  | .series => (early i).isEmpty && grant inventory q
  | .inFinal => (early i).isEmpty && grant inStem q
  | .nadiOrR => (early i).isEmpty && grant nadiR q
  | .residual => remainder ⟨q,log i⟩

def Entitled (i : Input) (s : Origin) : Prop :=
  Unprescribed i ∧
    match s with
    | .series => Listed (frame i) i.a
    | .inFinal => FeminineIn (frame i) i.a
    | .nadiOrR => NadiOrR (frame i) i.a
    | .residual => ¬ Listed (frame i) i.a ∧ ¬ FeminineIn (frame i) i.a ∧
        ¬ NadiOrR (frame i) i.a

theorem offer_iff (i : Input) (s : Origin) : offer i s = true ↔ Entitled i s := by
  have plus := (adds i (appended i)).mpr rfl
  have kind : (ask i (appended i)).f.kind = .bahu := rfl
  cases s <;>
    simp only [offer,Entitled,Bool.and_eq_true,empty_iff,exactInventory.iff_spec,
      exactFeminineIn.iff_spec,exactNadiOrR.iff_spec,exactRemainder.iff_spec,Given,
      remainderSpec,Remainder,log_iff,plus,kind,true_and,and_true,true_or] <;> rfl

def check (i : Input) (s : Origin) : Check :=
  ⟨⟨ask i (retain (frame i)),log i⟩,s⟩

def veto (i : Input) (s : Origin) : Bool :=
  let c := check i s
  cancel proper c || cancel comparator c || cancel (direct brother) c ||
    cancel (direct verseR) c || cancel (direct tendons) c || cancel (direct weaving) c

def Barred (i : Input) (s : Origin) : Prop :=
  (s = .residual ∧ i.name = true) ∨ i.a.iyas = true ∨
  (s = .nadiOrR ∧ (frame i).right = "BrAtf" ∧ i.a.praise = true) ∨
  (s = .nadiOrR ∧ i.vedic = true ∧ FinalR (frame i)) ∨
  (s = .nadiOrR ∧ ((frame i).right = "nAqI" ∨ (frame i).right = "tantrI") ∧
    i.a.svanga = true) ∨
  (s = .nadiOrR ∧ (frame i).earlier = [] ∧ (frame i).left = "nis" ∧
    (frame i).right = "pravARI" ∧ i.a.weavingRodRemoved = true)

/-- Withdrawal requires an actual candidate. The same name blocks a
residual grant but cannot, on its own, block an earlier direct grant. -/
theorem veto_iff (i : Input) (s : Origin) (h : Entitled i s) :
    veto i s = true ↔ Barred i s := by
  have ready : Available (check i s) := by
    refine ⟨rfl,?_⟩
    cases s
    · exact h.2
    · exact h.2
    · exact h.2
    · exact ⟨(log_iff i).mpr h.1,h.2⟩
  have w : Withdrawn (check i s) := ⟨ready,(keeps i _).mpr rfl⟩
  have d : DirectLoss (check i s) ↔ s = .nadiOrR := and_iff_right w
  simp only [veto,Bool.or_eq_true,exactProper.iff_spec,exactComparative.iff_spec,
    exactBrother.iff_spec,exactVedicR.iff_spec,exactTendons.iff_spec,
    exactWeaving.iff_spec,properSpec,comparativeSpec,brotherSpec,verseRSpec,
    tendonsSpec,weavingSpec,w,d,true_and,or_assoc]
  rfl

def survive (i : Input) (s : Origin) : List Output :=
  if offer i s then
    if veto i s then [retain (frame i)]
    else if s = .residual then [appended i,retain (frame i)] else [appended i]
  else []

def Conclusion (i : Input) (s : Origin) (o : Output) : Prop :=
  Entitled i s ∧
    ((Added (ask i o) kap ∧ ¬ Barred i s) ∨
      (Unchanged (ask i o) ∧ (s = .residual ∨ Barred i s)))

theorem survive_iff (i : Input) (s : Origin) (o : Output) :
    o ∈ survive i s ↔ Conclusion i s o := by
  by_cases p : Entitled i s
  · by_cases h : Barred i s
    · simp [survive,offer_iff,p,veto_iff i s p,Conclusion,h,keeps]
    · by_cases e : s = .residual <;>
        simp only [survive,offer_iff,p,veto_iff i s p,Conclusion,h,keeps,adds,
          if_true,if_false,List.mem_cons,List.not_mem_nil,true_and,and_true,
          or_false,not_false_eq_true]
      · simp [e]
      · simp [e]
  · simp [survive,offer_iff,Conclusion,p]

inductive Trace where
  | prior (t : Trait)
  | suffix (s : Origin)
  deriving DecidableEq

def paths (i : Input) : List (Trace × Output) :=
  ((early i).map fun p => (Trace.prior p.1,p.2)) ++
    origins.flatMap (fun s => (survive i s).map (Trace.suffix s,·))

def Explains (i : Input) (r : Trace) (o : Output) : Prop :=
  match r with
  | .prior t => Evidence t (ask i o)
  | .suffix s => Conclusion i s o

theorem paths_iff (i : Input) (r : Trace) (o : Output) :
    (r,o) ∈ paths i ↔ Explains i r o := by
  have all (s : Origin) : s ∈ origins := by cases s <;> decide
  cases r <;> simp [paths,List.mem_map,Explains,early_iff,survive_iff,all]

private theorem source (i : Input) (h : Unprescribed i) : ∃ s, Entitled i s := by
  by_cases e : Listed (frame i) i.a
  · exact ⟨.series,h,e⟩
  by_cases f : FeminineIn (frame i) i.a
  · exact ⟨.inFinal,h,f⟩
  by_cases g : NadiOrR (frame i) i.a
  · exact ⟨.nadiOrR,h,g⟩
  exact ⟨.residual,h,e,f,g⟩

theorem progress (i : Input) : ∃ r o, Explains i r o := by
  by_cases h : Unprescribed i
  · obtain ⟨s,g⟩ := source i h
    by_cases b : Barred i s
    · exact ⟨.suffix s,retain (frame i),g,.inr ⟨(keeps i _).mpr rfl,.inr b⟩⟩
    · exact ⟨.suffix s,appended i,g,.inl ⟨(adds i _).mpr rfl,b⟩⟩
  · apply Classical.byContradiction
    exact fun bad => h (fun t o e => bad ⟨.prior t,o,e⟩)

def enumerate (i : Input) := if valid i then paths i else []

def Derives (i : Input) (r : Trace) (o : Output) : Prop :=
  Valid i ∧ Explains i r o

-- connects: Panini.Certified.CompoundLimits | Panini.Certified.CompoundTails | complete | From shared nominative tokens and an external case link compute the full prior proposal history, residual eligibility, source-specific withdrawals and exact edited constituents.
theorem complete (i : Input) (r : Trace) (o : Output) :
    (r,o) ∈ enumerate i ↔ Derives i r o := by
  by_cases h : Valid i <;> simp [enumerate,valid_iff,h,Derives,paths_iff]

def grammar : Pass Input Trace Output where
  accepts := Valid
  allows := Derives
  run := enumerate
  checked := complete
  progress i := by
    constructor
    · intro h
      obtain ⟨r,o,k⟩ := progress i
      exact ⟨r,o,h,k⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem productive (i : Input) : enumerate i ≠ [] ↔ Valid i :=
  (grammar.productive i).symm

/-! Termination uses structural list traversal and nonrecursive stages only.
Each candidate tests a fixed finite list. The two phases cannot both
contribute. The bound counts traces, including every shared output. -/

private theorem two_each {α β : Type} (xs : List α) (f : α → List β)
    (h : ∀ a, (f a).length ≤ 2) : (xs.flatMap f).length ≤ xs.length * 2 := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha := h a
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem bounded (i : Input) : (enumerate i).length ≤ 20 := by
  unfold enumerate
  split
  · unfold paths
    rw [List.length_append,List.length_map]
    by_cases e : Unprescribed i
    · rw [List.isEmpty_iff.mp ((empty_iff i).mpr e),List.length_nil,Nat.zero_add]
      apply Nat.le_trans (two_each _ _ ?_)
      · decide
      · intro s
        rw [List.length_map]
        unfold survive
        split
        · split
          · simp
          · split <;> simp
        · simp
    · have none (s : Origin) : survive i s = [] := by
        have no : ¬ Entitled i s := fun h => e h.1
        simp [survive,offer_iff,no]
      simp only [origins,List.flatMap_cons,List.flatMap_nil,none,List.map_nil,
        List.nil_append,List.length_nil,Nat.add_zero]
      exact two_each traits _ (fun t => by
        rw [List.length_map]
        exact List.length_filter_le _ _)
  · simp

private theorem distinct (i : Input) : appended i ≠ retain (frame i) := by
  intro h
  have e := congrArg (fun o : Output => o.1.items.length) h
  simp [appended,retain,attach] at e

private theorem no_prior_append (i : Input) (t : Trait) :
    ¬ Evidence t (ask i (appended i)) := by
  intro h
  rcases discharge i t _ h with h | h
  · have e := congrArg Prod.snd h
    cases t <;> simp [appended,edit,changed] at e
  · exact distinct i h

theorem suffix_iff (i : Input) (s : Origin) :
    (.suffix s,appended i) ∈ enumerate i ↔ Valid i ∧ Entitled i s ∧ ¬ Barred i s := by
  simp [complete,Derives,Explains,Conclusion,adds,keeps,distinct]

/-- The observable suffix could only have come from a live proposal.
This also rules out silently attaching it to a retained earlier variant. -/
theorem kap_iff (i : Input) :
    appended i ∈ grammar.outputs i ↔
      Valid i ∧ ∃ s, Entitled i s ∧ ¬ Barred i s := by
  rw [Pass.realizes]
  change (∃ r, Derives i r (appended i)) ↔ _
  constructor
  · rintro ⟨r,h,k⟩
    cases r with
    | prior t => exact (no_prior_append i t k).elim
    | suffix s =>
      have u := (suffix_iff i s).mp ((complete ..).mpr ⟨h,k⟩)
      exact ⟨h,s,u.2⟩
  · rintro ⟨h,s,k⟩
    exact ⟨.suffix s,(complete ..).mp ((suffix_iff i s).mpr ⟨h,k⟩)⟩

theorem no_reentry (i : Input) (t : Trait) (o : Output)
    (h : (.prior t,o) ∈ enumerate i) : appended i ∉ grammar.outputs i := by
  intro k
  obtain ⟨_,_,p,_⟩ := (kap_iff i).mp k
  exact p.1 t o ((complete ..).mp h).2

-- connects: Panini.Certified.CompoundLimits | Panini.Certified.CompoundTails | residual_iff | Recover exactly the admitted joined analyses for which both residual alternatives survive, excluding every earlier prescription even when it allows the unchanged compound.
theorem residual_iff (i : Input) :
    ((.suffix .residual,appended i) ∈ enumerate i ∧
      (.suffix .residual,retain (frame i)) ∈ enumerate i) ↔
    Valid i ∧ Unprescribed i ∧ ¬ Listed (frame i) i.a ∧
      ¬ FeminineIn (frame i) i.a ∧ ¬ NadiOrR (frame i) i.a ∧
      i.name = false ∧ i.a.iyas = false := by
  have both : ((.suffix .residual,appended i) ∈ enumerate i ∧
      (.suffix .residual,retain (frame i)) ∈ enumerate i) ↔
      Valid i ∧ Entitled i .residual ∧ ¬ Barred i .residual := by
    constructor
    · exact fun h => (suffix_iff ..).mp h.1
    · exact fun h => ⟨(suffix_iff ..).mpr h,(complete ..).mpr
        ⟨h.1,h.2.1,.inr ⟨(keeps i _).mpr rfl,.inl rfl⟩⟩⟩
  rw [both]
  simp [Entitled,Barred,not_or,and_assoc]

/-- A closed criterion for the visible technical affix. A barred ṛ or
nadī origin cannot reappear under the non-name alternative. -/
def SpecialLoss (i : Input) : Prop :=
  ((frame i).right = "BrAtf" ∧ i.a.praise = true) ∨
  (i.vedic = true ∧ FinalR (frame i)) ∨
  (((frame i).right = "nAqI" ∨ (frame i).right = "tantrI") ∧ i.a.svanga = true) ∨
  ((frame i).earlier = [] ∧ (frame i).left = "nis" ∧ (frame i).right = "pravARI" ∧
    i.a.weavingRodRemoved = true)

def Live (i : Input) :=
  Valid i ∧ Unprescribed i ∧ i.a.iyas = false ∧
    (Listed (frame i) i.a ∨ FeminineIn (frame i) i.a ∨
     (NadiOrR (frame i) i.a ∧ ¬ SpecialLoss i) ∨
     (¬ NadiOrR (frame i) i.a ∧ i.name = false))

-- connects: Panini.Certified.CompoundLimits | Panini.Certified.CompoundTails | visible_iff | Eliminate the origin and the generated history to recover the exact lexical and semantic condition for a surviving kap in the compound.
theorem visible_iff (i : Input) : appended i ∈ grammar.outputs i ↔ Live i := by
  rw [kap_iff]
  have n (s : Origin) : ¬ Barred i s → i.a.iyas = false := by
    intro h
    exact Bool.eq_false_iff.mpr (fun e => h (.inr (.inl e)))
  constructor
  · rintro ⟨v,s,a,b⟩
    refine ⟨v,a.1,n s b,?_⟩
    cases s with
    | series => exact .inl a.2
    | inFinal => exact .inr (.inl a.2)
    | nadiOrR =>
      refine .inr (.inr (.inl ⟨a.2,?_⟩))
      have c := n _ b
      simpa [Barred,c,SpecialLoss] using b
    | residual =>
      refine .inr (.inr (.inr ⟨a.2.2.2,?_⟩))
      exact Bool.eq_false_iff.mpr (fun e => b (.inl ⟨rfl,e⟩))
  · rintro ⟨v,f,c,d⟩
    refine ⟨v,?_⟩
    by_cases l : Listed (frame i) i.a
    · exact ⟨.series,⟨f,l⟩,by simp [Barred,c]⟩
    by_cases e : FeminineIn (frame i) i.a
    · exact ⟨.inFinal,⟨f,e⟩,by simp [Barred,c]⟩
    rcases (d.resolve_left l).resolve_left e with ⟨a,b⟩ | ⟨a,b⟩
    · exact ⟨.nadiOrR,⟨f,a⟩,by simpa [Barred,c,SpecialLoss] using b⟩
    · exact ⟨.residual,⟨f,l,e,a⟩,by simp [Barred,c,b]⟩

/-! Worked analyses and single-feature controls. These are intermediate
constituents. See also the Kāśikā on the numeral example in 151 and the
two different uses of tantrī in 159.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.146.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.151.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.159.htm
-/

private def pair (l r : String) (a : Facts := {}) : Input :=
  {left := (⟨1,l,some .nom⟩,5),right := (⟨2,r,some .nom⟩,5),
   target := 6,links := [(5,6,.gen)],a := a}

theorem dental_age :
    let i := {pair "dvi" "danta" {indicatesAge := true} with numeral := true}
    enumerate i = [(.prior .age,(⟨.bahu,[.member "dvi",.member "dat"]⟩,some .datr))] := by
  decide +kernel

theorem hump_not_palate :
    let i := pair "pUrRa" "kakuda" {indicatesAge := true}
    enumerate i = [(.prior .hump,changed i "kakud" .lopa)] := by
  decide +kernel

theorem optional_palate :
    let i := pair "pUrRa" "kAkuda" {palate := true}
    enumerate i = [(.prior .full,changed i "kAkud" .lopa),(.prior .full,retain (frame i))] ∧
      appended i ∉ grammar.outputs i := by
  decide +kernel

theorem dual_residual :
    let i := {pair "dvi" "puMs" {finalNumber := .du} with numeral := true}
    enumerate i =
      [(.suffix .residual,(⟨.bahu,[.member "dvi",.member "puMs",.suffix kap]⟩,none)),
       (.suffix .residual,retain (frame i))] := by
  decide +kernel

theorem missing_external_link :
    let i := {pair "dvi" "puMs" {finalNumber := .du} with
               numeral := true, links := [(5,6,.nom)]}
    enumerate i = [] := by
  decide +kernel

theorem name_scope :
    let i := {pair "viSva" "yaSas" with name := true}
    let j := {pair "bahu" "kumArI" {nadi := true} with name := true}
    enumerate i = [(.suffix .residual,retain (frame i))] ∧
    enumerate j = [(.suffix .nadiOrR,appended j)] := by
  decide +kernel

theorem comparative_scope :
    let i := pair "bahu" "Sreyas" {iyas := true}
    let j := pair "bahu" "SreyasI" {iyas := true,nadi := true}
    enumerate i = [(.suffix .residual,retain (frame i))] ∧
    enumerate j = [(.suffix .nadiOrR,retain (frame j))] := by
  decide +kernel

theorem anatomical_contrast :
    let lute := pair "bahu" "tantrI" {nadi := true,finalNumber := .pl}
    let neck := {lute with a := {lute.a with svanga := true}}
    enumerate lute = [(.suffix .nadiOrR,appended lute)] ∧
    enumerate neck = [(.suffix .nadiOrR,retain (frame neck))] := by
  decide +kernel

end Panini.Whole.FinalKap
