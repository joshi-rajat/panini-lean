import Panini.Certified.WordIdentity
import Panini.Whole.Nominal

/-!
# Which alternative reaches the short-a ending?

Kāśikā on 1.2.69 gives śuklam and śuklāni for the same three referents.
Nyāsa requires gender alone to distinguish the formations. We follow
Bālamanoramā on the itaretara restriction and the odana pair.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.69.htm

For 1.2.71 Kāśikā gives śvaśurau and śvaśrūśvaśurau. The order of the
unreduced form follows Nyāsa and Bālamanoramā there. Optionality concerns
the retention itself. Neither form takes a singular ending.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.71.htm

Scope: one referent per distinct occurrence, prospective slots for joint
expression, supplied lexical analyses including derivational contrasts.
We count the occurrences and check their shared slot. The nonkin route is
for ordinary declinable gender variants with a supported neuter short-a
survivor in the seven non-address cases. Grammatical validity of lexical
analyses is assumed. The in-laws route is the cited nominative pair in
either input order. For the intact pair we supply its attested member
order, zero internal ending and unchanged ū + ś boundary. We use only
the ordinary masculine short-a dual ending on this longer stem. No general
compound algorithm, parents, sibling pairs, pronominal competition, herd
override, accent or external sandhi. Rejection is local to these routes.
-/

namespace Panini.Whole.FamilySurvivor

open Batch.B063 (Count)
open Certified.WordIdentity
open Integration

structure Input where
  first : Item
  second : Item
  further : List Item := []
  intent : Certified.Retention.Intent := .joint
  kind : Coordination := .itaretara

def Input.members (x : Input) := x.first :: x.second :: x.further
def Input.frame (x : Input) : Joint := ⟨x.intent,x.first,x.second,x.further,([],x.first.slot.2)⟩

/-- The cardinality belongs to the whole reference, even after deletion. -/
def Context (x : Input) :=
  x.kind = .itaretara ∧ (x.members.map Item.index).Nodup ∧
    Nominal.Numbered x.members.length x.first.slot.2

def contextOK (x : Input) :=
  x.kind == .itaretara && decide (x.members.map Item.index).Nodup &&
    Nominal.acceptsNumber x.first.slot.1 x.members.length x.first.slot.2

theorem context_iff (x : Input) : contextOK x = true ↔ Context x := by
  simp [contextOK,Context,Nominal.number_iff,and_assoc]

theorem ordinary {x : Input} (h : Context x) :
    x.first.slot.2 = .du ∨ x.first.slot.2 = .pl := by
  have k := h.2.2
  cases e : x.first.slot.2 with
  | sg => simp [e,Nominal.Numbered,Input.members] at k
  | du => exact .inl rfl
  | pl => exact .inr rfl

def effective (x : Input) (one : Bool) : Count :=
  if one then .sg else x.first.slot.2

def readNeuter (x : Input) (t : Item) (one : Bool) : NeuterReading :=
  ⟨x.kind,{x.frame with result := ([t],effective x one)}⟩

def reduced (x : Input) (t : Item) (one : Bool) :=
  x.members.all (fun a => a.kin == .other) &&
  (Retroflex.base? t.stem).isSome && neuter (readNeuter x t one)

def Contrast (x : Input) :=
  (∀ a ∈ x.members, a.kin = .other) ∧ Mixed x.frame .neuter [.masc,.fem]

def Available (x : Input) (t : Item) :=
  t ∈ x.members ∧ t.gender = some .neuter ∧ ∃ b, Nominal.BaseOf t.stem b

def Survivor (x : Input) (t : Item) (one : Bool) :=
  Contrast x ∧ Available x t ∧ (one = true → ¬ Odana x.frame)

theorem remains_iff (x : Input) (t : Item) (one : Bool) (n : Count) :
    Remains (readNeuter x t one).group .neuter n ↔
      t ∈ x.members ∧ t.gender = some .neuter ∧ effective x one = n := by
  change (∃ y ∈ x.members, y.gender = some .neuter ∧
    (([t],effective x one) : List Item × Count) = ([y],n)) ↔ _
  simp only [Prod.mk.injEq,List.cons.injEq,and_true]
  constructor
  · rintro ⟨_,m,g,rfl,k⟩
    exact ⟨m,g,k⟩
  · rintro ⟨m,g,k⟩
    exact ⟨t,m,g,rfl,k⟩

theorem reduced_iff (x : Input) (t : Item) (one : Bool) (h : Context x) :
    reduced x t one = true ↔ Survivor x t one := by
  have gap : x.first.slot.2 ≠ .sg := by
    rcases ordinary h with d|d <;> simp [d]
  have shape : mixedNeuterSpec (readNeuter x t one) ↔
      Mixed x.frame .neuter [.masc,.fem] ∧ t ∈ x.members ∧ t.gender = some .neuter ∧
      (one = true → ¬ Odana x.frame) := by
    change (x.kind = .itaretara ∧ (x.first.slot.2 = .du ∨ x.first.slot.2 = .pl) ∧
      Mixed x.frame .neuter [.masc,.fem] ∧
      ((¬ Odana x.frame ∧ Remains (readNeuter x t one).group .neuter .sg) ∨
       Remains (readNeuter x t one).group .neuter x.first.slot.2)) ↔ _
    rw [remains_iff,remains_iff]
    cases one <;> simp [h.1,ordinary h,effective,gap,Ne.symm gap,and_assoc,and_left_comm,and_comm]
  simp only [reduced,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,
    Option.isSome_iff_exists,Nominal.parse_iff,exactMixedNeuter.iff_spec,shape,
    Survivor,Contrast,Available,and_assoc,and_left_comm,and_comm]

def father (x : Input) := if x.first.kin = .fatherInLaw then x.first else x.second
def mother (x : Input) := if x.first.kin = .fatherInLaw then x.second else x.first

def Names (x : Input) :=
  x.further = [] ∧ x.first.slot.1 = .nom ∧
  (father x).stem = "śvaśura" ∧ (father x).gender = some .masc ∧
  (mother x).stem = "śvaśrū" ∧ (mother x).gender = some .fem

def namesOK (x : Input) :=
  x.further.isEmpty && x.first.slot.1 == .nom &&
  (father x).stem == "śvaśura" && (father x).gender == some .masc &&
  (mother x).stem == "śvaśrū" && (mother x).gender == some .fem

def Family (x : Input) :=
  Names x ∧ Together x.frame ∧ Pair x.frame .fatherInLaw .motherInLaw

def readPair (x : Input) (both : Bool) : Joint :=
  {x.frame with result := (if both then x.members else [father x], x.first.slot.2)}

def paired (x : Input) (both : Bool) :=
  namesOK x && kinChoice .fatherInLaw .motherInLaw true (readPair x both)

theorem paired_iff (x : Input) (both : Bool) : paired x both = true ↔ Family x := by
  have names : namesOK x = true ↔ Names x := by simp [namesOK,Names,and_assoc]
  rw [paired,Bool.and_eq_true,names,exactInLaws.iff_spec]
  change (Names x ∧ Together x.frame ∧ Pair x.frame .fatherInLaw .motherInLaw ∧
    (Intact (readPair x both) ∨ Survives (readPair x both)
      (fun t => t.kin = .fatherInLaw) x.first.slot.2)) ↔ _
  constructor
  · exact fun ⟨k,a,p,_⟩ => ⟨k,a,p⟩
  · rintro ⟨k,a,p⟩
    refine ⟨k,a,p,?_⟩
    cases both
    · right
      have mem : father x ∈ x.members := by unfold father; split <;> simp [Input.members]
      have role : (father x).kin = .fatherInLaw := by
        obtain ⟨u,m,h⟩ := p.1
        change u ∈ x.members at m
        simp [Input.members,k.1] at m
        unfold father
        split
        · assumption
        · rename_i ne
          rcases m with rfl|rfl
          · contradiction
          · exact h
      exact ⟨father x,mem,role,rfl⟩
    · exact .inl rfl

/-- These histories are generated from the same group. No rule number or
preferred analysis is supplied by the caller. -/
inductive Trace where
  | single (who : Item) (one : Bool)
  | inLaws (both : Bool)
  deriving DecidableEq

def trials (x : Input) : List Trace :=
  x.members.map (fun t => .single t true) ++ x.members.map (fun t => .single t false) ++
    [.inLaws false,.inLaws true]

def test (x : Input) : Trace → Bool
  | .single t one => reduced x t one
  | .inLaws both => paired x both

def proposals (x : Input) : List Trace :=
  if contextOK x then (trials x).filter (test x) else []

def Permitted (x : Input) (r : Trace) :=
  Context x ∧ match r with
    | .single t one => Survivor x t one
    | .inLaws _ => Family x

theorem proposals_iff (x : Input) (r : Trace) :
    r ∈ proposals x ↔ Permitted x r := by
  unfold proposals
  split
  · rename_i e
    have h := (context_iff x).mp e
    rw [List.mem_filter]
    cases r with
    | single t one =>
      change (_ ∧ reduced x t one = true) ↔ Context x ∧ Survivor x t one
      rw [reduced_iff x t one h]
      constructor
      · exact fun a => ⟨h,a.2⟩
      · rintro ⟨_,s⟩
        refine ⟨?_,s⟩
        have m := s.2.1.1
        cases one <;> simp [trials,m]
    | inLaws both =>
      cases both <;> simp [trials,test,paired_iff,Permitted,h]
  · rename_i e
    simp [Permitted,mt (context_iff x).mpr e]

def Eligible (x : Input) :=
  Context x ∧ ((Contrast x ∧ ∃ t, Available x t) ∨ Family x)

theorem eligible_iff (x : Input) : Eligible x ↔ ∃ r, Permitted x r := by
  constructor
  · rintro ⟨c,⟨m,t,a⟩|p⟩
    · exact ⟨.single t false,c,m,a,by simp⟩
    · exact ⟨.inLaws false,c,p⟩
  · rintro ⟨r,c,h⟩
    cases r with
    | single t _ => exact ⟨c,.inl ⟨h.1,t,h.2.1⟩⟩
    | inLaws _ => exact ⟨c,.inr h⟩

def request (x : Input) : Trace → Nominal.Request
  | .single t one => ⟨t.stem,.neuter,t.slot.1,if one then 1 else x.members.length⟩
  | .inLaws both =>
    ⟨if both then (mother x).stem ++ (father x).stem else (father x).stem,
      .masc,(father x).slot.1,x.members.length⟩

/-- The relational handoff states the common case, the actual stem and
the effective *count*, before the nominal column is selected afresh. -/
def Carries (x : Input) (r : Trace) (q : Nominal.Request) :=
  q.cas = x.first.slot.1 ∧ match r with
  | .single t one =>
    q.stem = t.stem ∧ q.gender = .neuter ∧
      ((one = true ∧ q.count = 1) ∨ (one = false ∧ q.count = x.members.length))
  | .inLaws both =>
    q.gender = .masc ∧ q.count = 2 ∧
      ((both = true ∧ q.stem = "śvaśrūśvaśura") ∨ (both = false ∧ q.stem = "śvaśura"))

theorem carries_iff (x : Input) (r : Trace) (q : Nominal.Request) (h : Permitted x r) :
    Carries x r q ↔ request x r = q := by
  have common (a : Together x.frame) (t : Item) (m : t ∈ x.members) :
      t.slot.1 = x.first.slot.1 :=
    congrArg Prod.fst (a.2 t m x.first (by simp [Joint.members,Input.frame]))
  rcases q with ⟨s,g,c,k⟩
  cases r with
  | single t one =>
    have a : Survivor x t one := h.2
    have cas := common a.1.2.1 t a.2.1.1
    cases one <;> simp [Carries,request,cas,eq_comm,and_assoc,and_comm,and_left_comm]
  | inLaws both =>
    have a : Family x := h.2
    have f : father x ∈ x.members := by unfold father; split <;> simp [Input.members]
    have cas := common a.2.1 _ f
    have len : x.members.length = 2 := by simp [Input.members,a.1.1]
    have dad := a.1.2.2.1
    have mom := a.1.2.2.2.2.1
    have joined : "śvaśrū" ++ "śvaśura" = "śvaśrūśvaśura" := by decide
    cases both <;> simp [Carries,request,cas,len,dad,mom,joined,eq_comm,and_assoc,and_comm,and_left_comm]

def selection : Pass Input Trace Nominal.Request where
  accepts := Eligible
  allows x r q := Permitted x r ∧ Carries x r q
  run x := (proposals x).map fun r => (r,request x r)
  checked x r q := by
    simp only [List.mem_map,Prod.mk.injEq,proposals_iff]
    constructor
    · rintro ⟨a,h,rfl,e⟩
      exact ⟨h,(carries_iff _ _ _ h).mpr e⟩
    · rintro ⟨h,c⟩
      exact ⟨r,h,rfl,(carries_iff _ _ _ h).mp c⟩
  progress x := by
    rw [eligible_iff]
    constructor
    · rintro ⟨r,p⟩
      exact ⟨r,_,p,(carries_iff _ _ _ p).mpr rfl⟩
    · rintro ⟨r,_,p,_⟩
      exact ⟨r,p⟩

theorem feeds : selection.Feeds (Nominal.grammar false) := by
  intro x r q h
  change Nominal.Domain q
  have p : Permitted x r := h.1
  have c : Carries x r q := h.2
  cases r with
  | single t one =>
    have a : Survivor x t one := p.2
    obtain ⟨_,stem,_,k⟩ := c
    refine ⟨by rw [stem]; exact a.2.1.2.2,?_⟩
    rcases k with ⟨_,k⟩|⟨_,k⟩ <;> simp [k,Input.members]
  | inLaws both =>
    obtain ⟨_,_,k,alt⟩ := c
    refine ⟨?_,by simp [k]⟩
    rcases alt with ⟨_,s⟩|⟨_,s⟩
    · rw [s]
      exact ⟨"śvaśrūśvaśur",(Nominal.parse_iff _ _).mp (by decide)⟩
    · rw [s]
      exact ⟨"śvaśur",(Nominal.parse_iff _ _).mp (by decide)⟩

def machine := selection.chain (Nominal.grammar false) feeds

abbrev History := Trace × Nominal.Request × Nominal.History

def Derives (x : Input) (h : History) (w : String) :=
  (Permitted x h.1 ∧ Carries x h.1 h.2.1) ∧ Nominal.Licenses h.2.1 h.2.2 w

-- connects: Panini.Certified.WordIdentity | Panini.Whole.Nominal | run_iff | The two kinds of optionality select different stem and number inputs for attachment, resolution and the complete word at pause.
theorem run_iff (x : Input) (h : History) (w : String) :
    (h,w) ∈ machine.run x ↔ Derives x h w :=
  machine.checked x h w

theorem progress (x : Input) : Eligible x ↔ machine.run x ≠ [] :=
  machine.productive x

theorem continues {x : Input} {r : Trace} (h : Permitted x r) :
    ∃ q i w, ((r,q,i),w) ∈ machine.run x := by
  have m : (r,request x r) ∈ selection.run x :=
    (selection.checked _ _ _).mpr ⟨h,(carries_iff _ _ _ h).mpr rfl⟩
  obtain ⟨i,w,k⟩ := selection.continues _ feeds m
  exact ⟨_,i,w,k⟩

def target (x : Input) : Trace → Count
  | .single _ one => effective x one
  | .inLaws _ => .du

/-- The actual technical suffix and its position in the table can be
read from any completed history, including a history of the intact pair. -/
-- connects: Panini.Certified.WordIdentity | Panini.Whole.Attachment | ending | Despite deletion the ordinary column counts all occurrences, unless the mixed neuter takes ekavat.
theorem ending (x : Input) (r : Trace) (q : Nominal.Request) (i : Nominal.History)
    (w : String) (h : ((r,q,i),w) ∈ machine.run x) :
    i.1.val = Certified.Feminines.index x.first.slot.1 (target x r) ∧
    i.2.1.num = target x r ∧ i.2.1.suffix = Batch.B063.sup x.first.slot.1 (target x r) := by
  obtain ⟨⟨p,c⟩,a,_⟩ := (run_iff _ _ _).mp h
  have cas : q.cas = x.first.slot.1 := c.1
  have col : Nominal.Numbered q.count (target x r) := by
    change Permitted x r at p
    change Carries x r q at c
    cases r with
    | single t one =>
      obtain ⟨_,_,_,⟨e,k⟩|⟨e,k⟩⟩ := c
      · rw [e,k]; rfl
      · rw [e,k]; exact p.1.2.2
    | inLaws both =>
      obtain ⟨_,_,k,_⟩ := c
      exact k
  obtain ⟨b,n,_,nk,index,attach⟩ := a
  have eq := Option.some.inj (((Nominal.column _ _).mpr nk).symm.trans
    ((Nominal.column _ _).mpr col))
  change i.1.val = Certified.Feminines.index q.cas n at index
  change i.2.1 = Nominal.attachAt q b n at attach
  rw [attach,index,eq,cas]
  exact ⟨rfl,rfl,by simp [Nominal.attachAt,cas]⟩

def Emits (x : Input) (r : Trace) (n : Count) :=
  ∃ q i w, ((r,q,i),w) ∈ machine.run x ∧ i.2.1.num = n ∧
    i.2.1.suffix = Batch.B063.sup x.first.slot.1 n

theorem emits_iff (x : Input) (r : Trace) (n : Count) :
    Emits x r n ↔ Permitted x r ∧ n = target x r := by
  constructor
  · rintro ⟨q,i,w,h,e,_⟩
    exact ⟨((run_iff x _ w).mp h).1.1,e.symm.trans (ending x r q i w h).2.1⟩
  · rintro ⟨p,rfl⟩
    obtain ⟨q,i,w,h⟩ := continues p
    exact ⟨q,i,w,h,(ending x r q i w h).2⟩

/-- The exception blocks exactly the singular output, while the ordinary
column still reaches a completed derivation. -/
theorem mixed_options (x : Input) (t : Item) (c : Context x)
    (g : Contrast x) (a : Available x t) :
    Emits x (.single t false) x.first.slot.2 ∧
    (Emits x (.single t true) .sg ↔ ¬ Odana x.frame) := by
  simp [emits_iff,Permitted,Survivor,target,effective,c,g,a]

theorem kin_options (x : Input) (c : Context x) (f : Family x)
    (both : Bool) (n : Count) :
    Emits x (.inLaws both) n ↔ n = .du := by
  simp [emits_iff,Permitted,target,c,f]

/-- Two proposals per occurrence plus the two kin proposals. Everything
is a finite list scan. Each handoff produces at most two pause variants. -/
theorem bound (x : Input) : (machine.run x).length ≤ (2 * x.members.length + 2) * 2 := by
  have size : (selection.run x).length ≤ 2 * x.members.length + 2 := by
    change ((proposals x).map _).length ≤ _
    rw [List.length_map]
    unfold proposals
    split
    · apply Nat.le_trans (List.length_filter_le _ _)
      simp [trials]
      omega
    · simp
  have tailBound (xs : List (Trace × Nominal.Request))
      (all : ∀ z ∈ xs, Nominal.Domain z.2) :
      (xs.flatMap (fun z => ((Nominal.grammar false).run z.2).map
        (fun y => ((z.1,z.2,y.1),y.2)))).length ≤ xs.length * 2 := by
    induction xs with
    | nil => simp
    | cons z xs ih =>
      obtain ⟨⟨b,base⟩,pos⟩ := all z (by simp)
      obtain ⟨i,a,h⟩ := (Nominal.attachment.progress z.2).mp ⟨⟨b,base⟩,pos⟩
      obtain ⟨_,n,_,num,_⟩ := h
      have m := Nominal.multiplicity false z.2 b n base num
      have ih' := ih (fun y p => all y (List.mem_cons_of_mem _ p))
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,m]
      split <;> omega
  apply Nat.le_trans (tailBound (selection.run x) ?_) (Nat.mul_le_mul_right 2 size)
  rintro ⟨r,q⟩ h
  exact feeds x r q ((selection.checked _ _ _).mp h)

private def white (n : Nat) (g : Gender) : Item :=
  {index := n,stem := if g = .fem then "śuklā" else "śukla",
   slot := (.nom,.pl),gender := some g,basis := "śukla",trace := [.gender g]}

private def triple : Input :=
  {first := white 1 .masc,second := white 2 .fem,further := [white 3 .neuter]}

private def rice (n : Nat) (g : Gender) : Item :=
  {index := n,stem := "odana",slot := (.nom,.du),gender := some g,
   basis := "odana",trace := [.gender g]}

private def dad : Item :=
  {index := 10,stem := "śvaśura",slot := (.nom,.du),gender := some .masc,
   kin := .fatherInLaw,basis := "śvaśura"}

private def mom : Item :=
  {index := 11,stem := "śvaśrū",slot := (.nom,.du),gender := some .fem,
   kin := .motherInLaw,basis := "śvaśrū"}

private def family : Input := {first := dad,second := mom}

theorem white_controls :
    machine.outputs triple = ["śuklam","śuklāni"] ∧
    machine.outputs {triple with kind := .samahara} = [] ∧
    machine.outputs {triple with second := {white 2 .fem with trace := [.gender .fem,.sense 1]}} = [] ∧
    machine.outputs {triple with second := {white 2 .fem with slot := (.acc,.pl)}} = [] ∧
    machine.outputs {triple with second := white 1 .fem} = [] := by decide +kernel

private def two (c : Batch.B063.Case) : Input :=
  {first := {white 1 .masc with slot := (c,.du)},
   second := {white 2 .neuter with slot := (c,.du)}}

theorem two_controls :
    machine.outputs (two .nom) = ["śuklam","śukle"] ∧
    machine.outputs (two .abl) = ["śuklāt","śuklād","śuklābhyām"] ∧
    machine.outputs {triple with further := []} = [] := by decide +kernel

theorem rice_controls :
    machine.outputs {first := rice 1 .masc,second := rice 2 .neuter} = ["odane"] ∧
    machine.outputs {first := rice 2 .neuter,second := rice 1 .masc} = ["odane"] ∧
    machine.outputs {first := rice 1 .neuter,second := rice 2 .neuter} = [] := by decide +kernel

theorem family_controls :
    machine.outputs family = ["śvaśurau","śvaśrūśvaśurau"] ∧
    machine.outputs {first := mom,second := dad} = ["śvaśurau","śvaśrūśvaśurau"] ∧
    machine.outputs {family with second := {mom with kin := .mother}} = [] ∧
    machine.outputs {family with intent := .separate} = [] := by decide +kernel

theorem witness :
    Eligible triple ∧ ∃ h, Derives triple h "śuklāni" ∧
      h.2.2.2.1.num = .pl ∧ h.2.2.2.1.suffix = "jas" := by
  have present : "śuklāni" ∈ machine.outputs triple := by rw [white_controls.1]; simp
  obtain ⟨h,k⟩ := (machine.realizes _ _).mp present
  refine ⟨(machine.progress _).mpr ⟨_,_,k⟩,h,k,?_⟩
  have marks : ∀ z ∈ machine.run triple, z.2 = "śuklāni" →
      z.1.2.2.2.1.num = .pl ∧ z.1.2.2.2.1.suffix = "jas" := by decide +kernel
  exact marks (h,"śuklāni") ((machine.checked _ _ _).mpr k) rfl

end Panini.Whole.FamilySurvivor
