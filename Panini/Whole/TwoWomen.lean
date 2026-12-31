import Panini.Whole.KrtRole
import Panini.Whole.StrongName
import Panini.Whole.Capacity
import Panini.Certified.Tense

/-!
# The women who sat, or the place where they sat?

Consider the actor nominal of an unprefixed intransitive ās with past
kta. The three possible denotations of āsita have different consequences.
For a previously unexpressed actor the agent reading leads to striyas
and the place reading to strīṇām. The action reading really assigns the
instrumental. It has no continuation in the two-row StrongName grammar.
The forms here adapt the commentarial contrasts, without claiming a
verbatim example. In particular the ticket name cannot mean dual number.

* Past niṣṭhā and the three readings of āsita in Kāśikā
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.102.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.76.htm
* Nyāsa contrasts the locus, action and agent of the very same verb
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.68.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.46.htm
* The actual plurality of the participants and the exception for strī.
  Kāśikā and Nyāsa explain the precedence of nuṭ over iyaṅ.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.21.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.4.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.79.htm

Supply a complete roster of individually construed women at the actor
slot, the temporal analysis, and actual earlier expressions in the
sense of CaseAssignment. Repeated mentions and other slots are allowed.
The three-way convergence with prior expression is conditional on the
supplied marks, not a claim that every such discourse is realizable.
Only the simple lexical strī is generated. StrongName uses pre-junction
SLP1 with final s retained. No head formation or agreement, independent
case grounds, present or inception grants, compounds, accent or sandhi.
Unlike the kṣi, kṛ and ordinary present-kta studies, no observed case,
number, or head denotation is supplied to this actor spelling problem.
-/

namespace Panini.Whole.TwoWomen

open Batch Certified
open B063 (Case Count)
open Absolutives (Denoted)
open CaseAssignment (Slot Expression)
open StrongName (Decision Contact Boundary)
open StemChanges (Text)

structure Input where
  time : Tense.Calendar
  event : Nat
  group : Nat
  mentions : List (Slot × Nat)
  prior : List Expression := []

def actor (x : Input) : Slot := ⟨x.event,x.group,.agent⟩

def frame (x : Input) : KrtRole.Frame :=
  { family := .kta .past, verb := {key := .sit}, stem := "āsita",
    valency := .intransitive, event := x.event, actor := x.group, patient := 0,
    ending := ['t','a'], prior := x.prior }

def Fresh (x : Input) := CaseAssignment.Unexpressed ⟨actor x,x.prior⟩

def Three (x : Input) :=
  ∃ a b c, [a,b,c].Nodup ∧ (actor x,a) ∈ x.mentions ∧
    (actor x,b) ∈ x.mentions ∧ (actor x,c) ∈ x.mentions

def members (x : Input) :=
  Unknown.unique ((x.mentions.filter (fun z => z.1 == actor x)).map Prod.snd)

def size (x : Input) := (members x).length

theorem member (x : Input) (a : Nat) :
    a ∈ members x ↔ (actor x,a) ∈ x.mentions := by
  simp [members,List.mem_map,List.mem_filter]

theorem plural (x : Input) : 3 ≤ size x ↔ Three x := by
  constructor
  · have nd : (members x).Nodup := Unknown.nodup _
    simp only [size,Three,← member]
    generalize members x = xs at nd ⊢
    intro h
    match xs with
    | [] | [_] | [_,_] => simp at h
    | a::b::c::xs =>
      simp only [List.nodup_cons] at nd
      refine ⟨a,b,c,?_,by simp,by simp,by simp⟩
      simp_all
  · rintro ⟨a,b,c,nd,ha,hb,hc⟩
    apply Capacity.bound_by_cover nd (members x)
    intro i hi
    rw [member]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> assumption

def Domain (x : Input) := Tense.Past x.time ∧ Three x

def past (x : Input) := Tense.nistha {time := x.time,result := .give .kta}

theorem past_iff (x : Input) : past x = true ↔ Tense.Past x.time := by
  simp [past,Tense.exactNistha.iff_spec,Tense.NisthaLaw]

/-- No existing entry in the old inflected language can realize this
lemma. Use the denotation and case pass before that lexical restriction. -/
theorem obstruction (e : Nouns.Entry) (key : e.stem = "strī") (x : Input)
    (split : Bool) (k : Nat) :
    KrtRole.histories split (frame x) .actor e k = [] := by
  have unavailable : ¬e.Available := by
    rw [← Nouns.available_iff]
    cases e with
    | ordinary s g =>
      change s = "strī" at key
      subst s
      cases g <;> decide
    | alternating r =>
      cases r <;> rename_i z <;> cases z <;> contradiction
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨d,⟨⟨c,n⟩,q,h⟩,w⟩ m
  exact unavailable ((KrtRole.histories_iff ..).mp m).2.1

def Direct (x : Input) (d : Denoted) :=
  d = .agent ∨ (¬Fresh x ∧ (d = .action ∨ d = .locus))

def Place (x : Input) (d : Denoted) := Fresh x ∧ d = .locus

def Eligible (x : Input) (d : Denoted) (c : Case) :=
  (Direct x d ∧ c = .nom) ∨ (Place x d ∧ c = .gen)

/-- The role grammar sees all rows, including the genuine unsupported
instrumental. The actor in the roster is the slot tested for expression. -/
theorem rows (x : Input) (d : Denoted) (c : Case) (n : Count) :
    (d,c) ∈ KrtRole.choices (frame x) .actor n ↔
      Eligible x d c ∨ (Fresh x ∧ d = .action ∧ c = .instr) := by
  have seats : KrtRole.roles (frame x) = [.action,.agent,.locus] := rfl
  have u : CaseAssignment.Unexpressed ⟨⟨x.event,x.group,.agent⟩,x.prior⟩ ↔ Fresh x := Iff.rfl
  rw [KrtRole.choices_iff,KrtRole.License,← KrtRole.roles_iff,seats]
  cases d <;> by_cases p : Fresh x <;>
    simp [Eligible,Direct,Place,KrtRole.Present,KrtRole.Row,KrtRole.Genitive,
      KrtRole.Restored,KrtRole.OpenHead,KrtRole.Gerundive,KrtRole.Free,
      KrtRole.Seat.denotes,KrtRole.slot,Arguments.row,frame,u,p]

def request (x : Input) (c : Case) : StrongName.Input := ⟨.stri,c,size x,false⟩

theorem admitted (x : Input) (c : Case) :
    (StrongName.issue (request x c)).isSome = true ↔
    Three x ∧ (c = .nom ∨ c = .gen) := by
  rw [Option.isSome_iff_exists]
  simp only [StrongName.issued,request,plural]
  constructor
  · rintro ⟨r,h,k⟩
    exact ⟨h,by cases r <;> first | exact .inl k | exact .inr k⟩
  · rintro ⟨h,k|k⟩
    · exact ⟨.jas,h,k⟩
    · exact ⟨.am,h,k⟩

-- connects: Panini.Whole.KrtRole | Panini.Whole.StrongName | action_limit | Only a previously open action reading asks for instrumental and that case cannot continue into either strī plural.
theorem action_limit (x : Input) :
    ((.action,.instr) ∈ KrtRole.choices (frame x) .actor .pl ↔ Fresh x) ∧
    StrongName.grammar.run (request x .instr) = [] := by
  constructor
  · simp [rows,Eligible]
  · apply Classical.byContradiction
    intro h
    have k := ((StrongName.progress _).mp h).2
    simp [request] at k

abbrev Choice := Denoted × Case

/-- Keep separate head readings even if their eventual words coincide.
Issue the actual proposed case at the cardinality of this roster. -/
def proposals (x : Input) :=
  if past x then
    Unknown.unique ((KrtRole.choices (frame x) .actor .pl).filter
      fun p => (StrongName.issue (request x p.2)).isSome)
  else []

-- connects: Panini.Whole.KrtRole | Panini.Whole.StrongName | selected | The two actual case rows with an issuable suP are determined from the dated role, previous expressions and distinct actor roster.
theorem selected (x : Input) (d : Denoted) (c : Case) :
    (d,c) ∈ proposals x ↔ Domain x ∧ Eligible x d c := by
  simp only [proposals,List.mem_ite_nil_right,past_iff,Unknown.mem_unique,
    List.mem_filter,rows,admitted,Domain]
  constructor
  · rintro ⟨time,r,three,cases⟩
    refine ⟨⟨time,three⟩,r.resolve_right ?_⟩
    rintro ⟨_,_,rfl⟩
    contradiction
  · rintro ⟨⟨time,three⟩,r⟩
    exact ⟨time,.inl r,three,r.imp And.right And.right⟩

def stage : Pass Input Choice StrongName.Input where
  accepts := Domain
  allows x t q := Domain x ∧ Eligible x t.1 t.2 ∧ q = request x t.2
  run x := (proposals x).map fun t => (t,request x t.2)
  checked := by
    rintro x ⟨d,c⟩ q
    simp only [List.mem_map,Prod.mk.injEq]
    constructor
    · rintro ⟨_,h,rfl,rfl⟩
      exact ⟨((selected ..).mp h).1,((selected ..).mp h).2,rfl⟩
    · rintro ⟨h,r,rfl⟩
      exact ⟨_,(selected ..).mpr ⟨h,r⟩,rfl,rfl⟩
  progress x := by
    constructor
    · intro h
      exact ⟨(.agent,.nom),_,h,.inl ⟨.inl rfl,rfl⟩,rfl⟩
    · exact fun ⟨_,_,h,_⟩ => h

theorem feeds : stage.Feeds StrongName.grammar := by
  rintro x ⟨d,c⟩ q ⟨h,r,rfl⟩
  exact ⟨(plural x).mpr h.2,r.imp And.right And.right⟩

def grammar := stage.chain StrongName.grammar feeds

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem continues {x : Input} {d : Denoted} {c : Case}
    (h : (d,c) ∈ proposals x) :
    ∃ t w, (((d,c),request x c,t),w) ∈ grammar.run x :=
  stage.continues StrongName.grammar feeds
    ((stage.checked ..).mpr ⟨((selected ..).mp h).1,((selected ..).mp h).2,rfl⟩)

/-! A direct specification of both endpoints. It does not call the
case grammar, affix selection, augment, stem-change or spelling code. -/

abbrev History := Decision × Contact × Boundary

def straight : History :=
  ((.jas,true),⟨.stri,StrongName.Cell.jas.index,.jas⟩,.strong)

def augmented : History :=
  ((.am,true),⟨.stri,StrongName.Cell.am.index,.nam⟩,.pada)

def nom : Text := "striyas".toList
def gen : Text := "strIRAm".toList

def Spells (c : Case) (t : History) (w : Text) :=
  (c = .nom ∧ t = straight ∧ w = nom) ∨ (c = .gen ∧ t = augmented ∧ w = gen)

theorem contact (x : Input) (c : Case) (t : History) (w : Text) :
    (t,w) ∈ StrongName.grammar.run (request x c) ↔ Three x ∧ Spells c t w := by
  rcases t with ⟨⟨r,n⟩,⟨b,i,e⟩,v⟩
  rw [StrongName.sound_complete]
  simp only [StrongName.Attached,request,plural,StrongName.Named,
    Spells,straight,augmented,Prod.mk.injEq,Contact.mk.injEq]
  cases r <;> cases e <;> cases n <;>
    simp [StrongName.Served,StrongName.Cell.row,StrongName.label,
      StrongName.Forced,and_assoc]
  all_goals
    intro _ _ hb _ _
    subst b
    rfl

def Result (x : Input) (d : Denoted) (c : Case) (t : History) (w : Text) :=
  (Direct x d ∧ c = .nom ∧ t = straight ∧ w = nom) ∨
  (Place x d ∧ c = .gen ∧ t = augmented ∧ w = gen)

-- connects: Panini.Whole.KrtRole | Panini.Whole.StrongName | sound_complete | Recover and construct every complete actor history, including the case, mandatory nadī, original index, effective edge, designation and SLP1 spelling.
theorem sound_complete (x : Input) (d : Denoted) (c : Case)
    (q : StrongName.Input) (t : History) (w : Text) :
    (((d,c),q,t),w) ∈ grammar.run x ↔
      Domain x ∧ q = request x c ∧ Result x d c t w := by
  rw [grammar.checked]
  change (Domain x ∧ Eligible x d c ∧ q = request x c) ∧
    StrongName.grammar.allows q t w ↔ _
  rw [← StrongName.grammar.checked]
  constructor
  · rintro ⟨⟨h,r,rfl⟩,k⟩
    refine ⟨h,rfl,?_⟩
    have s := ((contact ..).mp k).2
    rcases r with ⟨a,rfl⟩|⟨a,rfl⟩
    · exact .inl ⟨a,s.resolve_right (by simp)⟩
    · exact .inr ⟨a,s.resolve_left (by simp)⟩
  · rintro ⟨h,rfl,⟨a,rfl,k⟩|⟨a,rfl,k⟩⟩
    · exact ⟨⟨h,.inl ⟨a,rfl⟩,rfl⟩,(contact ..).mpr ⟨h.2,.inl ⟨rfl,k⟩⟩⟩
    · exact ⟨⟨h,.inr ⟨a,rfl⟩,rfl⟩,(contact ..).mpr ⟨h.2,.inr ⟨rfl,k⟩⟩⟩

def reading (x : Input) (d : Denoted) (w : Text) :=
  ∃ c q t, (((d,c),q,t),w) ∈ grammar.run x

theorem readback (x : Input) (d : Denoted) (w : Text) :
    reading x d w ↔ Domain x ∧ ((Direct x d ∧ w = nom) ∨ (Place x d ∧ w = gen)) := by
  simp only [reading,sound_complete]
  constructor
  · rintro ⟨_,_,_,h,_,⟨a,_,_,k⟩|⟨a,_,_,k⟩⟩
    · exact ⟨h,.inl ⟨a,k⟩⟩
    · exact ⟨h,.inr ⟨a,k⟩⟩
  · rintro ⟨h,⟨a,k⟩|⟨a,k⟩⟩
    · exact ⟨.nom,_,straight,h,rfl,.inl ⟨a,rfl,rfl,k⟩⟩
    · exact ⟨.gen,_,augmented,h,rfl,.inr ⟨a,rfl,rfl,k⟩⟩

theorem locus_iff (x : Input) (d : Denoted) :
    reading x d gen ↔ Domain x ∧ Fresh x ∧ d = .locus := by
  simp [readback,Place,show gen ≠ nom by decide]

theorem collision (x : Input) :
    reading x .action nom ∧ reading x .agent nom ∧ reading x .locus nom ↔
      Domain x ∧ ¬Fresh x := by
  simp [readback,Direct,show nom ≠ gen by decide,and_assoc]

/-! Each scan is structural on finite evidence. At most eight denotations
are tested with seven possible case rows each. The actual downstream
width is smaller. There is exactly one continuation per compatible case
because strī cannot take the optional non-nadī branch. -/

private theorem one (x : Input) (c : Case) (h : Three x)
    (k : c = .nom ∨ c = .gen) :
    (StrongName.grammar.outputs (request x c)).length = 1 := by
  obtain ⟨r,hr⟩ : ∃ r : StrongName.Cell, c = r.row := by
    rcases k with rfl | rfl
    · exact ⟨.jas,rfl⟩
    · exact ⟨.am,rfl⟩
  have a := (StrongName.issued (request x c) r).mpr ⟨(plural x).mpr h,hr⟩
  rw [StrongName.grammar,Pass.outputs_chain]
  change ((((StrongName.start (request x c)).map Prod.snd).flatMap
    StrongName.second.outputs)).length = 1
  rw [StrongName.start,a]
  cases r <;> rfl

theorem width (x : Input) : (grammar.run x).length = (proposals x).length := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs,grammar,Pass.outputs_chain]
  change ((((proposals x).map (fun t => (t,request x t.2))).map Prod.snd).flatMap
    StrongName.grammar.outputs).length = _
  simp only [List.map_map,List.flatMap_map,Function.comp_def]
  suffices ∀ xs : List Choice, xs ⊆ proposals x →
      (xs.flatMap (fun t => StrongName.grammar.outputs (request x t.2))).length =
        xs.length from this _ (fun _ h => h)
  intro xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro sub
    obtain ⟨dom,r⟩ := (selected x a.1 a.2).mp (sub List.mem_cons_self)
    rw [List.flatMap_cons,List.length_append,one x a.2 dom.2 (r.imp And.right And.right),
      ih (fun _ h => sub (List.mem_cons_of_mem _ h)),List.length_cons,Nat.add_comm]

theorem bound (x : Input) : (grammar.run x).length ≤ 3 := by
  rw [width]
  have nd : (proposals x).Nodup := by
    unfold proposals
    split
    · exact Unknown.nodup _
    · simp
  by_cases h : Fresh x
  · apply Nat.le_trans (Capacity.bound_by_cover nd [(.agent,.nom),(.locus,.gen)] ?_)
      (by decide)
    rintro ⟨d,c⟩ k
    simpa [Eligible,Direct,Place,h] using ((selected ..).mp k).2
  · apply Capacity.bound_by_cover nd [(.action,.nom),(.agent,.nom),(.locus,.nom)]
    rintro ⟨d,c⟩ k
    have a := ((selected ..).mp k).2
    simp [Eligible,Direct,Place,h] at a
    rcases a with ⟨rfl|rfl|rfl,rfl⟩ <;> simp

def sample : Input :=
  { time := ⟨12,5,8,⟨7,some 4⟩,[]⟩, event := 5, group := 20,
    mentions := [(⟨5,20,.agent⟩,2),(⟨5,20,.agent⟩,3),
      (⟨5,20,.agent⟩,2),(⟨5,20,.agent⟩,6)] }

def marked (event : Nat) : Input :=
  {sample with prior := [⟨⟨event,20,.agent⟩,some .compound⟩]}

theorem witness :
    grammar.outputs sample = [nom,gen] ∧
    grammar.outputs (marked 5) = [nom,nom,nom] ∧
    grammar.outputs (marked 6) = [nom,gen] := by
  exact ⟨rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {sample with mentions := sample.mentions.take 3} = [] ∧
    grammar.outputs {sample with mentions :=
      (⟨5,21,.agent⟩,6) :: sample.mentions.take 3} = [] ∧
    grammar.outputs {sample with time := {sample.time with now := 11}} = [] ∧
    grammar.outputs {sample with time := {sample.time with more := [⟨2,none⟩]}} = [] ∧
    (StrongName.grammar.outputs (request sample .instr)) = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.TwoWomen
