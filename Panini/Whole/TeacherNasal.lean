import Panini.Whole.CommandVerb
import Panini.Whole.DivStem
import Panini.Whole.Pass
import Panini.Certified.RootChanges
import Panini.Certified.NominalBases

/-!
# The hidden final consonants in śādhi and jahi

A single positive, active agent directive. Select the addressed loṭ
alternative, with the regular adādi treatment of śap. Lexical identity,
the semantic analysis and voice are supplied. Use bare instructional
śās and ordinary han. Include metrical śās on the regular śap-luk branch
with both markings of hi. Exclude metrical han, wishes, intensives,
tātaṅ, augments, accent and external sandhi. Output is SLP1. No claim
about other derivations of rejected inputs.

Directive and HiMarks furnish the actual suffix with its effective
markers. HiChoice previously required a supplied stem. Here we must
derive **two** different stems at that interface. The one inspected
for dhi and luk is not the one pronounced. HanStem concerns a luṅ
substitute, LostNasal concerns an infix and gerunds. Neither supplies
the missing imperative link.

* Kāśikā 3.1.68, 2.4.72 and 3.4.87 on śap, its luk and apit hi.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.68.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.72.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.87.htm
* Kāśikā 6.4.34 distinguishes the wishing entry. The Nyāsa on 35
  discusses the whole substitution, its competition with 34, and
  Vedic pit. The Kāśikā on 37 lists han among the anudāttopadeśa
  roots. We compute these general proposals before giving the more
  specific whole replacement exclusive effect at hi.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.34.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.35.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.36.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.37.htm
* Kāśikā 6.4.22 explicitly cites both śādhi (jhal visible) and
  jahi (short a invisible). Compare Bālamanoramā on 36. The spelling
  of both imperatives is attested there in the discussion of opacity.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.22.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.101.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.105.htm
-/

namespace Panini.Whole.TeacherNasal
open Batch Certified
open StemChanges (Verb Text)
open Directive (Speech hi)
open StemElisions (Slot)

structure Input where
  speech : Speech
  verb : Verb
  occupied : Option PastStems.Marker := none

def Lexical (i : Input) :=
  i.verb = .instruct ∨ (i.verb = .han ∧ i.speech.metrical = false)

def Domain (i : Input) :=
  Lexical i ∧ Directive.Addresses i.speech ∧ i.occupied = none

def old : Verb → Text
  | .instruct => ['S','A','s']
  | .han => ['h','a','n']
  | _ => []

/-! The class sign is required to be insertible and actually lost.
Only the two specified lexical entries reach this stage. -/
def seed (i : Input) (h : B062.Imperative) : PastStems.Input :=
  {root := .lex (String.mk (old i.verb)), gana := .ad, current := i.occupied,
   next := .hi, vedic := i.speech.metrical,
   sarva := Absolutives.assigns (Directive.designation h) .sarvadhatuka}

def removal (i : Input) (h : B062.Imperative) : RootChanges.Theme :=
  let q := PastStems.trial (seed i h) .sap
  ⟨if q.x.gana == .ad then .adadi else .other,
   if q.out.slot == .sap then .sap else .other, .luk⟩

def contact (i : Input) (h : B062.Imperative) :=
  PastStems.run PastStems.sap (PastStems.trial (seed i h) .sap) &&
  RootChanges.sapBy .luk (removal i h)

def Contact (i : Input) (h : B062.Imperative) :=
  PastStems.Sap (PastStems.trial (seed i h) .sap) ∧ RootChanges.adSpec (removal i h)

-- connects: Panini.Certified.PastStems | Panini.Certified.RootChanges | contact_iff | Inspect the sign actually given before the personal ending for adādi deletion.
theorem contact_iff (i : Input) (h : B062.Imperative) :
    contact i h = true ↔ Contact i h := by
  rw [contact,Bool.and_eq_true,PastStems.exactSap.iff_spec,RootChanges.exactAd.iff_spec]
  rfl

theorem vacant (i : Input) (h : B062.Imperative) :
    Contact i h ↔ i.occupied = none := by
  have g := (DivStem.gives_iff (seed i h) .sap .sap).mpr rfl
  have a : RootChanges.adSpec (removal i h) := ⟨rfl,rfl,rfl⟩
  rw [Contact,PastStems.Sap,and_iff_left a,and_iff_left g]
  exact ⟨fun z => z.1.2,fun z => ⟨⟨Directive.designated _,z⟩,Or.inl rfl⟩⟩

def starts (i : Input) :=
  if i.verb == .instruct || (i.verb == .han && !i.speech.metrical) then
    (Directive.forms i.speech).filter (contact i)
  else []

def Start (i : Input) (h : B062.Imperative) :=
  Lexical i ∧ Directive.Addresses i.speech ∧
  (h = hi false ∨ (i.speech.metrical = true ∧ h = hi true)) ∧ Contact i h

-- connects: Panini.Whole.Directive | Panini.Certified.PastStems | starts_iff | Address agreement and the resulting hi control the sign at the same vacant occurrence.
theorem starts_iff (i : Input) (h : B062.Imperative) :
    h ∈ starts i ↔ Start i h := by
  simp [starts,Bool.or_eq_true,Bool.and_eq_true,Start,Lexical,
    Directive.choices,contact_iff,and_assoc]

/-! Compute both the less specific proposals and the exceptional
ones using the sounds and the marks of the same instance of hi. -/
def affix (h : B062.Imperative) : StemChanges.Affix :=
  {tag := .hi, sounds := (Directive.following h).sounds,
   marks := (Directive.following h).marks}

def nasal (h : B062.Imperative) (b : Text) : StemChanges.Final :=
  {left := ['h','a'],last := 'n',unaccentedTeaching := true,
   following := affix h,out := b}

def General (v : Verb) (h : B062.Imperative) (b : Text) :=
  StemChanges.Shift ⟨v,affix h,b⟩ ∨ (v = .han ∧ StemChanges.Standard (nasal h b))

def general (v : Verb) (h : B062.Imperative) : List Text :=
  [['S','i','s'],['h','a']].filter fun b =>
    StemChanges.shift ⟨v,affix h,b⟩ ||
    (v == .han && StemChanges.lastRun StemChanges.standard [.omit] (nasal h b))

theorem general_iff (v : Verb) (h : B062.Imperative) (b : Text) :
    b ∈ general v h ↔ General v h b := by
  rw [general,List.mem_filter,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    StemChanges.exactShift.iff_spec,StemChanges.exactStandard.iff_spec]
  refine ⟨fun z => z.2,fun z => ⟨?_,z⟩⟩
  rcases z with s|⟨_,n⟩
  · exact List.mem_cons.mpr (.inl s.2)
  · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr n.2.2.2))

/-- Project the two certified executable tests whose common helper
is private to StemChanges. -/
private def check {ref : String} {f : StemChanges.Command → Bool}
    {s : StemChanges.Command → Prop} (_ : RuleExact ref f s) := f

private theorem check_iff {ref : String} {f : StemChanges.Command → Bool}
    {s : StemChanges.Command → Prop} (law : RuleExact ref f s) (q : StemChanges.Command) :
    check law q = true ↔ s q := law.iff_spec _

def Exceptional (v : Verb) (h : B062.Imperative) (b : Text) :=
  StemChanges.Teacher ⟨v,affix h,b⟩ ∨ StemChanges.Strike ⟨v,affix h,b⟩

def exceptions (v : Verb) (h : B062.Imperative) : List Text :=
  [['S','A'],['j','a']].filter fun b =>
    check StemChanges.exactTeacher ⟨v,affix h,b⟩ ||
    check StemChanges.exactStrike ⟨v,affix h,b⟩

theorem exceptions_iff (v : Verb) (h : B062.Imperative) (b : Text) :
    b ∈ exceptions v h ↔ Exceptional v h b := by
  rw [exceptions,List.mem_filter,Bool.or_eq_true,check_iff,check_iff]
  refine ⟨fun z => z.2,fun z => ⟨?_,z⟩⟩
  rcases z with s|n
  · exact List.mem_cons.mpr (.inl s.2.2)
  · exact List.mem_cons.mpr (.inr (List.mem_singleton.mpr n.2.2))

def stems (v : Verb) (h : B062.Imperative) :=
  if exceptions v h = [] then general v h else exceptions v h

def Wins (v : Verb) (h : B062.Imperative) (b : Text) :=
  Exceptional v h b ∨ ((¬ ∃ z, Exceptional v h z) ∧ General v h b)

theorem priority (v : Verb) (h : B062.Imperative) (b : Text) :
    b ∈ stems v h ↔ Wins v h b := by
  simp only [Wins,← exceptions_iff,← general_iff]
  cases e : exceptions v h with
  | nil => simp [stems,e]
  | cons a t =>
    have wit : ∃ z, z ∈ a :: t := ⟨a,by simp⟩
    simp [stems,e,wit]

/-- The ordinary apit analysis gives a real competitor in each case.
The Vedic pit analysis of śās loses just that competitor. -/
-- connects: Panini.Whole.HiMarks | Panini.Certified.StemChanges | rivals | The transferred effective marks determine whether i or loss of n was independently licensed before the whole replacement.
theorem rivals (b : Text) (p : Bool) :
    (General .instruct (hi p) b ↔ p = false ∧ b = ['S','i','s']) ∧
    (General .han (hi p) b ↔ p = false ∧ b = ['h','a']) ∧
    (Wins .instruct (hi p) b ↔ b = ['S','A']) ∧
    (Wins .han (hi p) b ↔ b = ['j','a']) := by
  have mark : StemChanges.Marked (affix (hi p)) ↔ p = false := by
    simp only [StemChanges.Marked,affix,(Directive.inherited p).2]
    cases p <;> decide
  have startsH : StemChanges.Begins StemChanges.Hal (affix (hi p)) :=
    ⟨'h',['i'],(Directive.inherited p).1,Or.inl (Or.inr (by decide))⟩
  have startsJ : StemChanges.Begins StemChanges.Jhal (affix (hi p)) :=
    ⟨'h',['i'],(Directive.inherited p).1,Or.inr (by decide)⟩
  have c : StemChanges.Classes (nasal (hi p) b) :=
    ⟨.inr (.inr (.inr (.inl rfl))),.inl rfl⟩
  have tag : (affix (hi p)).tag = .hi := rfl
  have fst : (nasal (hi p) b).following = affix (hi p) := rfl
  have l : (nasal (hi p) b).left = ['h','a'] := rfl
  have out : (nasal (hi p) b).out = b := rfl
  simp [General,StemChanges.Shift,tag,mark,startsH,StemChanges.Standard,c,fst,
    startsJ,l,out,← priority,stems,show exceptions .instruct (hi p) = [['S','A']] by rfl,
    show exceptions .han (hi p) = [['j','a']] by rfl]

/-! Visibility at the two checks on the preceding segment. In this
one-ending model the event id identifies the occurrence of hi. We
quantify also over other occurrences to isolate what sameness does.
The metrical marker check in 103 does not read that segment. -/
inductive Consumer where
  | jhal | shortA

def view (v : Verb) (b : Text) (event next : Nat) (k : Consumer)
    (read : Text) : NominalBases.Visibility :=
  ⟨⟨6,4,if v = .instruct then 35 else 36⟩,
   ⟨6,4,match k with | .jhal => 101 | .shortA => 105⟩,
   event,next,.other,.other,old v,b,read,b⟩

def seen (v : Verb) (b : Text) (event next : Nat) :=
  if NominalBases.hide (view v b event next .jhal b) then old v else b

theorem read_eq (v : Verb) (b : Text) (event next : Nat) :
    seen v b event next = if event = next then old v else b := by
  have eq : NominalBases.hide (view v b event next .jhal b) = (event == next) := by
    cases v <;> change (true && true && (event == next) && true) = _ <;> simp
  simp [seen,eq]

theorem view_iff (v : Verb) (b : Text) (e n : Nat) (k : Consumer) (r : Text) :
    NominalBases.View (view v b e n k r) ↔ r = seen v b e n := by
  rw [← NominalBases.exactView.iff_spec,NominalBases.inspect]
  have same : NominalBases.hide (view v b e n k r) =
      NominalBases.hide (view v b e n .jhal b) := by cases k <;> rfl
  rw [same]
  change ((r,b) == (seen v b e n,b)) = true ↔ _
  simp

def boundary (r : Text) : Directive.Site :=
  ⟨.other,r.dropLast,r.getLast?.getD '?',.root⟩

def slots (i : Input) (next : Nat) (h : B062.Imperative) (b : Text) :=
  Directive.resolve true (boundary (seen i.verb b i.speech.event next))
    i.speech.metrical h

def Ending (i : Input) (h : B062.Imperative) (b : Text) (z : Slot) :=
  ∃ r, NominalBases.View (view i.verb b i.speech.event i.speech.event .jhal r) ∧
    NominalBases.View (view i.verb b i.speech.event i.speech.event .shortA r) ∧
    Directive.Permitted true (boundary r) i.speech.metrical h.pit z

-- connects: Panini.Certified.NominalBases | Panini.Whole.HiChoice | ending_iff | Derive a common view of the original final for both suffix checks while retaining the changed root.
theorem ending_iff (i : Input) (h : B062.Imperative) (b : Text) (z : Slot)
    (a : Start i h) :
    z ∈ slots i i.speech.event h b ↔ Ending i h b z := by
  simp only [Ending,view_iff,exists_eq_left,eq_self,true_and]
  rcases a.2.2.1 with rfl|⟨_,rfl⟩ <;> exact Directive.resolve_iff ..

abbrev Trace := B062.Imperative × Text × Slot

def finish (i : Input) (next : Nat) (h : B062.Imperative) : List (Trace × Text) :=
  (stems i.verb h).flatMap fun b =>
    (slots i next h b).map fun z => ((h,b,z), b ++ Directive.sounds z)

def run (i : Input) :=
  (starts i).flatMap (finish i i.speech.event)

def History (i : Input) (t : Trace) (w : Text) :=
  Start i t.1 ∧ Wins i.verb t.1 t.2.1 ∧ Ending i t.1 t.2.1 t.2.2 ∧
    w = t.2.1 ++ Directive.sounds t.2.2

-- connects: Panini.Certified.StemChanges | Panini.Whole.HiChoice | sound_complete | Resolve a competing stem proposal and use the original consonant to evaluate the addressed ending on that same history.
theorem sound_complete (i : Input) (t : Trace) (w : Text) :
    (t,w) ∈ run i ↔ History i t w := by
  rcases t with ⟨h,b,z⟩
  simp only [run,finish,List.mem_flatMap,List.mem_map,Prod.mk.injEq,starts_iff,priority]
  constructor
  · rintro ⟨_,a,_,s,_,q,⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨a,s,(ending_iff _ _ _ _ a).mp q,rfl⟩
  · rintro ⟨a,s,q,rfl⟩
    exact ⟨h,a,b,s,z,(ending_iff _ _ _ _ a).mpr q,⟨rfl,rfl,rfl⟩,rfl⟩

theorem starts_eq (i : Input) (a : Domain i) :
    starts i = if i.speech.metrical then [hi false,hi true] else [hi false] := by
  have ok : (i.verb == .instruct || (i.verb == .han && !i.speech.metrical)) = true := by
    simpa [Lexical] using a.1
  have c (h : B062.Imperative) : contact i h = true :=
    (contact_iff ..).mpr ((vacant ..).mpr a.2.2)
  rw [starts,if_pos ok,Directive.list_forms a.2.1]
  cases i.speech.metrical <;> simp [c]

theorem start_domain {i : Input} {h : B062.Imperative} (a : Start i h) : Domain i :=
  ⟨a.1,a.2.1,(vacant ..).mp a.2.2.2⟩

theorem rejected (i : Input) (a : ¬Domain i) : run i = [] := by
  have e : starts i = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun h m => a (start_domain ((starts_iff i h).mp m))
  simp [run,e]

/-- The effective marker can alter the losing proposal but
cannot change the spoken result. The two histories remain distinct. -/
def expected (v : Verb) (p : Bool) : Trace × Text :=
  if v = .instruct then
    ((hi p,['S','A'],Directive.changed),['S','A','D','i'])
  else ((hi p,['j','a'],Directive.retained),['j','a','h','i'])

theorem finished (i : Input) (p : Bool) (a : Lexical i)
    (mark : p = false ∨ i.speech.metrical = true) :
    finish i i.speech.event (hi p) = [expected i.verb p] := by
  simp only [finish,slots,read_eq,if_pos rfl]
  rcases a with s|⟨s,r⟩
  · rw [s]
    cases i.speech.metrical <;> cases p <;> rfl
  · rw [r] at mark
    have hp : p = false := mark.resolve_right (by decide)
    rw [s,r,hp]
    rfl

theorem histories (i : Input) (a : Domain i) :
    run i = if i.speech.metrical then [expected i.verb false, expected i.verb true]
      else [expected i.verb false] := by
  rw [run,starts_eq i a]
  cases e : i.speech.metrical
  · simp [finished i false a.1 (.inl rfl)]
  · simp [finished i false a.1 (.inl rfl),finished i true a.1 (.inr e)]

theorem continues (i : Input) (h : B062.Imperative) (a : Start i h) :
    ∃ b z w, ((h,b,z),w) ∈ run i := by
  have m := (starts_iff ..).mpr a
  obtain ⟨p,rfl,k⟩ : ∃ p, h = hi p ∧ (p = false ∨ i.speech.metrical = true) := by
    rcases a.2.2.1 with rfl|⟨v,rfl⟩
    · exact ⟨false,rfl,.inl rfl⟩
    · exact ⟨true,rfl,.inr v⟩
  have u : expected i.verb p ∈ run i :=
    List.mem_flatMap.mpr ⟨hi p,m,by rw [finished i p a.1 k]; simp⟩
  unfold expected at u
  split at u <;> exact ⟨_,_,_,u⟩

theorem progress (i : Input) : Domain i ↔ run i ≠ [] := by
  constructor
  · intro a
    rw [histories i a]
    split <;> simp
  · intro m
    exact Classical.byContradiction fun h => m (rejected i h)

/-- Finite scans of the actual hi alternatives, then two fixed stem
pools and one terminating ending pass. No iteration of a replacement. -/
theorem bound (i : Input) : (run i).length ≤ 2 := by
  by_cases a : Domain i
  · rw [histories i a]
    split <;> simp
  · simp [rejected i a]

def derivation : Pass Input Trace Text where
  accepts := Domain
  allows := History
  run := run
  checked := sound_complete
  progress i := by
    rw [progress]
    constructor
    · intro a
      obtain ⟨⟨t,w⟩,m⟩ := List.exists_mem_of_ne_nil _ a
      exact ⟨t,w,(sound_complete ..).mp m⟩
    · rintro ⟨t,w,m⟩
      exact List.ne_nil_of_mem ((sound_complete ..).mpr m)

theorem words_iff (i : Input) (w : Text) :
    w ∈ derivation.outputs i ↔ ∃ t, History i t w := derivation.realizes _ _

/-- A different support would let the later checks see śā or ja.
The following two results are counterfactual, not extra Sanskrit forms. -/
theorem different_support (i : Input) (n : Nat) (d : i.speech.event ≠ n)
    (a : Lexical i) (r : i.speech.metrical = false) :
    (finish i n (hi false)).map Prod.snd =
      [if i.verb = .instruct then ['S','A','h','i'] else ['j','a']] := by
  simp only [finish,slots,read_eq,if_neg d,r]
  rcases a with s|⟨s,_⟩ <;> rw [s] <;> rfl

def ask : Speech := ⟨7,.injunction,⟨1,1⟩,some ⟨.yusmad,1,.understood⟩,false⟩

theorem attested :
    derivation.outputs ⟨ask,.instruct,none⟩ = ["SADi".toList] ∧
    derivation.outputs ⟨ask,.han,none⟩ = ["jahi".toList] ∧
    derivation.outputs ⟨{ask with metrical := true},.instruct,none⟩ =
      ["SADi".toList,"SADi".toList] := by
  exact ⟨rfl,rfl,rfl⟩

theorem controls :
    run ⟨ask,.wish,none⟩ = [] ∧ run ⟨ask,.hanIntensive,none⟩ = [] ∧
    run ⟨{ask with actor := ⟨1,2⟩},.han,none⟩ = [] ∧
    run ⟨{ask with associate := some ⟨.yusmad,2,.understood⟩},.instruct,none⟩ = [] ∧
    run ⟨ask,.instruct,some .syan⟩ = [] ∧
    "ja".toList ∉ derivation.outputs ⟨ask,.han,none⟩ ∧
    "SAhi".toList ∉ derivation.outputs ⟨ask,.instruct,none⟩ := by
  rw [attested.1,attested.2.1]
  exact ⟨rfl,rfl,rfl,rfl,rfl,by decide,by decide⟩

end Panini.Whole.TeacherNasal
