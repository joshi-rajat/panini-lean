import Panini.Whole.Pass
import Panini.Whole.StackForced
import Panini.Certified.Coordination
import Panini.Certified.KrtFormation
import Panini.Certified.ActionNouns
import Panini.Certified.VerbAlternation
import Panini.Certified.EndingChanges
import Panini.Certified.AccentBases
import Panini.Certified.FinalAccent

/-!
# From a particle construed with kṝ to an accented lexical stem

One immediately preceding ava, apa or vi and the scattering root in ordinary
speech. The input supplies occurrence links, finite occurrences, semantic
analysis, timing of the underlying junction, and the two lexical pitches
of the right member. The pitches allow arbitrary prior markings so that
the priority proof also covers coincident and conflicting treatments.
Each result records the lower-priority preservation proposal and the
winner's complete vowel tier on the *generated* stem.

Kāśikā on the nonfinite tatpuruṣa and exclusion of karmapravacanīya
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.18.htm
The two marked affix grants and the treatment of final ṝ
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.57.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.135.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.100.htm
We restrict ap to the productive nonagent naming analysis. For the
waste site the underlying object sense is retained by association.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.148.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.149.htm
The longer Kāśikā reading reserves both forms for a bird. See also
the different scope reported in Bālamanoramā on the same page.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.150.htm
The gati + kṛt analysis makes preservation (6.2.139) available, then
ap and ka fall under the more specific final pitch of 6.2.144.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.144.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.158.htm

This is the language of these lexical prescriptions. Rejection leaves
ordinary derivatives elsewhere open. Affix class, marker identities and
their erasure are fixed for ap and ka. We use the certified spellings
including retroflexion. No general ṣatva, independent sources of suṭ,
other predicates, inflection, special accent exceptions or recitation.
-/

namespace Panini.Whole.LexPitch
open Batch Certified
open FinalAccent (Pitch)
open B130 (Seat)

inductive Particle where
  | ava | apa | vi
  deriving DecidableEq

def Particle.text : Particle → String
  | .ava => "ava" | .apa => "apa" | .vi => "vi"

def Particle.entry : Particle → ActionNouns.Preverb
  | .ava => .ava | .apa => .apa | .vi => .vi

inductive Affix where
  | ap | ka
  deriving DecidableEq

structure Input where
  left : Particle
  first : Nat
  root : Nat
  related : List Nat
  reference : Particles.Reference := .nonSubstantial
  use : B017.Frame := .other
  finite : List Nat := []
  role : ActionNouns.Role
  naming : Bool
  sense : AccentBases.Denotation
  scale : Nat
  start : Nat
  duration : Nat
  next : Nat
  radical : Pitch
  ending : Pitch

def action (x : Input) : Particles.Action := ⟨x.root,.other "kṝ.scatter",false⟩
def token (x : Input) : Stack.Token := ⟨x.left.text,x.use,x.reference,x.related⟩
def preverb (x : Input) := Stack.bit (action x) true (token x)

def plan (x : Input) := Coordination.Plan.join .tatpurusa [x.first,x.root]

def pair (x : Input) : Coordination.Particle :=
  {context := ⟨⟨⟨x.first,x.left.text,none⟩,⟨x.root,"kṝ.scatter",none⟩,
                  x.related.map (x.first,·)⟩,x.finite⟩
   indeclinables := []
   gati := if preverb x then [x.first] else []
   pradi := B015.pradi
   karmapravacaniya := if Stack.designates (action x) true (token x) then [x.first] else []}

def junction (x : Input) : Person.Contact :=
  ⟨x.scale,[⟨if x.left == .vi then "i" else "a",x.start,x.duration⟩,⟨"k",x.next,1⟩],0⟩

def ready (x : Input) :=
  preverb x && Coordination.particleRun ⟨pair x,plan x⟩ && Person.closeRun (junction x)

def Scope (x : Input) :=
  Stack.Prefix (action x) true (token x) ∧
  x.first ≠ x.root ∧ x.first ∉ x.finite ∧ x.root ∉ x.finite ∧
  2 * x.next = 2 * (x.start + x.duration) + (2*x.scale+2)

theorem verbal (x : Input) :
    preverb x = true ↔ Stack.Prefix (action x) true (token x) :=
  Stack.bit_iff _ _ _ (by simp [action])

theorem contact (x : Input) :
    Person.closeRun (junction x) = true ↔
    2 * x.next = 2 * (x.start + x.duration) + (2*x.scale+2) := by
  rw [Person.exactContact.iff_spec]
  simp [Person.closeSpec,junction]
  constructor
  · rintro ⟨_,_,⟨rfl,rfl⟩,c⟩
    exact c
  · exact fun c => ⟨_,_,⟨rfl,rfl⟩,c⟩

-- connects: Panini.Whole.StackForced | Panini.Certified.Coordination | ready_iff | The resolved preverb establishes the gati route and the directed link on the very occurrences whose nonfiniteness is checked.
theorem ready_iff (x : Input) : ready x = true ↔ Scope x := by
  rw [ready,Bool.and_eq_true,Bool.and_eq_true,Coordination.exactParticles.iff_spec,
    verbal,contact]
  constructor
  · rintro ⟨⟨p,q⟩,c⟩
    exact ⟨p,q.1.1,q.1.2.2.1,q.1.2.2.2,c⟩
  · rintro ⟨p,ne,a,b,c⟩
    refine ⟨⟨p,⟨ne,.inl ?_,a,b⟩,.inr (.inl ?_),rfl⟩,c⟩
    · exact List.mem_map.mpr ⟨x.root,p.1.2,rfl⟩
    · simp [pair,(verbal x).mpr p]

/-! The same role chooses the only grant to try, independently of
the denotation. Both suffixes leave a, but only one blocks guṇa. -/

def apSite (x : Input) : ActionNouns.Query :=
  let ps := [x.left.entry]
  ⟨{key := "kṝ.scatter", sounds := "kṝ", preverbs := ps,
    meaning := .participant x.role x.naming},ps,"kṝ",.ap⟩

def kaSite (x : Input) : KrtFormation.Query :=
  let i : KrtFormation.Input :=
    {key := "kṝ.scatter", sounds := [.c "k",.longR], preverbs := [x.left.text],gender := .m}
  ⟨i,KrtFormation.assemble i .agent "ka"⟩

def grant (x : Input) : Affix → Bool
  | .ap => ActionNouns.select ActionNouns.apEnding [.ap] (apSite x)
  | .ka => x.role == .agent && KrtFormation.run KrtFormation.simpleKa (kaSite x)

theorem ap_iff (x : Input) :
    grant x .ap = true ↔ x.role ≠ .agent ∧ x.naming = true := by
  rw [grant,ActionNouns.exactAp.iff_spec]
  have e : ActionNouns.Ends (apSite x).x 'ṝ' := ⟨['k'],rfl,by simp⟩
  simp only [ActionNouns.ApReading,e,true_or,true_and]
  simp [ActionNouns.Gives,ActionNouns.Result,ActionNouns.Ordinary,apSite,and_assoc,and_comm]

theorem ka_iff (x : Input) : grant x .ka = true ↔ x.role = .agent := by
  rw [grant,Bool.and_eq_true,beq_iff_eq,KrtFormation.exactSimpleKa.iff_spec]
  exact and_iff_left ⟨.inr (.inr (.inr rfl)),rfl,rfl,rfl⟩

def ending : Affix → VerbAlternation.Suffix
  | .ap => {cls := .ardha,text := ['a'],marks := [.p]}
  | .ka => {cls := .ardha,text := ['a'],marks := [.k]}

def site (f : Affix) : VerbAlternation.Site :=
  {left := ['k'], trial := 'F', right := [], a := ending f, out := 'k' :: B175.guna 'F'}

def change (f : Affix) : EndingChanges.Liquid :=
  {kind := .root, before := (site f).left, focus := (site f).trial,
   grade := if VerbAlternation.regularRun (site f) then some .guna else none,
   result := (site f).left ++ ['i','r']}

def stem (f : Affix) := String.mk
  ((if EndingChanges.liquidRun false (change f) then (change f).result else (site f).out)
    ++ (ending f).text)

theorem graded (f : Affix) : VerbAlternation.regularRun (site f) = true ↔ f = .ap := by
  rw [VerbAlternation.exactRegular.iff_spec]
  cases f with
  | ap =>
    exact iff_of_true ⟨⟨.inr rfl,by decide,by decide,by decide,by decide⟩,rfl,
      ['a','r'],.inr (.inr (.inl ⟨.inr rfl,rfl⟩)),rfl⟩ rfl
  | ka => exact iff_of_false (fun h => h.1.2.1 (by decide)) (by decide)

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.EndingChanges | stem_iff | Feed the actual guṇa decision on final ṝ to ir, with k and p differentiated before assembling the common audible suffix.
theorem stem_iff (f : Affix) :
    stem f = (match f with | .ap => "kara" | .ka => "kira") := by
  have irr : EndingChanges.liquidRun false (change f) = true ↔ f = .ka := by
    rw [EndingChanges.exactIr.iff_spec]
    have k : ¬ EndingChanges.Labial (change f) := by
      rintro ⟨xs,c,h,i⟩
      change ['k'] = xs ++ [c] at h
      have z := congrArg List.getLast? h
      simp at z
      subst c
      simp at i
    cases f with
    | ap =>
      refine iff_of_false (fun h => h.1.2.2 .guna ?_) (by decide)
      simp [change,(graded .ap).mpr rfl]
    | ka =>
      refine iff_of_true ⟨⟨rfl,rfl,?_⟩,rfl,k,rfl⟩ rfl
      have no : VerbAlternation.regularRun (site .ka) ≠ true :=
        mt (graded .ka).mp (by decide)
      simp [change,no]
  unfold stem
  cases f <;> simp only [irr,reduceCtorEq,if_false,if_true] <;> rfl

/-! Lexical derivations. For the bird analysis we try the augmented
and bare junction, both subject to the same meaning restriction. -/

def form (p : Particle) (f : Affix) (inserted : Bool) :=
  if inserted then B130.augmented p.text (stem f) else p.text ++ stem f

def query (x : Input) (f : Affix) (b : Bool) : AccentBases.Lex :=
  ⟨x.left.text,stem f,x.sense,form x.left f b,if f == .ap then .kirAp else .kirKa⟩

def allowed (x : Input) (f : Affix) (b : Bool) : Bool :=
  let q := query x f b
  grant x f && ((x.role == .object && AccentBases.waste q) ||
    AccentBases.chariot q || AccentBases.birds q)

def Nonagent (x : Input) :=
  x.role ≠ .agent ∧ x.naming = true ∧
  ((x.left = .ava ∧ x.role = .object ∧ (x.sense = .waste ∨ x.sense = .wasteSite)) ∨
   (x.left = .apa ∧ x.sense = .chariotPart))

def Agent (x : Input) :=
  x.role = .agent ∧ x.left = .vi ∧ x.sense = .bird

def Fits (x : Input) (f : Affix) (b : Bool) : Prop :=
  (Nonagent x ∧ f = .ap ∧ b = true) ∨ (Agent x ∧ f = .ka)

-- connects: Panini.Certified.ActionNouns | Panini.Certified.AccentBases | branches | A named participant and a compatible denotation are necessary even with ap and guṇa.
-- connects: Panini.Certified.KrtFormation | Panini.Certified.AccentBases | branches | Agent ka and the bird designation license both and only the two vi junctions.
theorem branches (x : Input) (f : Affix) (b : Bool) :
    allowed x f b = true ↔ Fits x f b := by
  simp only [allowed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    AccentBases.exactWaste.iff_spec,AccentBases.exactChariot.iff_spec,
    AccentBases.exactBirds.iff_spec,AccentBases.Waste,AccentBases.Chariot,
    AccentBases.Birds,AccentBases.At,query,Fits,Nonagent,Agent]
  cases e : x.left <;> cases f <;> cases b <;>
    simp [e,ap_iff,ka_iff,Particle.text,form,stem_iff,B130.augmented,
      and_assoc,and_left_comm,and_comm]

/-! Derive the competing profiles on the same authorized compound.
The first member's lexical pitches are immaterial to either proposal.
We keep both positions of the supplied right member separately. -/

def kind : Coordination.Plan → FinalAccent.Kind
  | .join .tatpurusa _ => .tatpurusa
  | _ => .other

def frame (x : Input) (f : Affix) (b : Bool) : FinalAccent.Frame :=
  let silent : FinalAccent.Slot := {lexical := .low}
  {left := ⟨x.left.text,silent,if x.left == .vi then [] else [silent]⟩
   right := ⟨stem f,{lexical := x.radical},[{lexical := x.ending}]⟩
   whole := form x.left f b
   kind := kind (plan x)
   gati := preverb x
   rightAffix := some (if f == .ap then .ap else .ka)}

def profiles (z : FinalAccent.Frame) :=
  let keep := FinalAccent.score z .natural
  let prescribed := FinalAccent.score z .rightLast
  let prior := if FinalAccent.run .natural FinalAccent.derivative ⟨z,keep⟩ then keep else []
  let winner := if FinalAccent.run .rightLast FinalAccent.eight ⟨z,prescribed⟩
                then prescribed else prior
  (prior,winner.idxOf .high)

def vowels : Particle → List Char
  | .ava | .apa => ['a','a']
  | .vi => ['i']

def prior (x : Input) :=
  List.replicate (vowels x.left).length Pitch.low ++ [x.radical,x.ending]

theorem priority (x : Input) (f : Affix) (b : Bool) (h : Scope x) :
    profiles (frame x f b) = (prior x,(vowels x.left).length + 1) := by
  let z := frame x f b
  have conn : FinalAccent.Connected z := ⟨rfl,.inl ((verbal x).mpr h.1)⟩
  have deriv : FinalAccent.run .natural FinalAccent.derivative
      ⟨z,FinalAccent.score z .natural⟩ = true :=
    (FinalAccent.exactDerivative.iff_spec _).mpr
      ⟨⟨conn,_,rfl⟩,(FinalAccent.pattern_iff ..).mpr rfl⟩
  have special : FinalAccent.run .rightLast FinalAccent.eight
      ⟨z,FinalAccent.score z .rightLast⟩ = true := by
    apply (FinalAccent.exactEight.iff_spec _).mpr
    refine ⟨⟨conn,?_⟩,(FinalAccent.pattern_iff ..).mpr rfl⟩
    cases f <;> simp [z,frame]
  change profiles z = _
  simp only [profiles,deriv,special,if_true]
  simp only [z,frame,FinalAccent.score,FinalAccent.Member.all,prior]
  cases x.left <;> rfl

def tone : Pitch → B130.Tone
  | .high => .udatta | .low => .anudatta | .svarita => .svarita

structure Output where
  spelling : String
  provisional : List Pitch
  tier : List Seat
  deriving DecidableEq

def realize (x : Input) (f : Affix) (b : Bool) : Output :=
  let w := form x.left f b
  let ps := profiles (frame x f b)
  let unit := (B133.nuclei w.toList).zip (ps.1.map tone)
  ⟨w,ps.1,B130.place .acute ps.2 unit⟩

/-- Specification by independent member spelling, erasure of every
earlier pitch and an acute on the last vowel of the actual word. -/
def Written (p : Particle) (f : Affix) (b : Bool) :=
  p.text ++ (if b then (if p = .vi then "ṣ" else "s") else "") ++
    (if f = .ap then "kara" else "kira")

def lowered (cs : List Char) : List Seat := cs.map (·,B130.Tone.anudatta)

def Readout (x : Input) (f : Affix) (b : Bool) (o : Output) :=
  o.spelling = Written x.left f b ∧ o.provisional = prior x ∧
  ∃ cs, B133.nuclei o.spelling.toList = cs ++ ['a'] ∧ o.tier = lowered cs ++ [('a',.udatta)]

def front (p : Particle) (f : Affix) :=
  vowels p ++ [if f = .ap then 'a' else 'i']

theorem letters (p : Particle) (f : Affix) (b : Bool) :
    form p f b = Written p f b ∧
    B133.nuclei (Written p f b).toList = front p f ++ ['a'] := by
  rw [form,stem_iff]
  cases p <;> cases f <;> cases b <;> exact ⟨rfl,rfl⟩

theorem lower_at_end (xs : List Seat) (v : Seat) :
    B130.place .acute xs.length (xs ++ [v]) = xs.map B130.lower ++ [(v.1,.udatta)] := by
  let t : AccentBases.Winner :=
    ⟨xs ++ [v],xs.length,.acute,xs.map B130.lower ++ [(v.1,.udatta)]⟩
  have r : AccentBases.Single t := ⟨xs,v,[],rfl,rfl,rfl⟩
  have a := (AccentBases.exactSingle.iff_spec t).mpr r
  simp only [AccentBases.clear,Bool.and_eq_true,beq_iff_eq] at a
  exact a.2.symm

def before (x : Input) (f : Affix) :=
  (front x.left f).zip
    ((List.replicate (vowels x.left).length Pitch.low ++ [x.radical]).map tone)

theorem actual (x : Input) (f : Affix) (b : Bool) (h : Scope x) :
    realize x f b =
      ⟨Written x.left f b,prior x,lowered (front x.left f) ++ [('a',.udatta)]⟩ := by
  obtain ⟨sp,nu⟩ := letters x.left f b
  have unit : ((front x.left f ++ ['a']).zip ((prior x).map tone)) =
      before x f ++ [('a',tone x.ending)] := by
    unfold before prior front
    cases x.left <;> rfl
  have size : (vowels x.left).length + 1 = (before x f).length := by
    unfold before front
    cases x.left <;> rfl
  have low : (before x f).map B130.lower = lowered (front x.left f) := by
    unfold before front
    cases x.left <;> rfl
  simp only [realize,priority x f b h,sp,nu,unit,size,lower_at_end,low]

-- connects: Panini.Certified.FinalAccent | Panini.Certified.AccentBases | readout_iff | Apply the more specific gati plus ap or ka final prescription to the preserved pitch proposal, clearing every other vowel in the generated spelling.
theorem readout_iff (x : Input) (f : Affix) (b : Bool) (o : Output) (h : Scope x) :
    realize x f b = o ↔ Readout x f b o := by
  rw [actual x f b h]
  have nu := (letters x.left f b).2
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,_,nu,rfl⟩
  · rcases o with ⟨w,prev,t⟩
    rintro ⟨rfl,rfl,cs,e,rfl⟩
    have v := List.append_cancel_right (nu.symm.trans e)
    rw [v]

/-! Complete generator. Dispatch by role once and test just the
two insertion choices. No rule number, proposed pitch or target
string appears in the input. -/

abbrev Trace := Affix × Bool

def choose (x : Input) := if x.role == .agent then Affix.ka else Affix.ap

def run (x : Input) : List (Trace × Output) :=
  if ready x then
    let f := choose x
    ([true,false].filter (allowed x f)).map fun b => ((f,b),realize x f b)
  else []

def Admissible (x : Input) := Scope x ∧ (Nonagent x ∨ Agent x)
def Derives (x : Input) (t : Trace) (o : Output) :=
  Scope x ∧ Fits x t.1 t.2 ∧ Readout x t.1 t.2 o

theorem chosen (x : Input) (f : Affix) (b : Bool) (h : Fits x f b) : choose x = f := by
  rcases h with ⟨a,rfl,_⟩|⟨a,rfl⟩
  · simp [choose,a.1]
  · simp [choose,a.1]

-- connects: Panini.Certified.Coordination | Panini.Certified.AccentBases | complete | Only attached and compatible nonfinite pairs reach the lexical suṭ alternatives, and each trace records a spelling and its single-accent vowel tier.
-- connects: Panini.Certified.AccentBases | Panini.Certified.FinalAccent | complete | Both optional bird spellings and both mandatory ap compounds feed the resolved primary accent on the same shared derivation.
theorem complete (x : Input) (t : Trace) (o : Output) :
    (t,o) ∈ run x ↔ Derives x t o := by
  rcases t with ⟨f,b⟩
  unfold run
  split
  · rename_i ok
    have h := (ready_iff x).mp ok
    simp only [List.mem_map,List.mem_filter,branches,Prod.mk.injEq]
    constructor
    · rintro ⟨u,⟨_,g⟩,⟨rfl,rfl⟩,rfl⟩
      exact ⟨h,g,(readout_iff _ _ _ _ h).mp rfl⟩
    · rintro ⟨_,g,k⟩
      have e : choose x = f := chosen _ _ _ g
      rw [e]
      exact ⟨b,⟨by cases b <;> decide,g⟩,⟨rfl,rfl⟩,(readout_iff _ _ _ _ h).mpr k⟩
  · rename_i no
    have h := mt (ready_iff x).mpr no
    simp [Derives,h]

theorem progress (x : Input) : Admissible x ↔ ∃ t o, Derives x t o := by
  constructor
  · rintro ⟨h,a⟩
    have g : Fits x (choose x) true := by
      rcases a with m|m
      · exact .inl ⟨m,by simp [choose,m.1],rfl⟩
      · exact .inr ⟨m,by simp [choose,m.1]⟩
    exact ⟨(choose x,true),_,h,g,(readout_iff _ _ _ _ h).mp rfl⟩
  · rintro ⟨t,o,h,g,_⟩
    exact ⟨h,g.imp (·.1) (·.1)⟩

def grammar : Pass Input Trace Output := ⟨Admissible,Derives,run,complete,progress⟩

/-- No fuel. The only unbounded data traversed by the checks are the
finite link and occurrence lists. Each accepted reading has a concrete
augmented witness and precisely the bird reading has another witness. -/
theorem census (x : Input) (h : Admissible x) :
    run x = [((choose x,true),realize x (choose x) true)] ++
      (if x.role = .agent then [((choose x,false),realize x (choose x) false)] else []) := by
  rw [run,if_pos ((ready_iff x).mpr h.1)]
  rcases h.2 with m|m
  · have yes := (branches x .ap true).mpr (.inl ⟨m,rfl,rfl⟩)
    have no : allowed x .ap false ≠ true := by simp [branches,Fits]
    simp [choose,m.1,List.filter_cons,yes,no]
  · have yes (b) := (branches x .ka b).mpr (.inr ⟨m,rfl⟩)
    simp [choose,m.1,List.filter_cons,yes]

theorem bound (x : Input) : (run x).length ≤ 2 := by
  unfold run
  split
  · rw [List.length_map]
    exact List.length_filter_le ..
  · decide

def chariot : Input :=
  {left := .apa,first := 4,root := 7,related := [5,7],role := .object,
   naming := true,sense := .chariotPart,scale := 2,start := 1,duration := 6,
   next := 10,radical := .high,ending := .low}

def waste : Input := {chariot with left := .ava,sense := .wasteSite}

def bird : Input :=
  {chariot with
   left := .vi,sense := .bird,role := .agent,naming := false,
   radical := .low,ending := .high}

def four (w : String) : Output :=
  ⟨w,[.low,.low,.high,.low],[('a',.anudatta),('a',.anudatta),('a',.anudatta),('a',.udatta)]⟩

def three (w : String) : Output :=
  ⟨w,[.low,.low,.high],[('i',.anudatta),('i',.anudatta),('a',.udatta)]⟩

theorem examples :
    grammar.outputs chariot = [four "apaskara"] ∧
    grammar.outputs waste = [four "avaskara"] ∧
    grammar.outputs {waste with sense := .waste} = [four "avaskara"] ∧
    grammar.outputs bird = [three "viṣkira",three "vikira"] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    run {chariot with use := .exclusion} = [] ∧
    run {chariot with related := [5]} = [] ∧
    run {chariot with finite := [7]} = [] ∧
    run {chariot with next := 11} = [] ∧
    run {chariot with sense := .waste} = [] ∧
    run {chariot with naming := false} = [] ∧
    run {waste with role := .locus} = [] ∧
    run {bird with role := .object,naming := true} = [] ∧
    run {bird with sense := .other} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem rejects_preservation :
    {four "apaskara" with tier := [('a',.anudatta),('a',.anudatta),
                                   ('a',.udatta),('a',.anudatta)]} ∉ grammar.outputs chariot := by
  rw [examples.1]
  decide

end Panini.Whole.LexPitch
