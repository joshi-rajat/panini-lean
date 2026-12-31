import Panini.Whole.Pass
import Panini.Whole.StackForced
import Panini.Certified.ActionNouns
import Panini.Certified.Coordination
import Panini.Certified.VerbAlternation
import Panini.Certified.FinalAccent
import Panini.Derivation.ActionAlternatives

/-!
# Action nouns of recitation and sounding with one proposed preverb

The vīṇā is the instrument associated with a sounding event. The noun
here denotes the action.
We compare ap with ghañ only, for gad, paṭh and kvaṇ with ni, pra,
ati or upa. This extends the unaccented examples in ActionAlternatives
to include upa with kvaṇ, resolves the particle designation
and the instrument link by occurrence, and follows the actual graded
member into the tatpuruṣa and its competing primary pitch proposals.

Inputs give normalized root identity, adjacent particle, its semantic
frame and related events, finiteness facts, instrument edges and kinds,
and the two isolated right-member pitches per affix. A root here is
also the event node of the derivative. All facts at this boundary
are exhaustive. We assume the ordinary masculine action reading with
no additional special lexical or accent grounds, sound changes at the
outer junction, stacked preverbs, inflection or dependent recitation.
Output is IAST with separate primary pitch tiers in vowel order. Absence
rejects only this gati compound analysis, even if a free particle or
another kṛt formation could be licensed.

Kāśikā on bhāva and optional ap, with Nyāsa on the extra preverbs
in the vīṇā context. Additional combinations are applications of
these conditions, without a claim of lexical attestation.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.64.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.65.htm
Kāśikā on karmapravacanīya ati and the particle compound
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.94.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.18.htm
Kāśikā on penultimate a and on final pitch superseding preservation
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.139.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.144.htm
-/

namespace Panini.Whole.InstrumentName
open Batch Certified
open Derivation.Nominalizer (Suffix)
open FinalAccent (Pitch)

inductive Root where
  | gad | path | kvan
  deriving DecidableEq

def Root.key : Root → String
  | .gad => "gad" | .path => "paṭh" | .kvan => "kvaṇ"

inductive Particle where
  | ni | pra | ati | upa
  deriving DecidableEq

def Particle.key : Particle → String
  | .ni => "ni" | .pra => "pra" | .ati => "ati" | .upa => "upa"

def Particle.entry : Particle → ActionNouns.Preverb
  | .ni => .ni | .pra => .pra | .ati => .ati | .upa => .upa

structure Input where
  root : Root
  left : Particle
  first : Nat
  event : Nat
  related : List Nat
  frame : B017.Frame := .other
  reference : Certified.Particles.Reference := .nonSubstantial
  finite : List Nat := []
  meaning : ActionNouns.Meaning := .action
  instruments : List (Nat × Nat) := []
  lutes : List Nat := []
  lexical : Suffix → Pitch × Pitch := fun _ => (.high,.low)

def action (x : Input) : Certified.Particles.Action := ⟨x.event,.other x.root.key,false⟩
def token (x : Input) : Stack.Token := ⟨x.left.key,x.frame,x.reference,x.related⟩
def verbal (x : Input) := Stack.bit (action x) true (token x)

def Domain (x : Input) :=
  Stack.Prefix (action x) true (token x) ∧ x.meaning = .action ∧
    x.first ≠ x.event ∧ x.first ∉ x.finite ∧ x.event ∉ x.finite

def Vina (x : Input) := ∃ i, (x.event,i) ∈ x.instruments ∧ i ∈ x.lutes

def Choices (x : Input) (s : Suffix) :=
  s = .ghan ∨ x.left = .ni ∨ (x.root = .kvan ∧ Vina x)

def vina (x : Input) :=
  x.instruments.any fun e => e.1 == x.event && x.lutes.contains e.2

theorem vina_iff (x : Input) : vina x = true ↔ Vina x := by
  simp only [vina,List.any_eq_true,Prod.exists,Bool.and_eq_true,beq_iff_eq,
    List.contains_iff_mem,Vina]
  exact ⟨by rintro ⟨_,i,h,rfl,k⟩; exact ⟨i,h,k⟩,
    fun ⟨i,h,k⟩ => ⟨_,i,h,rfl,k⟩⟩

def ask (x : Input) (a : ActionNouns.Affix) : ActionNouns.Query :=
  let ps := [x.left.entry]
  ⟨{key := x.root.key,sounds := x.root.key,preverbs := ps,meaning := x.meaning,
    facts := if vina x then [.lute] else []},⟨ps,x.root.key,a⟩⟩

def short (x : Input) :=
  ActionNouns.select ActionNouns.utteranceTest [.ap,.ghan] (ask x .ap) ||
  ActionNouns.select ActionNouns.luteTest [.ap,.ghan] (ask x .ap)

theorem short_iff (x : Input) (h : x.meaning = .action) :
    short x = true ↔ x.left = .ni ∨ (x.root = .kvan ∧ Vina x) := by
  simp only [short,Bool.or_eq_true,ActionNouns.exactUtterance.iff_spec,
    ActionNouns.exactLute.iff_spec,ActionNouns.UtteranceReading,ActionNouns.LuteReading,
    ← ActionNouns.next_iff,← vina_iff]
  cases e : x.root <;> cases p : x.left <;>
    simp [ActionNouns.Ordinary,ActionNouns.Gives,ActionNouns.Result,ActionNouns.nextTo,
      ask,h,e,p,Root.key,Particle.entry,List.mem_ite_nil_right]

/-- Each short choice is an alternative to the same action grant.
One instrument associated twice cannot multiply the number of results. -/
def grant (x : Input) (s : Suffix) :=
  verbal x && ActionNouns.action (ask x .ghan) && (s == .ghan || short x)

theorem verbal_iff (x : Input) :
    verbal x = true ↔ Stack.Prefix (action x) true (token x) :=
  Stack.bit_iff _ _ _ (by simp [action])

theorem grant_iff (x : Input) (s : Suffix) :
    grant x s = true ↔ Stack.Prefix (action x) true (token x) ∧
      x.meaning = .action ∧ Choices x s := by
  have bh : ActionNouns.action (ask x .ghan) = true ↔ x.meaning = .action := by
    simp [ActionNouns.exactAction.iff_spec,ActionNouns.Event,ActionNouns.Gives,
      ActionNouns.Result,ask]
  simp only [grant,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bh,verbal_iff,and_assoc]
  by_cases h : x.meaning = .action
  · rw [short_iff x h,Choices]
  · simp [h]

/-! Transfer the actual marker analysis to the penultimate site.
The SLP1 W stands for a single ṭh, R for ṇ. -/

def onset : Root → List Char
  | .gad => ['g'] | .path => ['p'] | .kvan => ['k','v']

def coda : Root → Char
  | .gad => 'd' | .path => 'W' | .kvan => 'R'

def info (s : Suffix) : VerbAlternation.Suffix :=
  {cls := .ardha,text := s.visible,marks := if s.grade = .nyit then [.ny] else [.p]}

def site (r : Root) (s : Suffix) : VerbAlternation.Site :=
  {left := onset r,trial := 'a',right := [coda r],a := info s,
   out := onset r ++ ['A',coda r]}

-- connects: Panini.Derivation.Nominalizer | Panini.Certified.VerbAlternation | grade_iff | The lost ñ licenses length even though the audible suffixes coincide.
theorem grade_iff (r : Root) (s : Suffix) :
    VerbAlternation.penultRun (site r s) = true ↔ s = .ghan := by
  rw [VerbAlternation.exactPenult.iff_spec]
  simp only [VerbAlternation.Penult,VerbAlternation.Marked,site,info,
    (Derivation.Nominalizer.markers s).2.2.2]
  cases s <;> simp

def make (r : Root) (s : Suffix) :=
  let q := site r s
  let base := if VerbAlternation.penultRun q then q.out else q.left ++ q.trial :: q.right
  Derivation.ActionAlternatives.printSounds (base ++ q.a.text)

def RightMember (r : Root) (s : Suffix) :=
  let parts := match r with
    | .gad => ("g","d") | .path => ("p","ṭh") | .kvan => ("kv","ṇ")
  parts.1 ++ (if s = .ghan then "ā" else "a") ++ parts.2 ++ "a"

theorem member_eq (r : Root) (s : Suffix) : make r s = RightMember r s := by
  simp only [make,grade_iff,site,info,(Derivation.Nominalizer.markers s).2.2.1]
  cases r <;> cases s <;> rfl

def plan (x : Input) := Coordination.Plan.join .tatpurusa [x.first,x.event]

def pair (x : Input) (m : String) : Coordination.Particle :=
  {context := ⟨⟨⟨x.first,x.left.key,none⟩,⟨x.event,m,none⟩,
    x.related.map (x.first,·)⟩,x.finite⟩
   indeclinables := [],gati := if verbal x then [x.first] else [],pradi := B015.pradi
   karmapravacaniya := if Stack.designates (action x) true (token x) then [x.first] else []}

def chosen (x : Input) (s : Suffix) :=
  grant x s && Coordination.particleRun ⟨pair x (make x.root s),plan x⟩

-- connects: Panini.Whole.StackForced | Panini.Certified.Coordination | chosen_iff | Only the surviving particle analysis supplies gati on the two nonfinite occurrences.
-- connects: Panini.Certified.ActionNouns | Panini.Certified.Coordination | chosen_iff | The instrument and the particle must concern the event whose new derivative enters the join.
theorem chosen_iff (x : Input) (s : Suffix) :
    chosen x s = true ↔ Domain x ∧ Choices x s := by
  rw [chosen,Bool.and_eq_true,grant_iff,Coordination.exactParticles.iff_spec]
  constructor
  · rintro ⟨⟨v,b,c⟩,q⟩
    exact ⟨⟨v,b,q.1.1,q.1.2.2.1,q.1.2.2.2⟩,c⟩
  · rintro ⟨⟨v,b,d,h,k⟩,c⟩
    refine ⟨⟨v,b,c⟩,⟨d,.inl ?_,h,k⟩,.inr (.inl ?_),rfl⟩
    · exact List.mem_map.mpr ⟨x.event,v.1.2,rfl⟩
    · simp [pair,(verbal_iff x).mpr v]

structure Seed where
  input : Input
  suffix : Suffix
  member : String

def first (x : Input) : List (Suffix × Seed) :=
  ([Suffix.ap,.ghan].filter (chosen x)).map fun s => (s,⟨x,s,make x.root s⟩)

def Selected (x : Input) (s : Suffix) (z : Seed) :=
  Domain x ∧ Choices x s ∧ z = ⟨x,s,RightMember x.root s⟩

-- connects: Panini.Certified.ActionNouns | Panini.Certified.VerbAlternation | selected_iff | The vīṇā extension creates a new unlengthened member outside ni while the inherited long member survives.
theorem selected_iff (x : Input) (s : Suffix) (z : Seed) :
    (s,z) ∈ first x ↔ Selected x s z := by
  have all : s ∈ [Suffix.ap,.ghan] := by cases s <;> decide
  simp only [first,List.mem_map,List.mem_filter,Prod.mk.injEq,chosen_iff,member_eq]
  constructor
  · rintro ⟨_,⟨_,d,c⟩,rfl,rfl⟩
    exact ⟨d,c,rfl⟩
  · rintro ⟨d,c,rfl⟩
    exact ⟨s,⟨all,d,c⟩,rfl,rfl⟩

def start : Pass Input Suffix Seed where
  accepts := Domain
  allows := Selected
  run := first
  checked := selected_iff
  progress x := by
    exact ⟨fun d => ⟨.ghan,_,d,.inl rfl,rfl⟩,fun ⟨_,_,d,_,_⟩ => d⟩

/-! The pitch computation uses the surviving suffix and the whole
graded right member. The two vowels of ati and upa contribute two
low positions. The one vowel of ni and pra contributes just one. -/

def extra : Particle → Bool
  | .ni | .pra => false | .ati | .upa => true

def frame (z : Seed) : FinalAccent.Frame :=
  let x := z.input
  let tones := x.lexical z.suffix
  {left := ⟨x.left.key,{lexical := .high},if extra x.left then [{lexical := .low}] else []⟩
   right := ⟨z.member,{lexical := tones.1},[{lexical := tones.2}]⟩
   kind := .tatpurusa,whole := x.left.key ++ z.member,gati := verbal x
   rightAffix := some (if z.suffix = .ghan then .ghan else .ap)}

structure Surface where
  word : String
  preserved : List Pitch
  primary : List Pitch
  deriving DecidableEq

def voice (z : Seed) : Surface :=
  let f := frame z
  let prior := FinalAccent.score f .natural
  let last := FinalAccent.score f .rightLast
  let base := if FinalAccent.run .natural FinalAccent.derivative ⟨f,prior⟩ then prior else []
  let result := if FinalAccent.run .rightLast FinalAccent.eight ⟨f,last⟩ then last else base
  ⟨f.whole,base,result⟩

def leftTones : Particle → List Pitch
  | .ati | .upa => [.low,.low]
  | .ni | .pra => [.low]

def Profile (x : Input) (s : Suffix) (m : String) (w : Surface) :=
  w.word = x.left.key ++ m ∧
  w.preserved = leftTones x.left ++ [(x.lexical s).1,(x.lexical s).2] ∧
  w.primary = leftTones x.left ++ [.low,.high]

theorem priority (z : Seed) (h : Stack.Prefix (action z.input) true (token z.input)) :
    Profile z.input z.suffix z.member (voice z) := by
  let f := frame z
  have v : FinalAccent.Connected f := ⟨rfl,.inl ((verbal_iff _).mpr h)⟩
  have p : FinalAccent.run .natural FinalAccent.derivative
      ⟨f,FinalAccent.score f .natural⟩ = true :=
    (FinalAccent.exactDerivative.iff_spec _).mpr
      ⟨⟨v,_,rfl⟩,(FinalAccent.pattern_iff ..).mpr rfl⟩
  have k : FinalAccent.run .rightLast FinalAccent.eight
      ⟨f,FinalAccent.score f .rightLast⟩ = true := by
    apply (FinalAccent.exactEight.iff_spec _).mpr
    refine ⟨⟨v,?_⟩,(FinalAccent.pattern_iff ..).mpr rfl⟩
    cases e : z.suffix <;> simp [f,frame,e]
  unfold f at p k
  simp only [voice,p,k,if_true,Profile]
  refine ⟨rfl,?_,?_⟩ <;>
    cases e : z.input.left <;>
    simp [FinalAccent.score,FinalAccent.mute,FinalAccent.Member.all,frame,e,extra,leftTones]

def Ready (z : Seed) := Stack.Prefix (action z.input) true (token z.input)

def finish : Pass Seed Unit Surface where
  accepts := Ready
  allows z _ w := Ready z ∧ Profile z.input z.suffix z.member w
  run z := if verbal z.input then [((),voice z)] else []
  checked := by
    rintro z ⟨⟩ w
    rw [List.mem_ite_nil_right,verbal_iff]
    constructor
    · rintro ⟨h,p⟩
      obtain rfl := (Prod.mk.inj (List.mem_singleton.mp p)).2
      exact ⟨h,priority z h⟩
    · rintro ⟨h,p⟩
      have u := priority z h
      have e : w = voice z := by
        cases w
        generalize voice z = t at u ⊢
        cases t
        rw [Surface.mk.injEq]
        exact ⟨p.1.trans u.1.symm,p.2.1.trans u.2.1.symm,p.2.2.trans u.2.2.symm⟩
      exact ⟨h,by rw [e]; exact .head _⟩
  progress z := ⟨fun h => ⟨(),_,h,priority z h⟩,fun ⟨_,_,h,_⟩ => h⟩

theorem feeds : start.Feeds finish := by
  rintro x s z ⟨d,_,rfl⟩
  exact d.1

def whole := start.chain finish feeds

def Derives (x : Input) (w : Surface) :=
  Domain x ∧ ∃ s, Choices x s ∧ Profile x s (RightMember x.root s) w

-- connects: Panini.Certified.ActionNouns | Panini.Certified.FinalAccent | sound_complete | Both selected affix histories force final primary pitch on the formed gati compound.
-- connects: Panini.Certified.VerbAlternation | Panini.Certified.FinalAccent | sound_complete | The right member reaching pitch assignment contains the actual marker-conditioned length.
theorem sound_complete (x : Input) (w : Surface) :
    w ∈ whole.outputs x ↔ Derives x w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨s,z,_⟩,⟨d,c,e⟩,_,p⟩
    change z = ⟨x,s,RightMember x.root s⟩ at e
    subst z
    exact ⟨d,s,c,p⟩
  · rintro ⟨d,s,c,p⟩
    exact ⟨⟨s,⟨x,s,RightMember x.root s⟩,()⟩,⟨d,c,rfl⟩,d.1,p⟩

theorem progress (x : Input) :
    Domain x ↔ ∃ w, w ∈ whole.outputs x := by
  constructor
  · intro d
    let z : Seed := ⟨x,.ghan,RightMember x.root .ghan⟩
    exact ⟨voice z,(sound_complete ..).mpr ⟨d,.ghan,.inl rfl,priority z d.1⟩⟩
  · exact fun ⟨_,h⟩ => ((sound_complete ..).mp h).1

/-- Outside ni the unaccented short spelling alone recovers both
the sounding root and a vīṇā on this event, even amid unrelated links. -/
theorem short_recovers (x : Input) (h : x.left ≠ .ni) :
    (∃ w ∈ whole.outputs x, w.word = x.left.key ++ RightMember x.root .ap) ↔
      Domain x ∧ x.root = .kvan ∧ Vina x := by
  constructor
  · rintro ⟨w,k,e⟩
    obtain ⟨d,s,c,p⟩ := (sound_complete ..).mp k
    cases s with
    | ghan =>
      have n (a : Particle) (r : Root) :
          a.key ++ RightMember r .ghan ≠ a.key ++ RightMember r .ap := by
        cases a <;> cases r <;> decide
      exact ((n x.left x.root) (p.1.symm.trans e)).elim
    | ap =>
      unfold Choices at c
      exact ⟨d,(c.resolve_left (by decide)).resolve_left h⟩
  · rintro ⟨d,k⟩
    let z : Seed := ⟨x,.ap,RightMember x.root .ap⟩
    have p := priority z d.1
    exact ⟨voice z,(sound_complete ..).mpr ⟨d,.ap,.inr (.inr k),p⟩,p.1⟩

theorem continues {x : Input} {s : Suffix} {z : Seed} (h : (s,z) ∈ first x) :
    ∃ u w, ((s,z,u),w) ∈ whole.run x := start.continues finish feeds h

/-- Two acyclic passes, two candidates, no retry after rejection.
All scans of supplied evidence are bounded by their input lists. -/
theorem bound (x : Input) : (whole.outputs x).length ≤ 2 := by
  rw [whole,Pass.outputs_chain]
  have one : ∀ zs : List Seed, (zs.flatMap finish.outputs).length ≤ zs.length := by
    intro zs
    induction zs with
    | nil => simp
    | cons z zs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have h : (finish.outputs z).length ≤ 1 := by
        cases e : verbal z.input <;> simp [Pass.outputs,finish,e]
      omega
  apply Nat.le_trans (one _)
  simp only [Pass.outputs,start,first,List.length_map]
  exact List.length_filter_le _ _

private def sample : Input :=
  {root := .kvan,left := .upa,first := 4,event := 7,related := [7],
   instruments := [(9,1),(7,2)],lutes := [2]}

theorem examples :
    whole.outputs sample =
      [⟨"upakvaṇa",[.low,.low,.high,.low],[.low,.low,.low,.high]⟩,
       ⟨"upakvāṇa",[.low,.low,.high,.low],[.low,.low,.low,.high]⟩] ∧
    whole.outputs {sample with left := .ni,root := .path,lutes := []} =
      [⟨"nipaṭha",[.low,.high,.low],[.low,.low,.high]⟩,
       ⟨"nipāṭha",[.low,.high,.low],[.low,.low,.high]⟩] := by decide

theorem controls :
    (whole.outputs {sample with lutes := [1]}).map Surface.word = ["upakvāṇa"] ∧
    (whole.outputs {sample with root := .gad}).map Surface.word = ["upagāda"] ∧
    (whole.outputs {sample with left := .ati}).map Surface.word = ["atikvaṇa","atikvāṇa"] ∧
    whole.outputs {sample with left := .ati,frame := .performance false 1} = [] ∧
    whole.outputs {sample with related := [9]} = [] ∧
    whole.outputs {sample with finite := [7]} = [] ∧
    whole.outputs {sample with meaning := .participant .instrument true} = [] := by decide

end Panini.Whole.InstrumentName
