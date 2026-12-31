import Panini.Whole.AbstractName
import Panini.Whole.HeartWord
import Panini.Whole.Lyap
import Panini.Whole.Nominal
import Panini.Grammar.Phonemes
import Panini.Certified.Coordination
import Panini.Certified.VrddhiBases

/-!
# Two possible sites in a negative abstract noun

Take the joined tatpuruṣa of nañ with one of four lexical heads. The
two original case slots and semantic link are checked separately from
the genitive in the later bhāva paraphrase and from the final ending.
Internal sup loss and the lexical senses are supplied. Use the ordinary
particle reading, outside the special negatives of 6.3.75 ff.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.6.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.73.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.74.htm

Only the tva and ṣyañ streams of the neuter abstract are requested.
Bālamanoramā on 5.1.119 distinguishes feminine tal. Nyāsa on 5.1.121
preserves the ordinary pair. At 5.1.124 the list includes **anīśvara**
and **akṣetrajña**, but only the positive kuśala and nipuṇa. The latter
do not license ṣyañ on the whole negative. Nyāsa on 7.3.30 explains
the aṇ examples for these two under a different relation, tasya idam.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.119.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.121.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.124.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.30.htm

Follow the Puṣpā Kāśikā on 7.3.30, including the conjunct jñy in
both akṣaitrajñyam and ākṣaitrajñyam. Sanskrit Documents prints an
extra vowel in the latter example. The same passage gives anaiśvaryam
and ānaiśvaryam. The tva forms and other case cells are predictions.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm

AbstractName stops before spelling. DenialTone takes a derivative
inside the negative. Here the negative itself supplies the later
affix's base. No adjective-first abstract followed by nañ, bahuvrīhi,
karman, other suffixes, accent or external sandhi. The technical
marker/exponent pair for ṣyañ is the one used by HeartWord.
-/

namespace Panini.Whole.HalfGrade
open Certified Batch Grammar
open ComparisonSense (Abstract Both Allowed OpenPair)
open VrddhiBases (Member Word Answer Text Reads render)

inductive Head where
  | lord | knower | skilled | expert
  deriving DecidableEq

def key : Head → String
  | .lord => "īśvara"
  | .knower => "kṣetrajña"
  | .skilled => "kuśala"
  | .expert => "nipuṇa"

def right : Head → Member
  | .lord => ⟨[],.ii,"Svara".data⟩
  | .knower => ⟨['k','z'],.e,"trajYa".data⟩
  | .skilled => ⟨['k'],.u,"Sala".data⟩
  | .expert => ⟨['n'],.i,"puRa".data⟩

structure Input where
  first : Coordination.Word
  second : Nat
  head : Head
  slot : Option B023.Vibhakti
  edges : List (Nat × Nat)
  role : B101.Case := .gen
  sense : ComparisonSense.Interpretation := .ground
  cas : B063.Case := .nom
  count : Nat := 1

def pair (x : Input) : Coordination.Pair :=
  ⟨x.first,⟨x.second,key x.head,x.slot⟩,x.edges⟩

def join (x : Input) :=
  Coordination.negateStep ⟨pair x,.join .tatpurusa (pair x).ids⟩

def seam (h : Head) := Lyap.attach .negative (key h)
def host (h : Head) := (seam h).1 ++ (seam h).2

/-- Nuṭ augments the **right** member. For VrddhiBases the lexical
right key must remain intact. Move the boundary of the sound lists
past just the augment. An initial n in nipuṇa belongs to the key. -/
def left (h : Head) : Member :=
  ⟨[],.a,if (seam h).2 == "n" ++ key h then ['n'] else []⟩

-- connects: Panini.Whole.Lyap | Panini.Grammar.Phonemes | regroup | Recover the same whole from the negative junction and the two first-vowel windows, retaining the lexical right member.
theorem regroup (h : Head) :
    Lyap.Attached .negative (key h) (seam h) ∧
    Phonemes.slpToIAST? (String.mk (Word (left h) ++ Word (right h))) = some (host h) ∧
    ((left h).rest = ['n'] ↔ h = .lord) := by
  refine ⟨(Lyap.attached_iff ..).mp rfl,?_,?_⟩
  · cases h <;> rfl
  · cases h <;> decide

def Domain (x : Input) :=
  Coordination.Supported (pair x) ∧ x.first.key = "nañ" ∧
    x.role = .gen ∧ x.sense = .ground ∧ 0 < x.count

def Named (h : Head) := h = .lord ∨ h = .knower

def support (x : Input) : Abstract :=
  {word := host x.head, role := x.role, reading := x.sense,
   formation := .tatpurusa true, ending := some (key x.head)}

theorem blocked (x : Input) : ¬ Allowed (support x) := by
  change ¬ (B101.Formation.tatpurusa true = .tatpurusa true →
    host x.head ∈ ComparisonSense.exceptions)
  cases x.head <;> decide

theorem named_iff (x : Input) :
    ((support x).word = "anīśvara" ∨ (support x).word = "akṣetrajña" ∨
      (support x).word = "apiśuna") ↔ Named x.head := by
  change (host x.head = _ ∨ host x.head = _ ∨ host x.head = _) ↔ _
  have common : host x.head =
      (Phonemes.slpToIAST? (String.mk (Word (left x.head) ++ Word (right x.head)))).getD "" := by
    rw [(regroup x.head).2.1]
    rfl
  rw [common]
  unfold Named
  cases x.head <;> decide

/-- All four fail the ordinary negative screen. Only explicit listing
of the compound can rescue a special abstract here. -/
theorem special_iff (x : Input) (a : B101.Affix) :
    AbstractName.Special (support x) a ↔
      Both (support x) ∧ Named x.head ∧ a = .syan := by
  have ordinary : (support x).priestlyOffice = false := rfl
  simp [AbstractName.Special,AbstractName.Alongside,AbstractName.Strong,
    AbstractName.Wins,AbstractName.Shape,ComparisonSense.officeSpec,
    ComparisonSense.colorSpec,ComparisonSense.ikLightSpec,ComparisonSense.traitSpec,
    ComparisonSense.officiantSpec,ComparisonSense.Scope,ComparisonSense.Ground,
    blocked,ordinary,named_iff]

inductive Suffix where
  | tva | syan
  deriving DecidableEq

def affix : Suffix → B101.Affix
  | .tva => .tva
  | .syan => .syan

def grants (x : Input) :=
  if join x && x.sense == .ground && 0 < x.count then
    [Suffix.tva,.syan].filter fun a =>
      (AbstractName.abstractNames (support x)).contains (.ordinary (affix a))
  else []

def Award (x : Input) (a : Suffix) :=
  Domain x ∧ (a = .tva ∨ Named x.head)

-- connects: Panini.Certified.Coordination | Panini.Whole.AbstractName | grants_iff | Only the joined negative can enter the abstract competition. Ordinary tva survives beside a marked winner on exactly two heads.
theorem grants_iff (x : Input) (a : Suffix) :
    a ∈ grants x ↔ Award x a := by
  have openPair : OpenPair (support x) := by
    unfold OpenPair
    change host x.head ≠ _ ∧ host x.head ≠ _ ∧ host x.head ≠ _ ∧ host x.head ≠ _
    cases x.head <;> decide
  have office : (support x).priestlyOffice = false := rfl
  have ok : AbstractName.Within (support x) := ⟨openPair,.inl office⟩
  have joined : join x = true ↔ Coordination.Supported (pair x) ∧ x.first.key = "nañ" := by
    rw [join,Coordination.exactNegative.iff_spec]
    simp [Coordination.negativeSpec,Coordination.Choice,pair]
  have both : Both (support x) ↔
      x.role = .gen ∧ (x.sense = .ground ∨ x.sense = .activity) := Iff.rfl
  by_cases g : x.sense = .ground
  · cases a <;>
      simp [grants,List.mem_ite_nil_right,joined,g,AbstractName.names_iff,
        AbstractName.AbstractName,AbstractName.Continued,ok,office,openPair,special_iff,
        both,affix,Award,Domain,and_assoc,and_left_comm,and_comm]
  · simp [grants,g,Award,Domain]

/-! Test the two-target special before falling back to the ordinary
first-vowel rule. That ordinary proposal really succeeds on ṣyañ. -/

def marker : Suffix → VrddhiBases.Affix
  | .tva => ⟨.taddhita,[],"tva"⟩
  | .syan => HeartWord.suffix .syan

def audible : Suffix → VerbAlternation.Suffix
  | .tva => {cls := .taddhita,text := "tva".data,marks := []}
  | .syan => HeartWord.visible .syan

abbrev Sites := Bool × Bool

def proposal (h : Head) (p : Sites) : Answer :=
  ⟨p.1,p.2,render p.1 (left h),render p.2 (right h)⟩

def query (h : Head) (a : Suffix) (p : Sites) : VrddhiBases.Query :=
  ⟨left h,right h,marker a,[.negative],proposal h p⟩

def ordinary (h : Head) (a : Suffix) : VerbAlternation.Site :=
  {left := [],trial := 'a',right := (left h).rest ++ Word (right h),a := audible a,
   out := render true (left h) ++ Word (right h)}

theorem ordinary_iff (h : Head) (a : Suffix) :
    VerbAlternation.initialRun (ordinary h a) = true ↔ a = .syan := by
  rw [VerbAlternation.exactInitial.iff_spec,VerbAlternation.Initial,
    ← VerbAlternation.marked_iff,VerbAlternation.First,← VerbAlternation.raiseSite_iff]
  cases a <;> cases h <;> decide

theorem priority_iff (h : Head) (a : Suffix) (p : Sites) :
    VrddhiBases.negativeRun (query h a p) = true ↔ a = .syan ∧ p.2 = true := by
  have starred : VrddhiBases.Marked (marker a) ↔ a = .syan := by
    rw [← VrddhiBases.marked_iff]
    cases a <;> decide
  have entry : VrddhiBases.name (right h) = "Suci" ∨ VrddhiBases.name (right h) = "ISvara" ∨
      VrddhiBases.name (right h) = "kzetrajYa" ∨ VrddhiBases.name (right h) = "kuSala" ∨
      VrddhiBases.name (right h) = "nipuRa" := by cases h <;> decide
  have target (b : Bool) :
      VrddhiBases.Target (query h a p) b true ↔ p = (b,true) := by
    rw [← VrddhiBases.form_iff]
    constructor
    · intro e
      exact Prod.ext (congrArg Answer.first e) (congrArg Answer.second e)
    · intro e
      subst p
      rfl
  rw [VrddhiBases.exactNegative.iff_spec,VrddhiBases.Negative,target,target]
  have alternatives : (p = (false,true) ∨ p = (true,true)) ↔ p.2 = true := by
    rcases p with ⟨b,c⟩
    cases b <;> cases c <;> decide
  simp [query,entry,starred,alternatives]

def placements (h : Head) (a : Suffix) : List Sites :=
  let high := [(false,true),(true,true)].filter fun p => VrddhiBases.negativeRun (query h a p)
  if high.isEmpty then [(VerbAlternation.initialRun (ordinary h a),false)] else high

def Placed (a : Suffix) (p : Sites) :=
  (a = .tva ∧ p = (false,false)) ∨ (a = .syan ∧ p.2 = true)

-- connects: Panini.Certified.VrddhiBases | Panini.Certified.VerbAlternation | placement_iff | The two-target prescription displaces the otherwise live first-only grade. With tva neither site is raised.
theorem placement_iff (h : Head) (a : Suffix) (p : Sites) :
    p ∈ placements h a ↔ Placed a p := by
  have test (u : Sites) : VrddhiBases.negativeRun (query h a u) =
      decide (a = .syan ∧ u.2 = true) := Bool.eq_iff_iff.mpr (by simp [priority_iff])
  have normal : VerbAlternation.initialRun (ordinary h a) = decide (a = .syan) :=
    Bool.eq_iff_iff.mpr (by simp [ordinary_iff])
  simp only [placements,test,normal]
  rcases p with ⟨l,r⟩
  unfold Placed
  cases a <;> cases l <;> cases r <;> decide

theorem overgeneration (h : Head) :
    VerbAlternation.initialRun (ordinary h .syan) = true ∧
    (true,false) ∉ placements h .syan ∧
    ((false,true) ∈ placements h .syan ∧ (true,true) ∈ placements h .syan) := by
  simp [ordinary_iff,placement_iff,Placed]

/-! The two affixes also differ in the fate of the final a. -/

def sounds (cs : Text) : List Sound :=
  ((Phonemes.readSLP? (String.mk cs)).getD []).map B163.Phone.base

def material (h : Head) (p : Sites) :=
  (proposal h p).left ++ (proposal h p).right

def edge (a : Suffix) (cs : Text) : Bases.Edge :=
  let after : Bases.Suffix := match a with
    | .tva => {family := .afterSupThroughKap "tva",onset := .t}
    | .syan => {family := .afterSupThroughKap "ṣyañ",onset := .y,markers := [.«ṣ»,.«ñ»]}
  ⟨sounds cs,some after,.bha⟩

def junction (a : Suffix) (cs : Text) : StemEndings.Junction :=
  ⟨Bases.classify Bases.bha (edge a cs),cs.dropLast,cs.getLast?.getD ' ',
   {exposed := (audible a).text},cs.dropLast⟩

theorem bha_iff (a : Suffix) (cs : Text) :
    Bases.classify Bases.bha (edge a cs) = true ↔ a = .syan := by
  rw [Bases.exactBha.iff_spec]
  cases a <;> simp [Bases.bhaSpec,edge,Bases.normal]
  decide

-- connects: Panini.Certified.Bases | Panini.Certified.StemEndings | loss_iff | A y-initial residue gives bha where tva does not. Final a survives exactly before tva on every grade proposal.
theorem loss_iff (h : Head) (a : Suffix) (p : Sites) :
    StemEndings.elideAI (junction a (material h p)) = true ↔ a = .syan := by
  have last : (material h p).getLast? = some 'a' := by
    rcases p with ⟨l,r⟩
    cases h <;> cases l <;> cases r <;> rfl
  rw [StemEndings.exactAI.iff_spec]
  simp [junction,last,bha_iff]

def spelling (h : Head) (a : Suffix) (p : Sites) : String :=
  let cs := material h p
  let j := junction a cs
  String.mk ((if StemEndings.elideAI j then j.out else cs) ++ (audible a).text)

def base (h : Head) (a : Suffix) (p : Sites) :=
  (Phonemes.slpToIAST? (spelling h a p)).getD ""

def expected (a : Suffix) (cs : Text) : String :=
  match a with
  | .tva => String.mk (cs ++ "tva".data)
  | .syan => String.mk (cs.dropLast ++ "ya".data)

def Written (h : Head) (a : Suffix) (p : Sites) (s : String) :=
  ∃ l r, Reads p.1 (left h) l ∧ Reads p.2 (right h) r ∧
    expected a (l ++ r) ∈ Phonemes.iastToSLP s

private theorem readable (h : Head) (a : Suffix) (p : Sites) :
    (Phonemes.slpToIAST? (spelling h a p)).isSome = true := by
  rcases p with ⟨l,r⟩
  cases h <;> cases a <;> cases l <;> cases r <;> rfl

theorem written_iff (h : Head) (a : Suffix) (p : Sites) (s : String) :
    Written h a p s ↔ base h a p = s := by
  have eq : spelling h a p = expected a (material h p) := by
    simp only [spelling,loss_iff]
    cases a <;> rfl
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (readable h a p)
  have actual : Phonemes.slpToIAST? (expected a (material h p)) = some (base h a p) := by
    rw [← eq,base,hw]
    rfl
  simp only [Written,← VrddhiBases.render_iff,Phonemes.conversions_agree]
  constructor
  · rintro ⟨_,_,rfl,rfl,e⟩
    exact Option.some.inj (actual.symm.trans e)
  · rintro rfl
    exact ⟨_,_,rfl,rfl,actual⟩

private theorem parses (h : Head) (a : Suffix) (p : Sites) :
    ∃ b, Nominal.BaseOf (base h a p) b := by
  have ok : (Integration.Retroflex.base? (base h a p)).isSome = true := by
    rcases p with ⟨l,r⟩
    cases h <;> cases a <;> cases l <;> cases r <;> rfl
  simpa only [Option.isSome_iff_exists,Nominal.parse_iff] using ok

/-! Every surviving analysis goes through the short-a nominal pass. -/

abbrev Step := Suffix × Sites

def prepare (x : Input) : List (Step × Nominal.Request) :=
  (grants x).flatMap fun a => (placements x.head a).map fun p =>
    ((a,p),⟨base x.head a p,.neuter,x.cas,x.count⟩)

def Sends (x : Input) (t : Step) (n : Nominal.Request) :=
  Award x t.1 ∧ Placed t.1 t.2 ∧ ∃ s, Written x.head t.1 t.2 s ∧
    n = ⟨s,.neuter,x.cas,x.count⟩

theorem prepare_iff (x : Input) (t : Step) (n : Nominal.Request) :
    (t,n) ∈ prepare x ↔ Sends x t n := by
  rcases t with ⟨a,p⟩
  simp only [prepare,List.mem_flatMap,List.mem_map,Prod.mk.injEq,grants_iff,
    placement_iff,Sends,written_iff]
  constructor
  · rintro ⟨_,h,_,k,⟨rfl,rfl⟩,rfl⟩
    exact ⟨h,k,_,rfl,rfl⟩
  · rintro ⟨h,k,_,rfl,rfl⟩
    exact ⟨a,h,p,k,⟨rfl,rfl⟩,rfl⟩

def formation : Pass Input Step Nominal.Request where
  accepts := Domain
  allows := Sends
  run := prepare
  checked := prepare_iff
  progress x := by
    constructor
    · intro d
      exact ⟨(.tva,false,false),_,⟨d,.inl rfl⟩,.inl ⟨rfl,rfl⟩,_,
        (written_iff ..).mpr rfl,rfl⟩
    · rintro ⟨_,_,⟨d,_⟩,_⟩
      exact d

theorem safe : formation.Feeds (Nominal.grammar false) := by
  intro x t n h
  obtain ⟨⟨d,_⟩,_,s,w,rfl⟩ := (show Sends x t n from h)
  rw [written_iff] at w
  subst s
  exact ⟨parses ..,d.2.2.2.2⟩

def grammar := formation.chain (Nominal.grammar false) safe

abbrev History := Step × Nominal.Request × Nominal.History

-- connects: Panini.Whole.AbstractName | Panini.Certified.VrddhiBases | sound_complete | The lexical exception for a negative compound yields a marked suffix that rules out raising just the first vowel.
-- connects: Panini.Certified.VrddhiBases | Panini.Whole.Nominal | sound_complete | The exact raised members and the surviving exponent feed the fresh case and number through pause.
theorem sound_complete (x : Input) (h : History) (w : String) :
    (h,w) ∈ grammar.run x ↔ Sends x h.1 h.2.1 ∧ Nominal.Licenses h.2.1 h.2.2 w :=
  grammar.checked x h w

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem readback (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ t n k, Sends x t n ∧ Nominal.Numbered x.count k ∧
      (x.cas,k) ∈ Paradigm.analyze n.stem .neuter w := by
  rw [grammar.realizes]
  change (∃ h : History, Sends x h.1 h.2.1 ∧ Nominal.Licenses h.2.1 h.2.2 w) ↔ _
  constructor
  · rintro ⟨⟨t,n,d⟩,s,h⟩
    obtain ⟨k,hk,e⟩ := (Nominal.inverse n w).mp ⟨d,h⟩
    refine ⟨t,n,k,s,?_⟩
    obtain ⟨_,_,_,_,rfl⟩ := s
    exact ⟨hk,e⟩
  · rintro ⟨t,n,k,s,hk,e⟩
    have entered : ∃ d, Nominal.Licenses n d w := by
      apply (Nominal.inverse n w).mpr
      obtain ⟨_,_,_,_,rfl⟩ := s
      exact ⟨k,hk,e⟩
    obtain ⟨d,h⟩ := entered
    exact ⟨(t,n,d),s,h⟩

private theorem short (x : Input) : (prepare x).length ≤ 3 := by
  have sub : grants x = [] ∨ grants x = [.tva] ∨
      grants x = [.syan] ∨ grants x = [.tva,.syan] := by
    unfold grants
    split
    · simp only [List.filter_cons,List.filter_nil]
      split <;> split <;> simp
    · simp
  have one : (placements x.head .tva).length = 1 := by cases x.head <;> rfl
  have two : (placements x.head .syan).length = 2 := by cases x.head <;> rfl
  unfold prepare
  rcases sub with e|e|e|e <;> simp [e,one,two]

/-- A fixed pipeline over two candidate suffixes, two special grade
targets per suffix and the structural nominal parser. Only ablative
singular can double the three admissible histories at pause. -/
theorem bounded (x : Input) : (grammar.outputs x).length ≤ 6 := by
  have limit (ns : List Nominal.Request) (ok : ∀ n ∈ ns, Nominal.Domain n) :
      (ns.flatMap (Nominal.grammar false).outputs).length ≤ ns.length * 2 := by
    induction ns with
    | nil => simp
    | cons n ns ih =>
      have dom := ok n (by simp)
      obtain ⟨_,_,⟨b,k,h,hk,_,_⟩⟩ := (Nominal.attachment.progress n).mp dom
      have small : ((Nominal.grammar false).outputs n).length ≤ 2 := by
        rw [Pass.outputs,List.length_map,Nominal.multiplicity false n b k h hk]
        split <;> decide
      have rest := ih (fun m hm => ok m (List.mem_cons_of_mem _ hm))
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have ok (n : Nominal.Request) (h : n ∈ formation.outputs x) : Nominal.Domain n := by
    obtain ⟨t,k⟩ := (formation.realizes x n).mp h
    exact safe x t n k
  rw [grammar,Pass.outputs_chain]
  refine Nat.le_trans (limit _ ok) ?_
  change ((prepare x).map Prod.snd).length * 2 ≤ 6
  rw [List.length_map]
  exact Nat.mul_le_mul_right 2 (short x)

def sample (h : Head) : Input :=
  {first := ⟨1,"nañ",some .nom⟩,second := 2,head := h,slot := some .nom,edges := [(2,1)]}

/-- The last two members of each list are the attested pairs. -/
theorem nominatives :
    grammar.outputs (sample .lord) = ["anīśvaratvam","anaiśvaryam","ānaiśvaryam"] ∧
    grammar.outputs (sample .knower) = ["akṣetrajñatvam","akṣaitrajñyam","ākṣaitrajñyam"] := by
  exact ⟨rfl,rfl⟩

theorem controls :
    grammar.outputs (sample .skilled) = ["akuśalatvam"] ∧
    grammar.outputs (sample .expert) = ["anipuṇatvam"] ∧
    grammar.outputs {sample .lord with role := .loc} = [] ∧
    grammar.outputs {sample .knower with edges := []} = [] ∧
    grammar.outputs {sample .lord with first.key := "na"} = [] ∧
    grammar.outputs {sample .knower with sense := .activity} = [] ∧
    grammar.outputs {sample .lord with count := 0} = [] ∧
    grammar.outputs {sample .lord with cas := .abl} =
      ["anīśvaratvāt","anīśvaratvād","anaiśvaryāt","anaiśvaryād","ānaiśvaryāt","ānaiśvaryād"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.HalfGrade
