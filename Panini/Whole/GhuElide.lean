import Panini.Whole.AgentKrt
import Panini.Whole.MoodAugment
import Panini.Certified.PronounScope
import Panini.Certified.Mood
import Panini.Certified.ConsonantChoice
import Panini.Derivation.LingEndings
import Panini.Derivation.AffixClass

/-!
# How much of a blessing survives in the verb?

Ordinary, agentive parasmaipada, third person singular and dual. We
project 3.3.173 onto its liṅ branch. The wish and its prior attainment,
one counted actor, at most one associated pronoun and a bare root reading
are supplied. Active voice and the post-initial-adjustment sth of sthā
are assumed. No preverb, Vedic double designation, loṭ, middle, plural,
accent realization or external sandhi. We stop after cluster loss, before
final voicing and pause variants. The spellings retain final t.

GhuScope treats loṭ hi. AffixClass treats a Vedic first plural under
upa. Here MoodAugment's secondary body, internal suṭ, high yāsuṭ and
exclusive designation meet dāṇ, sthā, glai, mlai and yā. AgentKrt's lexical ā
preparation of glai and mlai now feeds a finite affix. On the same
ārdhadhātuka boundary the two s sounds escape 7.2.79 but their fate
depends on how far the personal ending extends past t.

* Kāśikā on the unfulfilled wish, exclusive class and insertion
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.173.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.116.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.107.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.79.htm
* Kāśikā, Nyāsa and Bālamanoramā. Compare dāṇ giving deyāt,
  obligatory stheyāt despite the cluster, gleyāt/glāyāt, mleyāt/mlāyāt
  and yāyāt. The dual extensions below are predictions for these roots.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.67.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.68.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.45.htm
* At 3.4.104 Tattvabodhinī reports a Manoramā account taking the s of
  yāsuṭ first before jhal in the singular, then rejects it because of
  the competing final cluster loss. We follow its conclusion and the
  Bālamanoramā text displayed here. In the singular remove suṭ s first,
  then yāsuṭ s, each at a final cluster. In the dual only yāsuṭ s goes
  before t. LingEndings.activeBlessing removes yāsuṭ s before suṭ s in
  the singular. The difference is in the history, with identical exponents.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.104.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.29.htm
-/

namespace Panini.Whole.GhuElide

open Batch Certified Grammar
open Derivation
open StemChanges (Text)

inductive Root where
  | give | stand | glai | mlai | go
  deriving DecidableEq

structure Input where
  root : Root
  sense : Mood.Sense
  good : Bool
  attained : Bool
  actor : Personal.Party
  associate : Option B018.Associate := none

inductive Count where | sg | du
  deriving DecidableEq

def slot : Count → Personal.Agreement
  | .sg => ⟨.prathama,.eka⟩
  | .du => ⟨.prathama,.dvi⟩

def wish (x : Input) :=
  Mood.run .direct Mood.blessing (Mood.two .ling .lot)
    {proposed := .ling,sense := x.sense,good := x.good,attained := x.attained}

def Wish (x : Input) := x.sense = .desire ∧ x.good = true ∧ x.attained = false

theorem wish_iff (x : Input) : wish x = true ↔ Wish x := by
  rw [wish,Mood.exactBenediction.iff_spec]
  simp [Mood.Benediction,Mood.Blessing,Mood.Verb,Wish]

def restrict : Option Personal.Agreement → Option Count
  | some ⟨.prathama,.eka⟩ => some .sg
  | some ⟨.prathama,.dvi⟩ => some .du
  | _ => none

theorem restrict_iff (a : Option Personal.Agreement) (n : Count) :
    restrict a = some n ↔ a = some (slot n) := by
  rcases a with _ | ⟨p,k⟩
  · cases n <;> decide
  · cases p <;> cases k <;> cases n <;> decide

def choose (x : Input) :=
  if wish x then restrict (Personal.controller x.actor x.associate) else none

def Licensed (x : Input) (n : Count) :=
  Wish x ∧ Agreement.CertifiedChoice x.actor x.associate .parasmai
    (Agreement.make .parasmai (slot n).person (slot n).number)

-- connects: Panini.Certified.Mood | Panini.Whole.Agreement | choose_iff | A wish for an unattained good and its own actor select the active liṅ coordinate.
theorem choose_iff (x : Input) (n : Count) : choose x = some n ↔ Licensed x n := by
  rw [Licensed,Agreement.controls]
  simp only [Agreement.make,eq_self_iff_true,and_true]
  change choose x = some n ↔ Wish x ∧ Personal.controller x.actor x.associate = some (slot n)
  rw [choose]
  split <;> rename_i h <;> simp [← wish_iff,h,restrict_iff]

def Domain (x : Input) :=
  Wish x ∧ B018.agree x.actor.id x.associate = .prathama ∧
    (x.actor.count = 1 ∨ x.actor.count = 2)

theorem domain_iff (x : Input) : Domain x ↔ ∃ n, Licensed x n := by
  have h : (∃ n, Licensed x n) ↔ Licensed x .sg ∨ Licensed x .du := by
    constructor
    · rintro ⟨n,a⟩
      cases n
      · exact .inl a
      · exact .inr a
    · exact fun a => a.elim (fun z => ⟨.sg,z⟩) (fun z => ⟨.du,z⟩)
  rw [h]
  simp [Domain,Licensed,Agreement.controls,Agreement.make,Personal.controller_iff,
    slot,Personal.CountFits,and_or_left,eq_comm]

structure Edge where
  root : Root
  cls : B063.Class
  aug : AgreementEndings.Augmented
  deriving DecidableEq

def body (n : Count) :=
  MoodAugment.changed .benediction (slot n) &&
    AgreementEndings.innerRun .insertS
      ⟨MoodAugment.cell .benediction (slot n),B062.sut (MoodAugment.base (slot n))⟩

theorem body_ok (n : Count) : body n = true := by
  rw [body,Bool.and_eq_true,MoodAugment.changed_iff,MoodAugment.secondary_iff,
    AgreementEndings.exactSut.iff_spec,MoodAugment.sut_iff]
  cases n <;> decide

def issue (r : Root) (n : Count) : List Edge :=
  if body n then
    (MoodAugment.insertions .benediction (slot n)).map
      (Edge.mk r (MoodAugment.classify .benediction (slot n)))
  else []

def raw (n : Count) : B062.Sounds :=
  [.y,.aa,.s,.s,.t] ++ if n = .sg then [] else [.aa,.m]

def expected (r : Root) (n : Count) : Edge := ⟨r,.ardhadhatuka,raw n,true,some .k⟩

-- connects: Panini.Whole.MoodAugment | Panini.Certified.AgreementEndings | issue_eq | The actual secondary t receives suṭ before yās arrives with the k treatment of the whole ending.
-- connects: Panini.Certified.Absolutives | Panini.Whole.MoodAugment | issue_eq | The benedictive override fixes the class at this very marked cell.
theorem issue_eq (r : Root) (n : Count) : issue r n = [expected r n] := by
  let a := slot n
  have cl : MoodAugment.classify .benediction a = .ardhadhatuka := by
    apply (MoodAugment.class_iff ..).mpr
    exact ⟨(Absolutives.exactSarva.iff_spec _).mp rfl,
      .inl ⟨(Absolutives.exactBenediction.iff_spec _).mp rfl,rfl⟩⟩
  have ins : MoodAugment.Inserted .benediction a (MoodAugment.marked .benediction a) := by
    rw [← MoodAugment.insertions_iff,MoodAugment.insertions_eq]
    exact List.mem_singleton.mpr rfl
  have k : MoodAugment.marked .benediction a = (raw n,true,some .k) := by
    rcases ins with ordinary | special
    · exact False.elim ((by decide : AgreementEndings.Mode.wish ≠ .ling) ordinary.1)
    · exact special.2.2.trans (by cases n <;> rfl)
  rw [issue,if_pos (body_ok n),MoodAugment.insertions_eq,cl,k]
  rfl

def launch (x : Input) := (choose x).toList.flatMap fun n =>
  (issue x.root n).map (fun e => (n,e))

theorem launch_iff (x : Input) (n : Count) (e : Edge) :
    (n,e) ∈ launch x ↔ Licensed x n ∧ e = expected x.root n := by
  simp only [launch,issue_eq,List.mem_flatMap,List.map_cons,List.map_nil,
    List.mem_singleton,Prod.mk.injEq,Option.mem_toList,Option.mem_def,choose_iff]
  constructor
  · rintro ⟨k,l,rfl,b⟩
    exact ⟨l,b⟩
  · exact fun h => ⟨n,h.1,rfl,h.2⟩

/-! The stem sees only this root, the affix with its effective marking
and the sounds actually present. Initial sth is two consonants. -/

def front : Root → Text
  | .give => ['d']
  | .stand => ['s','T']
  | .glai => AgentKrt.Root.glai.front
  | .mlai => AgentKrt.Root.mlai.front
  | .go => ['y']

def last : Root → Char
  | .glai => if AgentKrt.normalize .glai = .aa then 'A' else 'E'
  | .mlai => if AgentKrt.normalize .mlai = .aa then 'A' else 'E'
  | _ => 'A'

theorem prepared (r : Root) : last r = 'A' := by
  have ok (k : AgentKrt.Root) : LexicalChanges.lexA (AgentKrt.site k .aa) = true :=
    (LexicalChanges.exactFinalA.iff_spec _).mpr
      ((AgentKrt.normalization ..).mpr (AgentKrt.prepared k).symm)
  cases r <;> simp [last,AgentKrt.normalize,ok]

def affix (e : Edge) : StemChanges.Affix :=
  {tag := .ling, sounds := e.aug.1.map ItAugment.code,
   marks := match e.aug.2.2 with
     | some .k => ['k'] | some .ng => ['N'] | none => [],
   secondary := e.cls == .ardhadhatuka}

def contact (e : Edge) (v : Char) : StemChanges.LongSite :=
  {left := front e.root, last := last e.root, following := affix e,
   entry := if e.root = .stand then .stha else .other,
   ghu := Labels.ghu (if e.root = .give then .«dāṇ» else .other),
   out := front e.root ++ [v]}

def Fixed (r : Root) := r = .give ∨ r = .stand
def Variable (r : Root) := r = .glai ∨ r = .mlai

local instance (r : Root) : Decidable (Fixed r) := by unfold Fixed; infer_instance
local instance (r : Root) : Decidable (Variable r) := by unfold Variable; infer_instance

theorem direct (r : Root) (n : Count) (v : Char) :
    StemChanges.LongDomain (contact (expected r n) v) := by
  refine ⟨prepared r,rfl,.inl (by change 'k' ∈ ['k']; decide),?_⟩
  refine ⟨'y',((raw n).map ItAugment.code).tail,?_,.inr (.inr (by decide))⟩
  cases n <;> rfl

theorem group_iff (r : Root) (n : Count) (v : Char) :
    StemChanges.Group (contact (expected r n) v) ↔ Fixed r := by
  simp only [StemChanges.Group,contact,expected,PronounScope.exactGhu.iff_spec]
  cases r <;> simp [PronounScope.ghuRoots,Fixed]

theorem cluster_iff (r : Root) :
    StemChanges.Cluster (front r) ↔ r = .stand ∨ Variable r := by
  cases r <;> simp [StemChanges.Cluster,front,Variable,AgentKrt.Root.front,
    AgentKrt.Root.onset,and_assoc]
  all_goals simp [StemChanges.Hal,StemChanges.Jhal,StemChanges.nasals,StemChanges.stops]

-- connects: Panini.Certified.PronounScope | Panini.Certified.StemChanges | contenders | Both ī and e are proposed for giving and standing. Only other cluster roots can retain ā by the option.
-- connects: Panini.Whole.AgentKrt | Panini.Certified.StemChanges | contenders | The normalized ai of glai and mlai supplies the final ā presupposed by the optional change.
theorem contenders (r : Root) (n : Count) :
    (StemChanges.ghuI (contact (expected r n) 'I') = true ↔ Fixed r) ∧
    (StemChanges.ghuE (contact (expected r n) 'e') = true ↔ Fixed r) ∧
    (∀ v, StemChanges.otherE (contact (expected r n) v) = true ↔
      Variable r ∧ (v = 'e' ∨ v = 'A')) := by
  have tag (v) : (contact (expected r n) v).following.tag = .ling := rfl
  refine ⟨?_,?_,fun v => ?_⟩
  · rw [StemChanges.exactGhuI.iff_spec,StemChanges.GhuI,
      and_iff_right (direct ..),group_iff]
    exact and_iff_left rfl
  · rw [StemChanges.exactGhuE.iff_spec,StemChanges.GhuE,
      and_iff_right (direct ..),and_iff_right (tag 'e'),group_iff]
    exact and_iff_left rfl
  · rw [StemChanges.exactOtherE.iff_spec,StemChanges.OtherE,
      and_iff_right (direct ..),and_iff_right (tag v),group_iff]
    change (¬ Fixed r ∧ StemChanges.Cluster (front r) ∧
      (front r ++ [v] = front r ++ ['e'] ∨ front r ++ [v] = front r ++ ['A'])) ↔ _
    rw [cluster_iff]
    cases r <;> simp [Fixed,Variable]

def grades (e : Edge) : List Char :=
  if StemChanges.ghuE (contact e 'e') then ['e']
  else if StemChanges.ghuI (contact e 'I') then ['I']
  else if StemChanges.otherE (contact e 'e') && StemChanges.otherE (contact e 'A')
    then ['e',last e.root]
  else [last e.root]

def Allowed (r : Root) (v : Char) :=
  (Fixed r ∧ v = 'e') ∨ (Variable r ∧ (v = 'e' ∨ v = 'A')) ∨ (r = .go ∧ v = 'A')

theorem grade_iff (r : Root) (n : Count) (v : Char) :
    v ∈ grades (expected r n) ↔ Allowed r v := by
  obtain ⟨i,e,o⟩ := contenders r n
  simp only [grades,e,i,Bool.and_eq_true,o,prepared]
  cases r <;> simp [Allowed,Fixed,Variable]

theorem no_long_i (r : Root) (n : Count) : 'I' ∉ grades (expected r n) := by
  rw [grade_iff]
  simp [Allowed]

/-! The suffix keeps the two s positions distinct. At the second pass
an internal st before ā fails precisely the external-jhal test. -/

inductive Loss where | yasut | sut
  deriving DecidableEq

def cut (sym : Sound) (right : List Sound) :=
  ConsonantChoice.loseInitial
    {initial := .s,remaining := [sym],right := right,padaBoundary := right.isEmpty,
     out := sym :: right}

theorem cut_iff (sym : Sound) (right : List Sound) :
    cut sym right = true ↔ ¬ ConsonantChoice.Vowel sym ∧
      (right = [] ∨ ∃ x xs, right = x :: xs ∧ ConsonantChoice.Jhal x) := by
  rw [cut,ConsonantChoice.exactLoseInitial.iff_spec]
  simp [ConsonantChoice.LoseInitialSpec]

/-- The only post-t material is either empty or ām. The quantity-free
projection is used only to test the next sound. -/
def radical (t : Text) :=
  t.filterMap fun c => (Phonemes.readChar? c).map fun p => (Phonemes.to126 p).radical

def firstLoss : Text → List Loss × Text
  | 'y' :: 'A' :: 's' :: 's' :: 't' :: rest =>
    let after := radical rest
    if cut .t after then ([.sut],['y','A','s','t'] ++ rest)
    else if cut .s (.t :: after) then ([.yasut],['y','A','s','t'] ++ rest)
    else ([],['y','A','s','s','t'] ++ rest)
  | xs => ([],xs)

def revisit : List Loss × Text → List Loss × Text
  | ([who],'y' :: 'A' :: 's' :: 't' :: rest) =>
    let survivor := if who = .sut then Loss.yasut else .sut
    if cut .t (radical rest) then ([who,survivor],['y','A','t'] ++ rest)
    else ([who],['y','A','s','t'] ++ rest)
  | x => x

def close (xs : Text) := revisit (firstLoss xs)

def losses : Count → List Loss
  | .sg => [.sut,.yasut]
  | .du => [.yasut]

def residue : Count → Text
  | .sg => ['y','A','t']
  | .du => ['y','A','s','t','A','m']

theorem closure (n : Count) :
    close ((raw n).map ItAugment.code) = (losses n,residue n) := by
  have terminal : cut .t [] = true :=
    (cut_iff ..).mpr ⟨by unfold ConsonantChoice.Vowel; decide,.inl rfl⟩
  have internal : cut .s [.t,.a,.m] = true :=
    (cut_iff ..).mpr ⟨by unfold ConsonantChoice.Vowel; decide,
      .inr ⟨.t,[.a,.m],rfl,by unfold ConsonantChoice.Jhal; decide⟩⟩
  have held : ¬ cut .t [.a,.m] = true := by
    rw [cut_iff]
    simp [ConsonantChoice.Jhal]
  have a : radical ['A','m'] = [.a,.m] := by rfl
  cases n <;> simp [raw,ItAugment.code,close,firstLoss,revisit,losses,residue,a,terminal,held,internal,
    show radical [] = [] from rfl]

-- connects: Panini.Certified.ConsonantChoice | Panini.Derivation.LingEndings | agreement | The history with final suṭ loss first in the singular agrees in spelling with the existing pac comparison at both cells.
theorem agreement (n : Count) :
    (close ((raw n).map ItAugment.code)).2 =
      LingEndings.activeBlessing ((raw n).map ItAugment.code) := by
  rw [closure]
  obtain ⟨s,d,a,b⟩ := LingEndings.two_sites
  rw [s] at a
  rw [d] at b
  cases n
  · exact a.symm
  · exact b.symm

def exposed (e : Edge) : Text :=
  let u := (affix e).sounds
  let d : AugmentChoices.Deletion :=
    ⟨if (affix e).secondary then .ardha else .sarva,.ling,
     u.dropLast,u.getLast?.getD ' ',B168.deleteS u⟩
  if AugmentChoices.deleteRun d then d.out else u

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.ConsonantChoice | survival | Both s sounds reach the cluster test because the earlier nonfinal-s deletion requires the opposite class.
theorem survival (r : Root) (n : Count) :
    close (exposed (expected r n)) = (losses n,residue n) := by
  have no (l : Text) (c : Char) (out : Text) :
      ¬ AugmentChoices.deleteRun ⟨.ardha,.ling,l,c,out⟩ = true := by
    rw [AugmentChoices.exactDelete.iff_spec]
    simp [AugmentChoices.Delete]
  have h : exposed (expected r n) = (raw n).map ItAugment.code := by
    simp [exposed,affix,expected,no]
  rw [h,closure]

abbrev Trace := Count × Edge × Char × List Loss

def finish (n : Count) (e : Edge) : List (Trace × String) :=
  let tail := close (exposed e)
  (grades e).map fun v =>
    ((n,e,v,tail.1),AffixClass.spell (front e.root ++ [v] ++ tail.2))

def run (x : Input) := (launch x).flatMap fun p => finish p.1 p.2

def form (r : Root) (v : Char) (n : Count) :=
  AffixClass.spell (front r ++ [v] ++ residue n)

def Reading (x : Input) (t : Trace) (w : String) :=
  Licensed x t.1 ∧ t.2.1 = expected x.root t.1 ∧ Allowed x.root t.2.2.1 ∧
    t.2.2.2 = losses t.1 ∧ w = form x.root t.2.2.1 t.1

theorem finish_eq (r : Root) (n : Count) :
    finish n (expected r n) = (grades (expected r n)).map fun v =>
      ((n,expected r n,v,losses n),form r v n) := by
  rw [finish,survival]
  rfl

-- connects: Panini.Whole.MoodAugment | Panini.Certified.StemChanges | sound_complete | One and the same issued ending licenses the competing stem proposals and supplies the material retained after both cluster tests.
-- connects: Panini.Certified.StemChanges | Panini.Certified.ConsonantChoice | sound_complete | The priority of e over ī and each optional alternative persist in the assembled word with its actual surviving exponent.
theorem sound_complete (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Reading x t w := by
  rcases t with ⟨n,e,v,h⟩
  simp only [run,List.mem_flatMap,Prod.exists,launch_iff,Reading]
  constructor
  · rintro ⟨k,b,⟨c,rfl⟩,m⟩
    rw [finish_eq,List.mem_map] at m
    obtain ⟨u,g,a⟩ := m
    cases a
    exact ⟨c,rfl,(grade_iff ..).mp g,rfl,rfl⟩
  · rintro ⟨c,rfl,g,rfl,rfl⟩
    refine ⟨n,expected x.root n,⟨c,rfl⟩,?_⟩
    rw [finish_eq,List.mem_map]
    exact ⟨v,(grade_iff ..).mpr g,rfl⟩

theorem progress (x : Input) : Domain x ↔ ∃ t w, Reading x t w := by
  rw [domain_iff]
  constructor
  · rintro ⟨n,c⟩
    let v := if x.root = .go then 'A' else 'e'
    have g : Allowed x.root v := by
      unfold v
      cases x.root <;> simp [Allowed,Fixed,Variable]
    exact ⟨(n,expected x.root n,v,losses n),form x.root v n,c,rfl,g,rfl,rfl⟩
  · rintro ⟨t,_,c,_⟩
    exact ⟨t.1,c⟩

def grammar : Pass Input Trace String := ⟨Domain,Reading,run,sound_complete,progress⟩

/-- The two places that lose s are identical in spelling. Their
surviving history still determines the number of the actor. -/
theorem recover {x : Input} {t : Trace} {w : String} (m : (t,w) ∈ run x) :
    t.2.2.2 = [.yasut] ↔ x.actor.count = 2 := by
  rcases t with ⟨n,e,v,l⟩
  obtain ⟨c,_,_,h,_⟩ := (sound_complete ..).mp m
  change l = losses n at h
  have count := ((Personal.controller_iff ..).mp ((Agreement.controls ..).mp c.2).1).2
  cases n <;> simp [Agreement.make,slot,Personal.CountFits] at count <;>
    simp [h,losses,count]

theorem words_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ n v, Licensed x n ∧ Allowed x.root v ∧ w = form x.root v n := by
  rw [grammar.realizes]
  change (∃ t, Reading x t w) ↔ _
  constructor
  · rintro ⟨⟨n,_,v,_⟩,c,_,g,_,a⟩
    exact ⟨n,v,c,g,a⟩
  · rintro ⟨n,v,c,g,a⟩
    exact ⟨(n,expected x.root n,v,losses n),c,rfl,g,rfl,a⟩

/-- One controller, one ending, at most two competing vowels, and two
bounded cluster tests. All scans run on finite lists without feedback. -/
theorem bound (x : Input) : (grammar.outputs x).length ≤ 2 := by
  change ((run x).map Prod.snd).length ≤ 2
  rw [List.length_map,run,launch]
  cases choose x with
  | none => simp
  | some n =>
    simp [issue_eq,finish_eq]
    unfold grades
    split
    · decide
    split
    · decide
    split <;> simp

def sample (r : Root) (k : Nat) : Input := ⟨r,.desire,true,false,⟨7,k⟩,none⟩

theorem examples :
    grammar.outputs (sample .give 1) = ["deyāt"] ∧
    grammar.outputs (sample .stand 1) = ["stheyāt"] ∧
    grammar.outputs (sample .glai 1) = ["gleyāt","glāyāt"] ∧
    grammar.outputs (sample .mlai 1) = ["mleyāt","mlāyāt"] ∧
    grammar.outputs (sample .go 1) = ["yāyāt"] ∧
    grammar.outputs (sample .stand 2) = ["stheyāstām"] ∧
    grammar.outputs (sample .glai 2) = ["gleyāstām","glāyāstām"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    "dīyāt" ∉ grammar.outputs (sample .give 1) ∧
    "sthāyāt" ∉ grammar.outputs (sample .stand 1) ∧
    "yeyāt" ∉ grammar.outputs (sample .go 1) ∧
    "gleyātām" ∉ grammar.outputs (sample .glai 2) ∧
    grammar.outputs {sample .stand 1 with attained := true} = [] ∧
    grammar.outputs {sample .stand 1 with associate := some ⟨.yusmad,7,.understood⟩} = [] ∧
    grammar.outputs (sample .glai 3) = [] ∧ grammar.outputs (sample .go 0) = [] := by
  rw [examples.1,examples.2.1,examples.2.2.2.2.1,examples.2.2.2.2.2.2]
  exact ⟨by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl⟩

end Panini.Whole.GhuElide
