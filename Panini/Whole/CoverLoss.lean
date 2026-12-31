import Panini.Whole.SatObject
import Panini.Whole.PartNasal
import Panini.Whole.MakeKrt
import Panini.Whole.BodyKrt
import Panini.Whole.DutyStem
import Panini.Whole.ObjectKrt
import Panini.Whole.Nominal
import Panini.Certified.StemElisions
import Panini.Certified.RootChanges
import Panini.Derivation.Khac

/-!
# The final t of the object controls the length in the next member

Kāśikā 3.2.39 contrasts dviṣantapaḥ and dviṣatītāpaḥ. Nyāsa there
explicitly derives the second object's ī by 4.1.6 from the direct
śatṛ of 3.2.131. Bālamanoramā identifies the fallback as aṇ. This is
the case left open in Derivation.Khac.heating, whose inventory omits
default aṇ and feminine formation. SatObject checks a participle as
governor. Here its agent becomes the *object* of a different verb.
PartNasal supplies only its general śatṛ feminine test, without its
laṭ replacement or thematic classes. GoingKrt deals with gam.

Scope is unprefixed, ordinary agent reference with one enemy as the
object in the active paraphrase. The two lexical ṇic analyses of tap
come from the input. Their formation, the identification of the enemy
reading and the object role, ordinary upapada composition and the
weak, athematic dviṣ + at allomorph are upstream. No name reading,
further competing grants, feminine of the resulting agent, or accents.
The accusative citation is technical sup before luk. The final test is
the ordinary masculine short-a paradigm at pause, with case supplied.
Use the homorganic nasal convention of Khac.join throughout. The two
nominatives are cited examples. Other inflections are predictions.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.39.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.131.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.94.htm
  Kāśikā and Nyāsa on both tap examples, Bālamanoramā on ṇi loss.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.22.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.67.htm
  Mum in dviṣat before khit, numbered 66 in the Nyāsa.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm
-/

namespace Panini.Whole.CoverLoss

open Batch Certified Derivation
open B063 (Gender Case)

structure Input where
  hatred : Nat
  foe : Nat
  present : Bool := true
  readings : List Habitual.Reading
  role : Habitual.Role := .agent
  gender : Gender
  heating : Nat
  argument : CaseAssignment.Argument
  row : Case := .acc
  citation : String := "am"
  verb : AgentNouns.Base
  prep : List String := []
  sense : AgentNouns.Meaning := .agent
  result : Case := .nom
  count : Nat := 1

def origin (x : Input) : Participle.Origin :=
  .direct {stem := .root "dviṣ", readings := x.readings, present := x.present,
           role := x.role, result := .give [.base (.root "dviṣ"),.krt "śatṛ"]} x.hatred x.foe

def lexical (x : Input) :=
  let h := Participle.head (origin x)
  h.root ++ String.mk h.reversed.reverse

def enemy : B163.Stem :=
  [.listed .d,.listed .v,.listed .i,.listed .«ṣ»,.listed .a,.listed .t]

def member (g : Gender) : B163.Stem :=
  if PartNasal.canForm enemy g then enemy ++ [.ii] else enemy

theorem member_eq (g : Gender) :
    member g = if g = .feminine then enemy ++ [.ii] else enemy := by
  simp only [member,PartNasal.form_iff]

def headEnd (g : Gender) :=
  String.mk (Integration.Nasal.spell (member g)).toList.getLast?.toList

theorem final_t (g : Gender) : headEnd g = "t" ↔ g ≠ .feminine := by
  rw [headEnd,member_eq]
  cases g <;> decide

def Source (x : Input) :=
  .enemy ∈ x.readings ∧ x.present = true ∧ x.role = .agent

theorem source_iff (x : Input) : (origin x).check = true ↔ Source x := by
  rw [Participle.origin]
  simp only [origin,Participle.Origin.Legal,Habitual.Enmity,Habitual.Direct,
    Habitual.Actor,← Habitual.takes_iff,Source]
  have accept : ∀ r : Habitual.Role,
      (r = .agent ∨ r = .objectAsAgent) ∧ r = .agent ↔ r = .agent :=
    fun _ => ⟨And.right,fun h => ⟨.inl h,h⟩⟩
  simp [Habitual.attach,Habitual.assemble,and_assoc,accept]

def governs (x : Input) :=
  x.heating != x.hatred && x.argument.target.predicate == x.heating &&
  x.argument.target.nominal == (origin x).who &&
  CaseAssignment.assign [.object] .acc ⟨x.argument,.sg,x.row,x.citation⟩

def Object (x : Input) :=
  x.heating ≠ x.hatred ∧ x.argument.target.predicate = x.heating ∧ x.argument.target.nominal = x.foe ∧
  CaseAssignment.Unexpressed x.argument ∧ x.argument.target.role = .object ∧
  x.row = .acc ∧ x.citation = "am"

-- connects: Panini.Whole.SatObject | Panini.Certified.CaseAssignment | governs_iff | The enemy agent supplies the nominal index of the unexpressed object in the heating event.
theorem governs_iff (x : Input) : governs x = true ↔ Object x := by
  simp [governs,Object,origin,Participle.Origin.who,CaseAssignment.exactObject.iff_spec,
    CaseAssignment.objectSpec,CaseAssignment.Reads,B063.readSupIff,
    show B063.sup .acc .sg = "am" from rfl,eq_comm (a := "am"),and_assoc]

def frame (x : Input) : AgentNouns.Frame :=
  {word := lexical x, headFinal := headEnd x.gender, base := x.verb, prep := x.prep,
   link := if governs x then .object else .absent, meaning := x.sense}

def Domain (x : Input) :=
  Source x ∧ Object x ∧ x.gender ≠ .neuter ∧
  (x.verb = .derived "tap I" "ṇic" ∨ x.verb = .derived "tap X" "ṇic") ∧
  x.prep = [] ∧ x.sense = .agent ∧ 0 < x.count

def ordinary (x : Input) :=
  (origin x).check && lexical x == Integration.Nasal.spell enemy &&
  x.gender != .neuter && [AgentNouns.Base.derived "tap I" "ṇic",.derived "tap X" "ṇic"].contains x.verb &&
  x.prep.isEmpty && 0 < x.count &&
  KrtQualifications.objectAn (AgentNouns.attach (frame x) "aṇ")

def specific (x : Input) := AgentNouns.torment (AgentNouns.attach (frame x) "khac")

theorem ordinary_iff (x : Input) : ordinary x = true ↔ Domain x := by
  have matchHead : lexical x = Integration.Nasal.spell enemy := rfl
  simp only [ordinary,Bool.and_eq_true,source_iff,beq_iff_eq,matchHead,
    KrtQualifications.exactObjectAn.iff_spec,KrtQualifications.ObjectAn,MakeKrt.takes,and_true]
  simp [AgentNouns.attach,frame,governs_iff,Domain,and_assoc,and_left_comm,and_comm]

-- connects: Panini.Whole.PartNasal | Panini.Certified.AgentNouns | specific_iff | The retained final sound after feminine formation decides whether the narrower grant accompanies aṇ.
theorem specific_iff (x : Input) (d : Domain x) :
    specific x = true ↔ x.gender ≠ .feminine := by
  obtain ⟨_,ob,_,base,p,m,_⟩ := d
  have key : lexical x = "dviṣat" := rfl
  simp only [specific,AgentNouns.exactTorment.iff_spec,AgentNouns.TormentSpec,MakeKrt.takes,
    and_true,show (AgentNouns.attach (frame x) "khac").f = frame x from rfl]
  simp [AgentNouns.Object,AgentNouns.Plain,frame,key,final_t,governs_iff,ob,base,p,m]

inductive Ending where | khac | an
  deriving DecidableEq

def log : Ending → Markers.Log
  | .khac => BodyKrt.logOf .khac
  | .an => MakeKrt.log .an

def lost (a : Ending) := (Markers.deleted (log a)).map fun p => Markers.spell [p]
def vowel (a : Ending) := Markers.spell (Markers.audible (log a))

theorem parsed (a : Ending) :
    vowel a = "a" ∧ lost a = if a = .khac then ["kh","c"] else ["ṇ"] := by
  cases a
  · exact ⟨(BodyKrt.parsed .khac).2.2.2.2.2,(BodyKrt.parsed .khac).2.2.2.2.1⟩
  · exact ⟨(MakeKrt.history .an).2.1,rfl⟩

section
open AffixCompetition

def common : List Fact := [.sense "agent",.construction "object"]
def narrow : List Fact :=
  common ++ [.rootClass "tāpi",.construction "unprefixed",.feature "object" "dviṣat",
    .feature "final" "t"]

def prescription (a : Ending) : Prescription :=
  let source := if a = .khac then 39 else 1
  let blocks := (log a).map (DutyStem.block ∘ Markers.Event.piece)
  ⟨⟨⟨Markers.spell (Markers.source (log a)),⟨3,2,source⟩,false⟩,blocks,.direct⟩,
    [if a = .khac then narrow else common]⟩

/-- The shared site is considered only when both grants have succeeded.
The two tap entries converge on this same ṇic base. -/
def joint : Site := ⟨[.nominal "dviṣat"],.verbal "tāpi",narrow⟩
def contest (a : Ending) : Contest :=
  ⟨.localRule,joint,prescription .khac,prescription .an,adjoin joint (prescription a).suffix⟩

theorem wins (a : Ending) : resolve (contest a) = true ↔ a = .khac := by
  have c : Conflict joint (prescription .khac) (prescription .an) := (conflict_iff ..).mp rfl
  have blocked : ¬ Freedom .localRule (prescription .khac).suffix (prescription .an).suffix :=
    mt (relax_iff ..).mpr Bool.false_ne_true
  unfold contest
  rw [generalOrSpecific _ _ _ _ _ c]
  simp only [blocked,false_and,or_false,bears_iff]
  cases a <;> decide
end

def proposals (x : Input) : List Ending :=
  if ordinary x then
    if specific x then [.an,.khac].filter fun a => AffixCompetition.resolve (contest a)
    else [.an]
  else []

def affix (g : Gender) : Ending := if g = .feminine then .an else .khac

-- connects: Panini.Certified.AgentNouns | Panini.Certified.AffixCompetition | priority | The terminal restriction determines whether equal audible residues displace the general grant.
theorem priority (x : Input) (d : Domain x) : proposals x = [affix x.gender] := by
  rw [proposals,if_pos ((ordinary_iff x).mpr d)]
  by_cases h : x.gender = .feminine
  · rw [if_neg (mt (specific_iff x d).mp (fun k => k h)),affix,if_pos h]
  · rw [if_pos ((specific_iff x d).mpr h),affix,if_neg h]
    have no : AffixCompetition.resolve (contest .an) = false :=
      Bool.eq_false_iff.mpr (mt (wins .an).mp (by decide))
    simp [no,(wins .khac).mpr rfl]

/-! Read the underlying ṇic at both aṅga sites. Loss of its i is a
separate calculation and does not obscure its position for shortening. -/

def rise : VerbAlternation.Site :=
  {left := ['t'],trial := 'a',right := ['p'],out := "tAp".toList,
   a := {cls := .ardha,text := ObjectKrt.niBody,
         marks := if (Markers.spell (Markers.deleted ObjectKrt.niLog)).toList.contains 'ṇ'
              then [.nn] else []}}

def graded := if VerbAlternation.penultRun rise then rise.out else "tap".toList

theorem grade : graded = "tAp".toList := by
  have h : VerbAlternation.Penult rise := ⟨.inr (by decide),rfl,'p',rfl,rfl⟩
  exact if_pos ((VerbAlternation.exactPenult.iff_spec rise).mpr h)

def window (a : Ending) : StemElisions.Penult :=
  {left := graded.take 1, middle := graded[1]?.getD ' ', last := graded.getLast?.getD ' ',
   following := {tag := if ObjectKrt.niBody == ['i'] then .ni else .other,
                 sounds := ObjectKrt.niBody, marks := ['R','c']},
   next := if lost a == ["kh","c"] then .khac else .other,
   out := B155.editPenult graded (some 'a')}

def radical (a : Ending) :=
  if StemElisions.khac (window a) then (window a).out else graded

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.StemElisions | shortening | Only the outer marker pair of khac reverses the vṛddhi licensed by the inner ṇic.
theorem shortening (a : Ending) : StemElisions.khac (window a) = true ↔ a = .khac := by
  rw [StemElisions.exactKhac.iff_spec]
  have short : StemElisions.Shorten (window a) :=
    .inl ⟨.inr (by rw [window,grade]; rfl),by rw [window,grade]; rfl⟩
  rw [StemElisions.Khac,and_iff_left short,and_iff_right (show (window a).following.tag = .ni from rfl)]
  simp [window,(parsed a).2]

def secondary : Ending → Bool
  | .khac => BodyKrt.residual .khac
  | .an => Absolutives.assigns (MakeKrt.designation .an) .ardhadhatuka

theorem secondary_eq (a : Ending) : secondary a = true := by
  cases a
  · exact (BodyKrt.residual_iff .khac).mpr rfl
  · exact (Absolutives.exactRemainder.iff_spec _).mpr (MakeKrt.history .an).2.2.2

def itSite (a : Ending) : AugmentChoices.Query :=
  {root := String.mk (radical a ++ ObjectKrt.niBody),
   category := if secondary a then .ardha else .other,
   onset := (vowel a).toList.headD ' ',tail := (vowel a).toList.tail,
   out := 'i' :: (vowel a).toList}

def deletion (a : Ending) : StemChanges.NiSite :=
  {before := radical a,source := if ObjectKrt.niBody == ['i'] then .nic else .other,
   following := {tag := .other,sounds := (vowel a).toList,secondary := secondary a,
                 it := AugmentChoices.defaultRun (itSite a)},
   out := radical a}

def lose (a : Ending) :=
  StemChanges.niRun
    (fun s => !s.following.it && ![StemChanges.Tag.kta,.ktavatu].contains s.following.tag)
    [[]] (deletion a)

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.StemChanges | loss | The common overt a rules out default iṭ and leaves both ārdhadhātuka continuations eligible for ṇi loss.
theorem loss (a : Ending) : lose a = true := by
  have no : AugmentChoices.defaultRun (itSite a) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have v := ((AugmentChoices.exactDefault.iff_spec _).mp h).1.2.2
    rw [itSite,(parsed a).1] at v
    exact (by unfold AugmentChoices.Val; decide : ¬ AugmentChoices.Val 'a') v
  apply (StemChanges.exactNi.iff_spec (deletion a)).mpr
  exact ⟨⟨secondary_eq a,.inl rfl⟩,no,by simp [StemChanges.Nistha,deletion],rfl⟩

def right (a : Ending) : String :=
  let body := if lose a then (deletion a).out else radical a ++ ObjectKrt.niBody
  String.mk (body ++ (vowel a).toList)

-- connects: Panini.Certified.StemElisions | Panini.Certified.StemChanges | right_eq | The now inaudible causative leaves a short or long radical in front of the same overt ending.
theorem right_eq (a : Ending) :
    right a = if a = .khac then "tapa" else "tApa" := by
  simp only [right,loss,if_true,show (deletion a).out = radical a from rfl,
    radical,shortening,(parsed a).1,window,grade]
  cases a <;> rfl

/-! Place mum before the t of the first member where authorized.
The old internal accusative is already gone on both paths. -/

def internal (x : Input) : RootChanges.Internal :=
  ⟨if x.row = .acc then .sup .second .sg else .other,.pratipadika,.luk⟩

def bare (x : Input) :=
  let s := Grammar.Phonemes.slp (member x.gender)
  if RootChanges.internalLuk (internal x) then s else s ++ x.citation

theorem bare_eq (x : Input) (d : Domain x) :
    bare x = if x.gender = .feminine then "dvizatI" else "dvizat" := by
  have row := d.2.1.2.2.2.2.2.1
  have e : RootChanges.internalLuk (internal x) = true :=
    (RootChanges.exactInternal.iff_spec _).mpr
      ⟨.inr rfl,⟨.second,.sg,by simp [internal,row]⟩,rfl⟩
  rw [bare,if_pos e,member_eq]
  split <;> rfl

def junction (s : String) (a : Ending) : WordJoins.Khit :=
  let init := s.toList.dropLast
  let last := B147.lastSound s
  {init,last,itLetters := lost a,
   out := if B147.vowel last then init ++ [B147.shortSound last,'m'] else init ++ ['m',last]}

def left (s : String) (a : Ending) :=
  if WordJoins.mum (junction s a) then String.mk (junction s a).out else s

-- connects: Panini.Whole.BodyKrt | Panini.Certified.WordJoins | left_eq | The initial erased kh supplies the internal mum of dviṣat. The feminine aṇ branch preserves final ī.
theorem left_eq (x : Input) (d : Domain x) :
    left (bare x) (affix x.gender) =
      if x.gender = .feminine then "dvizatI" else "dvizamt" := by
  rw [bare_eq x d,affix]
  split
  · have no : ¬ WordJoins.Mum (junction "dvizatI" .an) := by
      intro h
      have k := h.1.2.1
      simp [junction,(parsed .an).2] at k
    rw [left,if_neg (mt (WordJoins.exactMum.iff_spec _).mp no)]
  · have yes : WordJoins.Mum (junction "dvizat" .khac) :=
      ⟨⟨⟨.tatpurusa,rfl⟩,by simp [junction,(parsed .khac).2],rfl⟩,
       .inr ⟨.inr ⟨rfl,rfl⟩,rfl⟩⟩
    rw [left,if_pos ((WordJoins.exactMum.iff_spec _).mpr yes)]
    rfl

/-- Use the existing cluster analysis only on its demonstrated input.
The t which disappears here belongs to the left member. The dental
onset responsible for n belongs to the right. -/
theorem joined : Khac.join "dvizamt" "tapa" = some "dviṣantapa" := by
  have prior := Khac.left_paths.2.1
  rw [Khac.left_paths.1] at prior
  have trim : Khac.trim "dvizamt" = some "dvizam" := by
    cases e : Khac.trim "dvizamt" <;> simp [e] at prior ⊢
    exact prior
  have nasal : Khac.link .t = some "n" := Khac.nasal_convention .t (by decide)
  rw [Khac.join,trim]
  change (Khac.link .t).bind (fun c => some ("dviṣa" ++ c ++ "tapa")) = _
  rw [nasal]
  rfl

abbrev Trace := Ending × String × String

def attach (x : Input) (a : Ending) : Option (Trace × Nominal.Request) := do
  let l := left (bare x) a
  let r := right a
  let stem ← Khac.join l r
  return ((a,l,r),⟨stem,.masc,x.result,x.count⟩)

def build (x : Input) := (proposals x).filterMap (attach x)

/-- Predictions at the compound boundary. The left component in each
trace is still prior to cluster loss, anusvāra and nasal assimilation. -/
def trace (g : Gender) : Trace :=
  if g = .feminine then (.an,"dvizatI","tApa") else (.khac,"dvizamt","tapa")

def request (x : Input) : Nominal.Request :=
  ⟨if x.gender = .feminine then "dviṣatītāpa" else "dviṣantapa",.masc,x.result,x.count⟩

-- connects: Panini.Certified.AgentNouns | Panini.Certified.StemElisions | compound | The accepted t-final upapada alone grants the marker pair that reverses ṇic grade.
-- connects: Panini.Certified.WordJoins | Panini.Derivation.Khac | compound | The first member with internal m enters cluster simplification before the actual dental onset of tapa.
theorem compound (x : Input) (d : Domain x) :
    build x = [(trace x.gender,request x)] := by
  rw [build,priority x d]
  have path : attach x (affix x.gender) = some (trace x.gender,request x) := by
    simp only [attach,left_eq x d,right_eq]
    by_cases h : x.gender = .feminine
    · simp only [trace,request,affix,h,if_true]; rfl
    · simp [trace,request,affix,h,joined]
  simp [path]

theorem rejection (x : Input) (d : ¬ Domain x) : build x = [] := by
  rw [build,proposals,if_neg (mt (ordinary_iff x).mp d)]
  rfl

def formation : Pass Input Trace Nominal.Request where
  accepts := Domain
  allows x t q := Domain x ∧ t = trace x.gender ∧ q = request x
  run := build
  checked := by
    intro x t q
    by_cases d : Domain x
    · simp [compound x d,d]
    · simp [rejection x d,d]
  progress := by
    intro x
    exact ⟨fun h => ⟨_,_,h,rfl,rfl⟩,fun ⟨_,_,h,_⟩ => h⟩

def base (g : Gender) := if g = .feminine then "dviṣatītāp" else "dviṣantap"

theorem safe (x : Input) : Nominal.BaseOf (request x).stem (base x.gender) := by
  rw [← Nominal.parse_iff]
  simp only [request,base]
  split <;> rfl

theorem feeds : formation.Feeds (Nominal.grammar false) := by
  intro x t q h
  change Domain x ∧ t = trace x.gender ∧ q = request x at h
  rw [h.2.2]
  exact ⟨⟨_,safe x⟩,h.1.2.2.2.2.2.2⟩

def grammar := formation.chain (Nominal.grammar false) feeds

def Reading (x : Input) (w : String) :=
  Domain x ∧ ∃ n, Nominal.Numbered x.count n ∧
    w ∈ Grammar.Paradigm.forms (base x.gender) .masc x.result n

theorem continuation (x : Input) (d : Domain x) :
    grammar.outputs x = (Nominal.grammar false).outputs (request x) := by
  rw [grammar,Pass.outputs_chain]
  have step : formation.outputs x = [request x] := by
    change (build x).map Prod.snd = _
    rw [compound x d]
    rfl
  rw [step,List.flatMap_cons,List.flatMap_nil,List.append_nil]

-- connects: Panini.Derivation.Khac | Panini.Whole.Nominal | sound_complete | A fully joined agent enters the ordinary masculine paradigm. The object gender remains recoverable across all cases and counts.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Reading x w := by
  by_cases d : Domain x
  · obtain ⟨n,h⟩ := (Alternating.has_number _).mp d.2.2.2.2.2.2
    have col := (Nominal.column _ _).mpr h
    rw [continuation x d,Nominal.agreement,Grammar.Paradigm.derive?,
      (Nominal.parse_iff _ _).mpr (safe x)]
    simp only [show (request x).count = x.count from rfl,
      show (request x).gender = .masc from rfl,show (request x).cas = x.result from rfl,
      col,Option.bind_some,Option.getD_some,Reading,d,true_and,← Nominal.column]
    simp [col]
  · have none : formation.outputs x = [] := by
      change (build x).map Prod.snd = _
      rw [rejection x d]
      rfl
    simp [grammar,Pass.outputs_chain,none,Reading,d]

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  constructor
  · intro d
    obtain ⟨t,w,h⟩ := (grammar.progress x).mp d
    exact ⟨w,(grammar.realizes x w).mpr ⟨t,h⟩⟩
  · rintro ⟨w,h⟩
    exact ((sound_complete x w).mp h).1

/-- All passes terminate by finite list recursion. The one winning grant
has at most the two pause outcomes of the ablative singular. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs]
  by_cases d : Domain x
  · obtain ⟨n,h⟩ := (Alternating.has_number _).mp d.2.2.2.2.2.2
    rw [continuation x d,Pass.outputs,List.length_map,
        Nominal.multiplicity _ _ _ _ (safe x) h]
    split <;> decide
  · have empty : grammar.run x = [] := by
      apply Classical.byContradiction
      intro e
      exact d ((grammar.productive x).mpr e)
    simp [Pass.outputs,empty]

/-- The nasal and the length distinction survive every outside case
ending. The indices refer to single precomposed IAST characters. -/
theorem observable (x : Input) (w : String) (h : w ∈ grammar.outputs x) :
    (x.gender = .masculine ∧ w.data[5]? = some 'n' ∧ w.data[7]? = some 'a') ∨
    (x.gender = .feminine ∧ w.data[5]? = some 't' ∧ w.data[8]? = some 'ā') := by
  obtain ⟨d,n,_,hw⟩ := (sound_complete x w).mp h
  obtain ⟨tail,_,rfl⟩ := List.mem_map.mp hw
  have live := d.2.2.1
  simp only [String.data_append,base]
  cases g : x.gender
  · exact .inl ⟨rfl,rfl,rfl⟩
  · exact .inr ⟨rfl,rfl,rfl⟩
  · exact (live g).elim

/-- Even allowing a different outer case and number, sharing a word
forces the same gender of the embedded object in this fragment. -/
theorem recover {x y : Input} {w : String}
    (p : w ∈ grammar.outputs x) (q : w ∈ grammar.outputs y) : x.gender = y.gender := by
  rcases observable x w p with ⟨a,b,_⟩|⟨a,b,_⟩ <;>
    rcases observable y w q with ⟨c,e,_⟩|⟨c,e,_⟩
  · exact a.trans c.symm
  · simp [b] at e
  · simp [b] at e
  · exact a.trans c.symm

def scene : Input :=
  {hatred := 1,foe := 7,readings := [.enemy],gender := .masculine,heating := 2,
   argument := ⟨⟨2,7,.object⟩,[]⟩,verb := .derived "tap I" "ṇic"}

def feminine : Input := {scene with gender := .feminine}

theorem attested :
    grammar.outputs scene = ["dviṣantapaḥ"] ∧
    grammar.outputs feminine = ["dviṣatītāpaḥ"] ∧
    grammar.outputs {feminine with verb := .derived "tap X" "ṇic"} = ["dviṣatītāpaḥ"] := by
  decide +kernel

theorem prediction :
    grammar.outputs {scene with result := .instr} = ["dviṣantapena"] ∧
    grammar.outputs {feminine with result := .instr} = ["dviṣatītāpena"] := by
  decide +kernel

theorem controls :
    "dviṣatītapaḥ" ∉ grammar.outputs feminine ∧
    "dviṣantāpaḥ" ∉ grammar.outputs scene ∧
    grammar.outputs {scene with readings := [.other]} = [] ∧
    grammar.outputs {scene with verb := .root "tap I"} = [] ∧
    grammar.outputs {scene with argument := ⟨⟨2,8,.object⟩,[]⟩} = [] ∧
    grammar.outputs {scene with argument := ⟨⟨2,7,.object⟩,[⟨⟨2,7,.object⟩,some .krt⟩]⟩} = [] ∧
    grammar.outputs {feminine with count := 0} = [] := by
  decide +kernel

end Panini.Whole.CoverLoss
