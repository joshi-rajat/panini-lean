import Panini.Whole.Pass
import Panini.Whole.Causee
import Panini.Whole.MakerBase
import Panini.Whole.DutyStem
import Panini.Whole.BhujAugment
import Panini.Certified.VrddhiBases
import Panini.Certified.StemChanges
import Panini.Certified.Sandhi

/-!
# A p that outlasts the causative vowel

One unprefixed transitive dā 'give, pay', ordinary object kṛtya, comparing
yat and unmarked tavya only. The speaker singles out whose activity is
being described, the independent giver or a distinct person prompting that
giver. The input supplies the inner event, its giver and prompting edges.
The object reading is tested, without identifying an individual as object.
No double causative, transferred object, other kṛtya, Vedic alternative,
inflection, pitch or external junction. The simple lexical ā is low.
Internal strings use SLP1, outputs use unaccented IAST.

LocativeCompounds.yat_heads supplied the simple head for a time compound.
Here a change in the described activity changes the input to *both* suffix
tests. The same p survives before both endings, while i survives only
before augmented tavya. In particular 6.4.65 is tested on the current
edge, never on the lexical citation behind p. This is distinct from
GerundStem's lyap, LostCause's kṣi and the participial or aorist treatments.

Kāśikā on the independent actor, prompting and suffix choice
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.96.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.97.htm
Kāśikā and Nyāsa on dāpayati, attachment of p on the left, and its
audibility even upon loss of ṇi. The example there is finite dāpyate.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.36.htm
Low monosyllables, val onset and the precedence of ṇi loss over guṇa
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.51.htm
Kāśikā gives deyam. Bālamanoramā describes the intermediate ī and guṇa.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.65.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
Monier-Williams, entries dāpya and dāpayitavya. The paired bare stems
and rejection tests below are predictions for the stated fragment.
* https://sanskrit.uohyd.ac.in/SKT/MW/116.html
-/

namespace Panini.Whole.CausativeY

open Batch Certified Derivation
open B008 (Phone oral)
abbrev Text := List Char

structure Input where
  prior : B015.Scene
  giver : Nat
  focus : Nat
  urges : List (Nat × Nat)
  role : KrtFormation.Role := .object

inductive Origin where
  | simple | caused
  deriving DecidableEq

inductive Ending where
  | yat | tavya
  deriving DecidableEq

def Direct (x : Input) := x.focus = x.giver
def Prompted (x : Input) := x.focus ≠ x.giver ∧ (x.focus,x.giver) ∈ x.urges

def Common (x : Input) :=
  x.role = .object ∧ Relations.Principal x.prior x.giver

def Domain (x : Input) := Common x ∧ (Direct x ∨ Prompted x)

def Evidence (x : Input) (s : Origin) :=
  Common x ∧ ((s = .simple ∧ Direct x) ∨ (s = .caused ∧ Prompted x))

def principal (x : Input) :=
  Causee.initial {token := 0,prior := x.prior,person := x.giver}

/-- Keep only the single independently validated inner actor. Other
prompted participants cannot supply a witness for this transaction. -/
def stimulus (x : Input) : RootFormation.Causing :=
  ⟨"dā",.root,if principal x && x.focus != x.giver then [x.giver] else [],
    [],x.urges,some x.focus⟩

def causes (x : Input) :=
  RootFormation.run RootFormation.cause ⟨stimulus x,.add "dā" .nic⟩

theorem principal_iff (x : Input) :
    principal x = true ↔ Relations.Principal x.prior x.giver :=
  Causee.initial_iff _

-- connects: Panini.Whole.Causee | Panini.Certified.RootFormation | causes_iff | The target of the reported prompting edge must be the independent giver from the inner scene.
theorem causes_iff (x : Input) :
    causes x = true ↔ Relations.Principal x.prior x.giver ∧ Prompted x := by
  rw [causes,RootFormation.exactCause.iff_spec]
  simp only [RootFormation.causeSpec,stimulus,List.mem_ite_nil_right,
    Bool.and_eq_true,bne_iff_ne,principal_iff,List.mem_singleton,
    Option.some.injEq,List.not_mem_nil,not_false_eq_true,implies_true,and_true,true_and]
  constructor
  · rintro ⟨h,a,e,rfl,⟨p,d⟩,rfl⟩
    exact ⟨p,d,e⟩
  · rintro ⟨p,d,e⟩
    exact ⟨x.focus,x.giver,e,rfl,⟨p,d⟩,rfl⟩

def origin (x : Input) := if x.focus = x.giver then Origin.simple else .caused
def authorized (x : Input) :=
  if x.focus = x.giver then principal x else causes x

theorem evidence_iff (x : Input) (s : Origin) :
    (authorized x = true ∧ x.role = .object ∧ origin x = s) ↔ Evidence x s := by
  by_cases h : x.focus = x.giver <;> cases s <;>
    simp [authorized,origin,principal_iff,causes_iff,Evidence,Common,Direct,
      Prompted,h,and_assoc,and_left_comm,and_comm]

/-! ## The stage at which yat is selected -/

def puk : VrddhiBases.Verb :=
  {key := "dA",stem := ['d'],final := 'A',affix := ⟨.nic,['R','c'],"Ric"⟩,
   out := ['d','A','p']}

def front (s : Origin) :=
  if s = .caused ∧ VrddhiBases.pukRun puk = true then puk.out
  else puk.stem ++ [puk.final]

def host (s : Origin) : Text :=
  front s ++ (if s = .caused then MakerBase.ni.text else [])

-- connects: Panini.Certified.VrddhiBases | Panini.Whole.MakerBase | boundary | Separate the p on the left from the audible i of the parsed ṇic on the right.
theorem boundary :
    front .caused = ['d','A','p'] ∧ host .caused = ['d','A','p','i'] := by
  have p := (VrddhiBases.exactPuk.iff_spec puk).mpr ⟨rfl,.inl rfl,rfl⟩
  have b : front .caused = ['d','A','p'] := if_pos ⟨rfl,p⟩
  exact ⟨b,by rw [host,b,if_pos rfl,MakerBase.marker.1]; rfl⟩

def teaching : Ending → List Phone
  | .yat => DutyStem.teaching .yat
  | .tavya => [.c (.stop .dental .voiceless),oral .a,.c .v,.c .y,oral .a]

def citation (a : Ending) := Markers.spell (teaching a)
def log (a : Ending) := Markers.parse (.affix false false) (teaching a)
def material (a : Ending) := (Markers.spell (Markers.audible (log a))).toList
def tags (a : Ending) := (Markers.spell (Markers.deleted (log a))).toList

def designation (a : Ending) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := tags a,out := [.ardhadhatuka]}

def secondary (a : Ending) := Absolutives.assigns (designation a) .ardhadhatuka

theorem classified (a : Ending) : secondary a = true := by
  apply (Absolutives.exactRemainder.iff_spec _).mpr
  refine ⟨rfl,rfl,?_,rfl⟩
  change 'ś' ∉ tags a
  cases a
  · change 'ś' ∉ DutyStem.lost .yat
    rw [(DutyStem.accounted .yat).2.2.2]
    decide
  · decide

def sound : Char → KrtFormation.Sound
  | 'A' => .longA
  | 'i' => .i
  | c => .c (String.singleton c)

def entry (cs : Text) : KrtFormation.Input :=
  {key := String.mk cs,sounds := cs.map sound}

def proposal (cs : Text) (r : KrtFormation.Role) (a : Ending) : KrtFormation.Query :=
  ⟨entry cs,KrtFormation.assemble (entry cs) r (citation a)⟩

def grant (cs : Text) (r : KrtFormation.Role) (a : Ending) :=
  let q := proposal cs r a
  KrtFormation.run KrtFormation.vowelYat q || KrtFormation.run KrtFormation.general q

open KrtFormation in
theorem grant_iff (cs : Text) (r : Role) (a : Ending) :
    grant cs r a = true ↔ r = .object ∧ (a = .tavya ∨ VowelEnd (entry cs).sounds) := by
  have y : citation .yat = "yat" := rfl
  have t : citation .tavya = "tavya" := rfl
  simp only [grant,Bool.or_eq_true,exactVowel.iff_spec,exactGeneral.iff_spec,
    ← regular_iff,proposal]
  cases a <;> simp [assemble,ordinary,entry,y,t,and_comm]

theorem selection (s : Origin) (r : KrtFormation.Role) (a : Ending) :
    grant (host s) r a = true ↔ r = .object := by
  have v : KrtFormation.VowelEnd (entry (host s)).sounds := by
    rw [← KrtFormation.vowel_iff]
    cases s
    · rfl
    · rw [boundary.2]
      rfl
  rw [grant_iff,or_iff_right_of_imp (fun _ => v),and_iff_left v]

abbrev Plan := Origin × Ending

def plans (x : Input) : List (Unit × Plan) :=
  if authorized x then
    ([Ending.yat,.tavya].filter (grant (host (origin x)) x.role)).map
      (fun a => ((),origin x,a))
  else []

theorem plans_iff (x : Input) (s : Origin) (a : Ending) :
    ((),s,a) ∈ plans x ↔ Evidence x s := by
  rw [plans,List.mem_ite_nil_right,← evidence_iff]
  have all : a ∈ [Ending.yat,.tavya] := by cases a <;> decide
  simp only [List.mem_map,List.mem_filter,selection,Prod.mk.injEq,true_and]
  constructor
  · rintro ⟨k,b,⟨_,v⟩,e,rfl⟩
    exact ⟨k,v,e⟩
  · rintro ⟨k,v,e⟩
    exact ⟨k,a,⟨all,v⟩,e,rfl⟩

def first : Pass Input Unit Plan where
  accepts := Domain
  allows x _ m := Evidence x m.1
  run := plans
  checked x _ m := plans_iff x m.1 m.2
  progress x := by
    constructor
    · rintro ⟨h,k|k⟩
      · exact ⟨(),(.simple,.yat),h,.inl ⟨rfl,k⟩⟩
      · exact ⟨(),(.caused,.yat),h,.inr ⟨rfl,k⟩⟩
    · rintro ⟨_,_,h,⟨_,k⟩|⟨_,k⟩⟩
      · exact ⟨h,.inl k⟩
      · exact ⟨h,.inr k⟩

/-! ## A possible iṭ acts on the right and protects the i on the left -/

def offer (s : Origin) (a : Ending) : AugmentChoices.Query :=
  {root := String.mk (host s), onset := (material a).headD ' ',
   tail := (material a).tail, out := 'i' :: material a,
   category := if secondary a then .ardha else .other}

def low (s : Origin) (a : Ending) : AugmentBans.Input :=
  {root := if s = .simple then .lex "dā" else .ni "dā",
   host := if s = .simple then "dā" else "dāpi",
   affix := .krt (citation a),suffix := String.mk (material a),
   citation := if s = .simple then
     Bhuj.lexical [.c (.stop .dental .voiced),Bhuj.low .aa]
   else some ⟨[.c "d",.v .longA,.c "p"],.i,[],.unspecified⟩}

def insert (s : Origin) (a : Ending) :=
  AugmentChoices.defaultRun (offer s a) &&
    !AugmentBans.run AugmentBans.low (AugmentBans.trial (low s a))

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.AugmentBans | insertion_iff | Only t of tavya qualifies for iṭ and the original low monosyllable vetoes this proposal only on simple dā.
theorem insertion_iff (s : Origin) (a : Ending) :
    insert s a = true ↔ s = .caused ∧ a = .tavya := by
  have t : AugmentChoices.DefaultIt (offer s a) ↔ a = .tavya := by
    rw [← AugmentChoices.exactDefault.iff_spec]
    unfold offer
    rw [classified]
    cases a <;> cases s <;> decide
  have b : AugmentBans.Low (AugmentBans.trial (low s a)) ↔ s = .simple := by
    rw [← AugmentBans.exactLow.iff_spec]
    cases s <;> cases a <;> decide
  rw [insert,Bool.and_eq_true,AugmentChoices.exactDefault.iff_spec,t,
    Bool.not_eq_true',← Bool.not_eq_true,AugmentBans.exactLow.iff_spec,b]
  cases s <;> simp

def suffix (s : Origin) (a : Ending) : StemChanges.Affix :=
  {tag := if a = .yat then .yat else .other,secondary := secondary a,
   sounds := if insert s a then 'i' :: material a else material a,
   marks := tags a,it := insert s a}

def cut (s : Origin) (a : Ending) : StemChanges.NiSite :=
  {before := front s,source := if s = .caused then .nic else .other,
   following := suffix s a,out := front s}

def lose (s : Origin) (a : Ending) :=
  StemChanges.niRun
    (fun q => !q.following.it && ![StemChanges.Tag.kta,.ktavatu].contains q.following.tag)
    [[]] (cut s a)

def left (s : Origin) (a : Ending) := if lose s a then (cut s a).out else host s

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.StemChanges | loss_iff | The y onset leaves ṇi exposed to deletion. Augmented tavya retains it.
theorem loss_iff (s : Origin) (a : Ending) :
    lose s a = true ↔ s = .caused ∧ a = .yat := by
  have law : lose s a = true ↔ StemChanges.PlainNi (cut s a) :=
    StemChanges.exactNi.iff_spec _
  rw [law]
  cases a <;> cases s <;>
    simp [StemChanges.PlainNi,StemChanges.Ni,StemChanges.Nistha,cut,suffix,
      classified,← Bool.not_eq_true,insertion_iff]

-- connects: Panini.Certified.KrtFormation | Panini.Certified.StemChanges | order | The authorized suffix would fail its own vowel test if selection waited for the exposed p.
theorem order :
    grant (host .caused) .object .yat = true ∧
    left .caused .yat = ['d','A','p'] ∧
    grant (left .caused .yat) .object .yat = false := by
  have l : left .caused .yat = ['d','A','p'] := by
    rw [left,if_pos ((loss_iff _ _).mpr ⟨rfl,rfl⟩)]
    exact boundary.1
  refine ⟨(selection ..).mpr rfl,l,?_⟩
  rw [l,← Bool.not_eq_true,grant_iff,← KrtFormation.vowel_iff]
  decide

def shift (s : Origin) (a : Ending) : StemChanges.Edge :=
  let cs := left s a
  ⟨cs.dropLast,cs.getLast?.getD ' ',suffix s a,cs.dropLast ++ ['I']⟩

def preGrade (s : Origin) (a : Ending) :=
  if StemChanges.beforeYat (shift s a) then (shift s a).out else left s a

-- connects: Panini.Certified.VrddhiBases | Panini.Certified.StemChanges | substitution_iff | Surviving p blocks the change to ī even on the branch that has lost the full causative suffix.
theorem substitution_iff (s : Origin) (a : Ending) :
    StemChanges.beforeYat (shift s a) = true ↔ s = .simple ∧ a = .yat := by
  rw [StemChanges.exactYat.iff_spec]
  have p := order.2.1
  have i : left .caused .tavya = ['d','A','p','i'] := by
    rw [left,if_neg (by rw [loss_iff]; simp),boundary.2]
  have b (e : Ending) : left .simple e = ['d','A'] := by
    rw [left,if_neg (by rw [loss_iff]; simp)]
    rfl
  cases s <;> cases a <;>
    simp [StemChanges.BeforeYat,shift,p,i,b,suffix,classified]

/-! ## Only the surviving final vowel reaches the guṇa site -/

def gradeSite (cs : Text) (s : Origin) (a : Ending) : VerbAlternation.Site :=
  let v := cs.getLast?.getD ' '
  let f := suffix s a
  {left := cs.dropLast,trial := v,right := [],out := cs.dropLast ++ B175.guna v,
   a := {cls := if f.secondary then .ardha else .other,text := f.sounds}}

def grade (s : Origin) (a : Ending) :=
  let q := gradeSite (preGrade s a) s a
  if VerbAlternation.regularRun q then q.out else preGrade s a

-- connects: Panini.Certified.StemChanges | Panini.Certified.VerbAlternation | priority | The original i would qualify for guṇa in both causative proposals. Only before tavya does guṇa still have that target.
theorem priority (a : Ending) :
    VerbAlternation.Regular (gradeSite (host .caused) .caused a) ∧
    (VerbAlternation.Regular (gradeSite (preGrade .caused a) .caused a) ↔ a = .tavya) := by
  have same : preGrade .caused a = left .caused a := by
    rw [preGrade,if_neg (by rw [substitution_iff]; simp)]
  rw [same,boundary.2,← VerbAlternation.exactRegular.iff_spec,
    ← VerbAlternation.exactRegular.iff_spec]
  cases a
  · rw [order.2.1]
    decide
  · rw [left,if_neg (by rw [loss_iff]; simp),boundary.2]
    decide

def nucleus (s : Origin) (a : Ending) : Text :=
  if s = .simple ∧ a = .yat then ['d','I']
  else ['d','A'] ++ (if s = .caused then ['p'] else []) ++
    (if s = .caused ∧ a = .tavya then ['i'] else [])

def strengthened (s : Origin) (a : Ending) : Text :=
  if s = .simple ∧ a = .yat then ['d','e']
  else if s = .caused ∧ a = .tavya then ['d','A','p','e']
  else nucleus s a

theorem edge_eq (s : Origin) (a : Ending) : preGrade s a = nucleus s a := by
  simp only [preGrade,substitution_iff,shift,left,loss_iff,cut,boundary.1,boundary.2]
  cases s <;> cases a <;> rfl

theorem grade_eq (s : Origin) (a : Ending) : grade s a = strengthened s a := by
  cases s
  · have h : VerbAlternation.Regular (gradeSite (nucleus .simple a) .simple a) ↔
        a = .yat := by
      rw [← VerbAlternation.exactRegular.iff_spec]
      cases a <;> decide
    simp only [grade,edge_eq,VerbAlternation.exactRegular.iff_spec,h]
    cases a <;> rfl
  · simp only [grade,VerbAlternation.exactRegular.iff_spec,(priority a).2,edge_eq]
    cases a <;> rfl

open Sandhi in
def contact : Window :=
  ⟨basic .e,basic .i,true,[basic .a,basic .y,basic .i]⟩

/-- The only possible vowel contact here is e before the i of iṭ. -/
def join (l r : Text) :=
  match l.reverse,r with
  | 'e' :: rest,'i' :: tail =>
    if Sandhi.beforeVowel Sandhi.ec contact then rest.reverse ++ ['a','y','i'] ++ tail
    else l ++ r
  | _,_ => l ++ r

def printStem (cs : Text) := String.mk (cs.map fun c => if c = 'A' then 'ā' else c)

def spell (s : Origin) (a : Ending) :=
  printStem (join (grade s a) (suffix s a).sounds)

def word : Origin → Ending → String
  | .simple,.yat => "deya"
  | .simple,.tavya => "dātavya"
  | .caused,.yat => "dāpya"
  | .caused,.tavya => "dāpayitavya"

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.Sandhi | realization | The two final e outcomes have distinct right neighbours. Only e before actual iṭ expands to ay.
theorem realization (s : Origin) (a : Ending) : spell s a = word s a := by
  have j : Sandhi.beforeVowel Sandhi.ec contact = true :=
    (Sandhi.exactExpansion.iff_spec _).mpr
      ⟨rfl,.inl (by decide),.e,[Sandhi.basic .a,Sandhi.basic .y],rfl,by decide,rfl⟩
  have onRight : (suffix s a).sounds =
      if s = .caused ∧ a = .tavya then 'i' :: material a else material a := by
    simp only [suffix,insertion_iff]
  rw [spell,grade_eq,onRight]
  cases s <;> cases a
  · rfl
  · rfl
  · rfl
  · change printStem (if Sandhi.beforeVowel Sandhi.ec contact then
        ['d','A','p','a','y','i'] ++ material .tavya
      else ['d','A','p','e','i'] ++ material .tavya) = "dāpayitavya"
    rw [if_pos j]
    rfl

/-! ## Composed history and an independent surface criterion -/

structure History where
  inserted : Bool
  lost : Bool
  atGrade : Text
  afterGrade : Text
  deriving DecidableEq

def record (s : Origin) (a : Ending) : History :=
  ⟨insert s a,lose s a,preGrade s a,grade s a⟩

def expected (s : Origin) (a : Ending) : History :=
  ⟨decide (s = .caused ∧ a = .tavya),decide (s = .caused ∧ a = .yat),
    nucleus s a,strengthened s a⟩

theorem history_eq (s : Origin) (a : Ending) : record s a = expected s a := by
  have i : insert s a = decide (s = .caused ∧ a = .tavya) := by
    rw [Bool.eq_iff_iff,insertion_iff,decide_eq_true_eq]
  have l : lose s a = decide (s = .caused ∧ a = .yat) := by
    rw [Bool.eq_iff_iff,loss_iff,decide_eq_true_eq]
  rw [record,i,l,edge_eq,grade_eq]
  rfl

def second : Pass Plan History String where
  accepts _ := True
  run m := [(record m.1 m.2,spell m.1 m.2)]
  allows m h w := h = expected m.1 m.2 ∧ w = word m.1 m.2
  checked m h w := by simp [history_eq,realization]
  progress m := iff_of_true trivial ⟨_,_,rfl,rfl⟩

def grammar := first.chain second (fun _ _ _ _ => trivial)

-- connects: Panini.Certified.RootFormation | Panini.Certified.StemChanges | path_iff | Recover the triggering activity, the two choices at the i boundary and every surviving grade from the same licensed history.
theorem path_iff (x : Input) (s : Origin) (a : Ending) (h : History) (w : String) :
    (((),(s,a),h),w) ∈ grammar.run x ↔
    Evidence x s ∧ h = expected s a ∧ w = word s a :=
  grammar.checked x _ w

theorem continues {x : Input} {s : Origin} {a : Ending} (p : ((),s,a) ∈ plans x) :
    ∃ h w, (((),(s,a),h),w) ∈ grammar.run x :=
  first.continues second (fun _ _ _ _ => trivial) p

def Heard (x : Input) (w : String) :=
  Common x ∧
    ((Direct x ∧ (w = "deya" ∨ w = "dātavya")) ∨
     (Prompted x ∧ (w = "dāpya" ∨ w = "dāpayitavya")))

theorem family (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ s a, Evidence x s ∧ w = word s a := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨_,⟨s,a⟩,_⟩,p,_,e⟩
    exact ⟨s,a,p,e⟩
  · rintro ⟨s,a,p,e⟩
    exact ⟨((),(s,a),expected s a),p,rfl,e⟩

-- connects: Panini.Certified.KrtFormation | Panini.Certified.StemChanges | sound_complete | Object kṛtyas of the described giver or instigator yield exactly the corresponding pair of unaccented stems.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Heard x w := by
  rw [family]
  constructor
  · rintro ⟨s,a,⟨c,⟨rfl,d⟩|⟨rfl,p⟩⟩,rfl⟩
    · exact ⟨c,.inl ⟨d,by cases a <;> simp [word]⟩⟩
    · exact ⟨c,.inr ⟨p,by cases a <;> simp [word]⟩⟩
  · rintro ⟨c,⟨d,e|e⟩|⟨p,e|e⟩⟩
    · exact ⟨.simple,.yat,⟨c,.inl ⟨rfl,d⟩⟩,e⟩
    · exact ⟨.simple,.tavya,⟨c,.inl ⟨rfl,d⟩⟩,e⟩
    · exact ⟨.caused,.yat,⟨c,.inr ⟨rfl,p⟩⟩,e⟩
    · exact ⟨.caused,.tavya,⟨c,.inr ⟨rfl,p⟩⟩,e⟩

/-- The surviving p diagnoses prompting even where the causative i
has disappeared. The two possible e contacts do not diagnose it. -/
theorem readback {x : Input} {w : String} (h : w ∈ grammar.outputs x) :
    'p' ∈ w.toList ↔ Prompted x := by
  rcases (sound_complete x w).mp h with ⟨_,⟨d,rfl|rfl⟩|⟨p,rfl|rfl⟩⟩
  · exact iff_of_false (by decide) (fun p => p.1 d)
  · exact iff_of_false (by decide) (fun p => p.1 d)
  · exact iff_of_true (by decide) p
  · exact iff_of_true (by decide) p

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  constructor
  · rintro ⟨c,d|p⟩
    · exact ⟨"deya",(sound_complete ..).mpr ⟨c,.inl ⟨d,.inl rfl⟩⟩⟩
    · exact ⟨"dāpya",(sound_complete ..).mpr ⟨c,.inr ⟨p,.inl rfl⟩⟩⟩
  · rintro ⟨w,h⟩
    rcases (sound_complete ..).mp h with ⟨c,⟨d,_⟩|⟨p,_⟩⟩
    · exact ⟨c,.inl d⟩
    · exact ⟨c,.inr p⟩

/-- Fixed acyclic passes. Inner event scans recurse on finite lists.
Each of the two suffix trials has exactly one continuation. -/
theorem count (x : Input) :
    (grammar.outputs x).length = if authorized x && x.role == .object then 2 else 0 := by
  rw [grammar,Pass.outputs_chain]
  change (((plans x).map Prod.snd).flatMap second.outputs).length = _
  have g (a : Ending) : grant (host (origin x)) x.role a = (x.role == .object) := by
    rw [Bool.eq_iff_iff,selection,beq_iff_eq]
  cases k : authorized x <;> cases r : (x.role == KrtFormation.Role.object) <;>
    simp only [plans,k,List.filter_cons,g,r] <;> rfl

theorem bound (x : Input) : (grammar.outputs x).length ≤ 2 := by
  rw [count]
  split <;> decide

def scene : Input :=
  {prior := {participants := [3],controls := []},giver := 3,focus := 7,urges := [(7,3)]}

theorem contrasts :
    grammar.outputs scene = ["dāpya","dāpayitavya"] ∧
    grammar.outputs {scene with focus := 3} = ["deya","dātavya"] := ⟨rfl,rfl⟩

theorem controls :
    grammar.outputs {scene with urges := [(7,4)]} = [] ∧
    grammar.outputs {scene with prior := ⟨[3,5],[(5,3)],[],[]⟩} = [] ∧
    grammar.outputs {scene with role := .agent} = [] ∧
    "deya" ∉ grammar.outputs scene ∧ "dāpeya" ∉ grammar.outputs scene ∧
    "dāptavya" ∉ grammar.outputs scene ∧ "dāpeyitavya" ∉ grammar.outputs scene := by
  rw [contrasts.1]
  exact ⟨rfl,rfl,rfl,by decide⟩

end Panini.Whole.CausativeY
