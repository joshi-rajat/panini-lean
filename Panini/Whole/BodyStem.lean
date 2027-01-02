import Panini.Whole.NamedStem
import Panini.Whole.AgeStem
import Panini.Certified.EndingChanges
import Panini.Certified.WordEndings

/-!
# From competing feminine proposals to the inflectable stem

The input is an analysed IAST prātipadika after internal compound sandhi
and earlier elisions. The right edge is given in lexical units, the last
member first, then its successively nested finals. The first member,
comparison, class, naming use, Vedic context and school belong to the
same analysis. The lexicon and prior derivation are premises.

We resolve the following closed comparison.
* Short-u human kinds, terminal bāhu or ūru, paṅgu, kadru, kamaṇḍalu.
  No overt distinguished suffix remains. A missing grant leaves this
  input intact at this boundary. This requires that no independent
  feminine formation or supplementary grant applies. The guard excludes
  the IAST diphthong au. We keep all grounds for one ūṅ, including both
  grounds on a comparison with one of the four listed first members.
* The gotra derivative āvaṭya with a live yañ from avaṭa, deliberately
  outside AgeStem.Scope. The school decides between cāp and ṣpha plus
  ṅīṣ over the ordinary ṅīp. Only the Eastern history enters AgeStem's
  marker-loss stage. Its actual residues feed the two vowel losses.
* Simple yuvan denoting age. Resolve n-final ṅīp against taddhita ti,
  check the resulting stem status and derive the n loss before t.
  No sense of jāti or independent participial yuvatī is included.

No iñ inputs, supplements (including sahita and saha), other competing
formations, accent, case endings or further phonological changes.
The unmarked residues of ūṅ, cāp and ti are assumed. All suffix choices
are made before spelling. A fixed school permits at most one history.
All searches are structural on finite strings and lists. There are
seven ūṅ tests, at most two suffixes and no return to the first pass.

Kāśikā, Nyāsa and Bālamanoramā on these readings and examples
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.66.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.67.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.68.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.69.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.70.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.71.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.72.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.75.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.17.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.77.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.17.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm
-/

namespace Panini.Whole.BodyStem

open Certified FeminineAffixes FeminineDerivations

def ArmEdge (s : Stem) : Prop :=
  s.word = "bāhu" ∨ s.last = "bāhu" ∨ "bāhu" ∈ s.innerFinals

def Pair (s : Stem) : Prop := s.word = "kadru" ∨ s.word = "kamaṇḍalu"

def Short (s : Stem) : Prop :=
  Principal s ∧ s.ending = none ∧ Ends s 'u' ∧ ¬ BeforeFinal s 'a' ∧
    (s.kind = .humanKind ∨ ArmEdge s ∨ s.word = "paṅgu" ∨ s.last = "ūru" ∨
      "ūru" ∈ s.innerFinals ∨ Pair s)

def Clan (s : Stem) : Prop :=
  Principal s ∧ s.word = "āvaṭya" ∧ s.original = "avaṭa" ∧
    s.descent = .gotra ∧ s.ending = some .yaNj

def Age (s : Stem) : Prop :=
  Principal s ∧ s.word = "yuvan" ∧ s.kind = .individual ∧ s.ending = none

def Scope (s : Stem) := Short s ∨ Clan s ∨ Age s

def short (s : Stem) :=
  active s && s.ending == none && FeminineAffixes.ends s 'u' && !penult s 'a' &&
    (s.kind == .humanKind || s.word == "bāhu" || s.last == "bāhu" ||
     s.innerFinals.contains "bāhu" || s.word == "paṅgu" || s.last == "ūru" ||
     s.innerFinals.contains "ūru" || pairU s)

theorem short_iff (s : Stem) : short s ↔ Short s := by
  simp [short,Short,ArmEdge,Pair,active_iff,ends_iff,← Bool.not_eq_true,
    penult_iff,pairU,and_assoc,or_assoc,eq_comm (a := "kadru"),
    eq_comm (a := "kamaṇḍalu")]

inductive Ground where
  | human | armName | pangu | simile | four | vedic | properName
  deriving DecidableEq, Repr

/-- Independent evidence on the original analysis within Short. -/
def Evidence (s : Stem) : Ground → Prop
  | .human => s.kind = .humanKind ∧ ¬ BeforeFinal s 'y'
  | .armName => s.name ∧ ArmEdge s
  | .pangu => s.word = "paṅgu"
  | .simile => s.first ≠ "" ∧ s.last = "ūru" ∧ s.comparison
  | .four => s.last = "ūru" ∧ (s.first = "saṃhita" ∨ s.first = "śapha" ∨
      s.first = "lakṣaṇa" ∨ s.first = "vāma")
  | .vedic => s.vedic ∧ Pair s
  | .properName => s.vedic = false ∧ s.name ∧ Pair s

def grant (s : Stem) (g : Ground) :=
  let m := match g with
    | .human => humanU
    | .armName => arm
    | .pangu => pangu
    | .simile => thigh
    | .four => namedThigh
    | .vedic => pairRite
    | .properName => pairName
  check m ⟨s,.attach s.word .ung⟩

def grounds (s : Stem) :=
  [Ground.human,.armName,.pangu,.simile,.four,.vedic,.properName].filter (grant s)

theorem grounds_exact {s : Stem} (h : Short s) (g : Ground) :
    g ∈ grounds s ↔ Evidence s g := by
  have all : g ∈ [Ground.human,.armName,.pangu,.simile,.four,.vedic,.properName] :=
    by cases g <;> simp
  rw [grounds,List.mem_filter,and_iff_right all]
  cases g <;> simp [grant,Evidence,exactHumanU.iff_spec,exactArm.iff_spec,
    exactPangu.iff_spec,exactThigh.iff_spec,exactFourThighs.iff_spec,
    exactVedicPair.iff_spec,exactNamedPair.iff_spec,humanUSpec,armSpec,panguSpec,
    thighSpec,namedThighSpec,pairRiteSpec,pairNameSpec,Appends,ArmEdge,Pair,h.1,h.2.2.1]

def HasGrant (s : Stem) := ∃ g, Evidence s g

theorem grants {s : Stem} (h : Short s) :
    grounds s ≠ [] ↔ HasGrant s := by
  simp only [HasGrant,← grounds_exact h]
  constructor
  · exact List.exists_mem_of_ne_nil _
  · rintro ⟨g,hg⟩ e
    simp [e] at hg

/-! ## Earlier ṅīp grounds and the effective instruction -/

def earlier (s : Stem) : Feminines.Stem :=
  { word := s.word, citation := s.word, source := s.original
    subordinate := s.dependent, eastern := s.eastern
    gender := if s.feminine then .feminine else .masculine
    basis := if s.basis == .pratipadika then .stem else .other
    suffixName := if s.ending == some .yaNj then "yañ" else ""
    offspring := s.descent != .unrelated }

def priorYanj (s : Stem) :=
  Feminines.run Feminines.patronymic ⟨earlier s,s.word,.ngip⟩

def priorN (s : Stem) := Feminines.run Feminines.rn ⟨earlier s,s.word,.ngip⟩

def east (s : Stem) :=
  Feminines.run Feminines.east ⟨earlier s,s.word,.taddhitaSpha⟩

def west (s : Stem) := check avatya ⟨s,.attach s.word .cap⟩

def family (s : Stem) :=
  s.original == "avaṭa" && s.descent == .gotra && s.word == "āvaṭya" && priorYanj s

def age (s : Stem) :=
  s.kind == .individual && s.ending == none && priorN s &&
    check youth ⟨s,.attach s.word .tiTaddhita⟩

theorem projected (s : Stem) : Feminines.Principal (earlier s) ↔ Principal s := by
  simp [Feminines.Principal,Feminines.Feminine,earlier,Principal,and_comm,and_left_comm]

theorem family_iff (s : Stem) : family s ↔ Clan s := by
  have ha : Feminines.Ends (earlier s) 'a' ↔ Ends s 'a' := Iff.rfl
  by_cases w : s.word = "āvaṭya"
  · have last : Ends s 'a' := ⟨"āvaṭy".toList,by rw [w]; rfl⟩
    simp only [family,Bool.and_eq_true,priorYanj,Feminines.exactYanj.iff_spec,Feminines.patronymicSpec,
      Feminines.Patronymic,projected,ha,last,Feminines.Puts]
    by_cases k : s.descent = .gotra <;>
      simp [earlier,Clan,w,k,and_assoc,and_comm,and_left_comm]
  · simp [family,Clan,w]

theorem age_iff (s : Stem) : age s ↔ Age s := by
  by_cases w : s.word = "yuvan"
  · have last : Feminines.Ends (earlier s) 'n' :=
      ⟨"yuva".toList,by change s.word.toList = _; rw [w]; rfl⟩
    have ok : Principal s → priorN s := by
      intro h
      exact (Feminines.exactRN.iff_spec _).mpr
        ⟨((projected s).mpr h).1,Or.inr last,rfl⟩
    by_cases h : Principal s
    · simp [age,Age,exactYouth.iff_spec,youthSpec,ok h,w,h,and_assoc]
    · simp [age,Age,exactYouth.iff_spec,youthSpec,h]
  · simp [age,Age,exactYouth.iff_spec,youthSpec,w]

theorem schools {s : Stem} (h : Clan s) :
    (east s ↔ s.eastern) ∧ (west s ↔ s.eastern = false) := by
  have p := (Bool.and_eq_true _ _).mp (show _ && priorYanj s from (family_iff s).mpr h)
  obtain ⟨base,word,_,_,affix⟩ := h
  have a := ((Feminines.exactYanj.iff_spec _).mp p.2).1
  constructor
  · simp [east,Feminines.exactEast.iff_spec,Feminines.eastSpec,a,Feminines.Puts,
      show (earlier s).word = s.word from rfl,show (earlier s).eastern = s.eastern from rfl]
  · simp [west,exactAvatya.iff_spec,avatyaSpec,base,word,affix]

inductive Plan where
  | unchanged | ung | cap | spha | ti
  deriving DecidableEq, Repr

def Wins (s : Stem) : Plan → Prop
  | .unchanged => Short s ∧ ¬ HasGrant s
  | .ung => Short s ∧ HasGrant s
  | .cap => Clan s ∧ s.eastern = false
  | .spha => Clan s ∧ s.eastern
  | .ti => Age s

def pick (s : Stem) : Option Plan :=
  if short s then some (if grounds s = [] then .unchanged else .ung)
  else if family s then
    if east s then some .spha else if west s then some .cap else none
  else if age s then some .ti else none

theorem pick_iff (s : Stem) (p : Plan) : pick s = some p ↔ Wins s p := by
  by_cases u : Short s
  · have nc : ¬ Clan s := by simp [Clan,u.2.1]
    have na : ¬ Age s := by
      intro a
      have hu := (ends_iff _ _).mpr u.2.2.1
      simp [FeminineAffixes.ends,IASTFinal.matchesEnd,a.2.1] at hu
    by_cases g : HasGrant s
    · have ne := (grants u).mpr g
      cases p <;> simp [pick,short_iff,u,ne,Wins,g,nc,na]
    · have eq : grounds s = [] := Classical.byContradiction fun ne => g ((grants u).mp ne)
      cases p <;> simp [pick,short_iff,u,eq,Wins,g,nc,na]
  by_cases c : Clan s
  · have na : ¬ Age s := by simp [Age,c.2.2.2.2]
    cases b : s.eastern <;> cases p <;>
      simp [pick,short_iff,u,family_iff,c,(schools c).1,(schools c).2,b,Wins,na]
  by_cases a : Age s <;> cases p <;>
    simp [pick,short_iff,u,family_iff,c,age_iff,a,Wins]

theorem available (s : Stem) : Scope s ↔ ∃ p, Wins s p := by
  constructor
  · rintro (u | c | a)
    · by_cases h : HasGrant s
      · exact ⟨.ung,u,h⟩
      · exact ⟨.unchanged,u,h⟩
    · cases e : s.eastern
      · exact ⟨.cap,c,e⟩
      · exact ⟨.spha,c,e⟩
    · exact ⟨.ti,a⟩
  · rintro ⟨p,h⟩
    cases p with
    | unchanged | ung => exact Or.inl h.1
    | cap | spha => exact Or.inr (Or.inl h.1)
    | ti => exact Or.inr (Or.inr h)

/-! ## Spelling after the competing grounds have been resolved -/

def lengthen (xs : List Char) :=
  if Sandhi.homogeneous ⟨Sandhi.basic .u,Sandhi.uu,true,[Sandhi.uu]⟩
  then xs.dropLast ++ ['ū'] else xs ++ ['ū']

theorem lengthen_u (p : List Char) :
    lengthen (p ++ ['u']) = p ++ ['ū'] := by
  have h : Sandhi.homogeneous ⟨Sandhi.basic .u,Sandhi.uu,true,[Sandhi.uu]⟩ := by
    apply (Sandhi.exactHomogeneous.iff_spec _).mpr
    exact ⟨rfl,Sandhi.uu,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),
      Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),rfl⟩
  simp [lengthen,h]

/-! The only SLP1 symbols needed to read the two residues are P a I.
The updated initial A is ā in the IAST output. The carried IAST
prefix is copied, never scanned as SLP1. -/

def encode : Batch.B008.Phone → Char
  | .c (.stop .labial .voicelessAsp) => 'P'
  | .v .a _ _ => 'a'
  | .v .ii _ _ => 'I'
  | _ => ' '

def expand (xs : List Char) :=
  let target := ['A','y','a','n'] ++ xs.tail
  if EndingChanges.initialRun ⟨.otherAffix,xs,[],target⟩ then target else xs

theorem expand_ph : expand ['P','a'] = ['A','y','a','n','a'] := by
  unfold expand
  dsimp only
  rw [if_pos]
  · rfl
  · apply (EndingChanges.exactInitial.iff_spec _).mpr
    exact ⟨rfl,by decide,['a'],Or.inl ⟨rfl,rfl⟩⟩

def sphaBha :=
  Bases.classify Bases.bha
    ⟨[.a],some {family := .afterSupThroughKap "ṣpha",onset := .a,markers := [.«ṣ»]},.bha⟩

def joinSpha (xs ys : List Char) :=
  let left := if StemEndings.elideAI
      ⟨sphaBha,xs.dropLast,xs.getLast?.getD ' ',{exposed := ys},xs.dropLast⟩
    then xs.dropLast else xs
  left ++ ('ā' :: ys.tail)

theorem join_spha (p : List Char) :
    joinSpha (p ++ ['a']) ['A','y','a','n','a'] = (p ++ ['ā','y','a','n']) ++ ['a'] := by
  have hb : sphaBha := by
    apply (Bases.exactBha.iff_spec _).mpr
    exact ⟨_,rfl,⟨Or.inr ⟨_,rfl⟩,rfl⟩,by decide,Or.inr (by decide),rfl⟩
  unfold joinSpha
  dsimp only
  rw [if_pos]
  · simp
  · apply (StemEndings.exactAI.iff_spec _).mpr
    exact ⟨Or.inr rfl,hb,Or.inl (by simp),rfl⟩

theorem lose_before_i (p : List Char) :
    NamedStem.elide .ngish (p ++ ['a']) = p := by
  unfold NamedStem.elide
  rw [if_pos]
  · simp
  · apply (StemEndings.exactAI.iff_spec _).mpr
    exact ⟨Or.inl ⟨rfl,fun e => by cases e⟩,NamedStem.hasBha _,Or.inl (by simp),rfl⟩

/-- The marker-loss output has to supply *both* segments in order.
The first is expanded and joined before the second a-loss. -/
def continueEast (q : AgeStem.Output) : List Char :=
  match q.2 with
  | [(.spha,ph),(.ngis,ii)] =>
    let ys := expand (ph.map encode)
    if ys.head? == some 'A' && ii.map encode == ['I'] then
      NamedStem.elide .ngish (joinSpha q.1.toList ys) ++ ['ī']
    else []
  | _ => []

def easternForm (w : String) := continueEast (AgeStem.write (w,.spha)).2

-- connects: Panini.Certified.EndingChanges | Panini.Certified.StemEndings | eastern_ending | Consume the Eastern ṣpha and ṅīṣ residues with ph expansion and a-loss at both successive boundaries.
theorem eastern_ending (w : String) {p : List Char} (h : w.toList = p ++ ['a']) :
    easternForm w = p ++ ['ā','y','a','n','ī'] := by
  unfold easternForm
  rw [AgeStem.boundary]
  change (if (expand ['P','a']).head? == some 'A' && ['I'] == ['I'] then
      NamedStem.elide .ngish (joinSpha w.toList (expand ['P','a'])) ++ ['ī']
    else []) = _
  rw [expand_ph,if_pos (by decide),h,join_spha,lose_before_i]
  simp

/-! For age-denoting yuvan the status of the new whole is distinct
from the classification of the original host just before ti. -/

def tiClass : Domain.Context := ⟨41077,.grant "ti","ti",.taddhita⟩
def tiWhole : Quantity.Expression :=
  ⟨⟨[],[]⟩,0,.terminal (if Domain.classify tiClass then .taddhita else .other)⟩

def beforeTi (t : Bases.Title) : Bases.Edge :=
  ⟨[.y,.u,.v,.a,.n],some {family := .afterSupThroughKap "ti",onset := .t},t⟩

def nSite : WordEndings.Nominal :=
  { front := [.p .y,.p .u,.p .v,.p .a],out := [.p .y,.p .u,.p .v,.p .a]
    pada := Bases.classify Bases.svadi (beforeTi .pada) &&
      !Bases.classify Bases.bha (beforeTi .bha) }

def tiForm (xs : List Char) :=
  if Quantity.extended tiWhole && WordEndings.dropN nSite
  then xs.dropLast ++ ['t','i'] else []

-- connects: Panini.Certified.Bases | Panini.Certified.WordEndings | youth_ending | Before ti the svādi proposal survives the bha test, enabling deletion of yuvan's final n while the taddhita supplies the new stem.
theorem youth_ending : tiForm "yuvan".toList = "yuvati".toList := by
  have hd : Domain.classify tiClass :=
    (Domain.exactHeading.iff_spec _).mpr ⟨by decide,by decide,"ti",Or.inl rfl,rfl,rfl⟩
  have ht : Quantity.extended tiWhole := by
    apply (Quantity.exactExtendedStem.iff_spec _).mpr
    exact Or.inr (Or.inr (Or.inl (by simp [tiWhole,hd])))
  have hp : Bases.classify Bases.svadi (beforeTi .pada) :=
    (Bases.exactSvadi.iff_spec _).mpr ⟨_,rfl,⟨Or.inr ⟨_,rfl⟩,rfl⟩,rfl⟩
  have hno : ¬ Bases.classify Bases.bha (beforeTi .bha) := by
    rw [Bases.exactBha.iff_spec]
    rintro ⟨a,h,_,_,bad,_⟩
    cases h
    exact (by decide : ¬ (Sound.t = .y ∨ Sound.t ∉ decode .h 14)) bad
  have hn : WordEndings.dropN nSite := by
    apply (WordEndings.exactDropN.iff_spec _).mpr
    exact ⟨⟨rfl,by simp [nSite,hp,← Bool.not_eq_true,hno],rfl,rfl⟩,rfl⟩
  rw [tiForm,if_pos (by simp [ht,hn])]
  rfl

/-! ## Two passes, with replayable traces -/

abbrev Pending := String × Plan

def witnesses (s : Stem) : Plan → List Ground
  | .ung => grounds s
  | _ => []

def candidates (s : Stem) : List (List Ground × Pending) :=
  (pick s).toList.map fun k => (witnesses s k,s.word,k)

def selection : Pass Stem (List Ground) Pending where
  accepts := Scope
  allows s gs q := Wins s q.2 ∧ q.1 = s.word ∧ gs = witnesses s q.2
  run := candidates
  checked := by
    rintro s gs ⟨w,k⟩
    simp only [candidates,List.mem_map,Option.mem_toList,Option.mem_def,pick_iff,
      Prod.mk.injEq]
    constructor
    · rintro ⟨j,h,rfl,rfl,rfl⟩
      exact ⟨h,rfl,rfl⟩
    · rintro ⟨h,rfl,rfl⟩
      exact ⟨k,h,rfl,rfl,rfl⟩
  progress := by
    intro s
    rw [available]
    constructor
    · rintro ⟨p,h⟩
      exact ⟨_,(s.word,p),h,rfl,rfl⟩
    · rintro ⟨_,p,h,_⟩
      exact ⟨p.2,h⟩

def Fit (w : String) : Plan → Prop
  | .unchanged | .ung => ∃ p, w.toList = p ++ ['u']
  | .cap | .spha => w = "āvaṭya"
  | .ti => w = "yuvan"

def fits (w : String) : Plan → Bool
  | .unchanged | .ung => w.toList.getLast? == some 'u'
  | .cap | .spha => w == "āvaṭya"
  | .ti => w == "yuvan"

theorem fits_iff (w : String) (k : Plan) : fits w k ↔ Fit w k := by
  cases k <;> simp [fits,Fit,List.getLast?_eq_some_iff]

def marks : Plan → List Mark
  | .unchanged => []
  | .ung => [.ung]
  | .cap => [.cap]
  | .spha => [.other "ṣpha",.ngis]
  | .ti => [.tiTaddhita]

def spell (w : String) : Plan → List Char
  | .unchanged => w.toList
  | .ung => lengthen w.toList
  | .cap => NamedStem.contract w.toList
  | .spha => easternForm w
  | .ti => tiForm w.toList

def Written (w : String) (o : List Char) : Plan → Prop
  | .unchanged => o = w.toList
  | .ung => ∃ p, w.toList = p ++ ['u'] ∧ o = p ++ ['ū']
  | .cap => o = "āvaṭyā".toList
  | .spha => o = "āvaṭyāyanī".toList
  | .ti => o = "yuvati".toList

theorem spell_iff {w : String} {k : Plan} (h : Fit w k) (o : List Char) :
    o = spell w k ↔ Written w o k := by
  cases k with
  | unchanged => rfl
  | ung =>
    obtain ⟨p,hp⟩ := h
    simp only [Written,spell,hp,lengthen_u]
    simp
  | cap =>
    change w = "āvaṭya" at h
    rw [h,spell]
    exact iff_of_eq (congrArg (o = ·) (NamedStem.contract_a "āvaṭy".toList))
  | spha =>
    change w = "āvaṭya" at h
    rw [h,spell,eastern_ending "āvaṭya" (p := "āvaṭy".toList) rfl]
    rfl
  | ti =>
    change w = "yuvan" at h
    rw [h,spell,youth_ending]
    rfl

def spelling : Pass Pending (List Mark) (List Char) where
  accepts q := Fit q.1 q.2
  allows q ms o := Fit q.1 q.2 ∧ ms = marks q.2 ∧ Written q.1 o q.2
  run q := if fits q.1 q.2 then [(marks q.2,spell q.1 q.2)] else []
  checked := by
    rintro ⟨w,k⟩ ms o
    simp only [List.mem_ite_nil_right,List.mem_singleton,Prod.mk.injEq,fits_iff]
    exact and_congr_right fun h => and_congr_right fun _ => spell_iff h o
  progress := by
    rintro ⟨w,k⟩
    constructor
    · intro h
      exact ⟨_,_,h,rfl,(spell_iff h _).mp rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem feeds : selection.Feeds spelling := by
  rintro s _ ⟨w,k⟩ ⟨h,hw,_⟩
  change w = s.word at hw
  change Wins s k at h
  change Fit w k
  rw [hw]
  cases k with
  | unchanged | ung =>
    obtain ⟨p,e,_⟩ := h.1.2.2.1
    exact ⟨p,e⟩
  | cap | spha => exact h.1.2.1
  | ti => exact h.2.1

def derive := selection.chain spelling feeds

-- connects: Panini.Certified.FeminineAffixes | Panini.Certified.Feminines | trace_iff | Recover the winning instruction over the ordinary ṅīp proposals and every simultaneous ūṅ ground from the stem and suffix history.
theorem trace_iff (s : Stem) (gs : List Ground) (w : String) (k : Plan)
    (ms : List Mark) (o : List Char) :
    ((gs,(w,k),ms),o) ∈ derive.run s ↔
    Wins s k ∧ w = s.word ∧ gs = witnesses s k ∧ ms = marks k ∧ Written s.word o k := by
  rw [derive.checked]
  constructor
  · rintro ⟨⟨a,b,c⟩,_,d,e⟩
    change w = s.word at b
    subst w
    exact ⟨a,rfl,c,d,e⟩
  · rintro ⟨a,rfl,c,d,e⟩
    have sel : selection.allows s gs (s.word,k) := ⟨a,rfl,c⟩
    exact ⟨sel,feeds _ _ _ sel,d,e⟩

/-- Surface criterion on the original analysis, without a candidate,
an intermediate stem, or a suffix selection as input. -/
def Reading (s : Stem) (o : List Char) : Prop :=
  (Short s ∧ ¬ HasGrant s ∧ o = s.word.toList) ∨
  (Short s ∧ HasGrant s ∧ ∃ p, s.word.toList = p ++ ['u'] ∧ o = p ++ ['ū']) ∨
  (Clan s ∧ s.eastern = false ∧ o = "āvaṭyā".toList) ∨
  (Clan s ∧ s.eastern ∧ o = "āvaṭyāyanī".toList) ∨
  (Age s ∧ o = "yuvati".toList)

-- connects: Panini.Certified.FeminineAffixes | Panini.Certified.Sandhi | complete | Determine exactly the stem spellings, including unchanged short u, long ū, both schools of āvaṭya and the age derivative.
theorem complete (s : Stem) (o : List Char) :
    o ∈ derive.outputs s ↔ Reading s o := by
  rw [derive.realizes]
  constructor
  · rintro ⟨⟨gs,⟨w,k⟩,ms⟩,h⟩
    obtain ⟨a,_,_,_,e⟩ := (trace_iff ..).mp ((derive.checked _ _ _).mpr h)
    cases k with
    | unchanged => exact Or.inl ⟨a.1,a.2,e⟩
    | ung => exact Or.inr (Or.inl ⟨a.1,a.2,e⟩)
    | cap => exact Or.inr (Or.inr (Or.inl ⟨a.1,a.2,e⟩))
    | spha => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a.1,a.2,e⟩)))
    | ti => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a,e⟩)))
  · have make (k : Plan) (a : Wins s k) (e : Written s.word o k) :
        ∃ t, derive.allows s t o :=
      ⟨(witnesses s k,(s.word,k),marks k),(derive.checked _ _ _).mp
        ((trace_iff ..).mpr ⟨a,rfl,rfl,rfl,e⟩)⟩
    rintro (⟨u,g,e⟩ | ⟨u,g,e⟩ | ⟨c,b,e⟩ | ⟨c,b,e⟩ | ⟨a,e⟩)
    · exact make .unchanged ⟨u,g⟩ e
    · exact make .ung ⟨u,g⟩ e
    · exact make .cap ⟨c,b⟩ e
    · exact make .spha ⟨c,b⟩ e
    · exact make .ti a e

theorem progress (s : Stem) : derive.outputs s ≠ [] ↔ Scope s := by
  simp only [Pass.outputs,ne_eq,List.map_eq_nil_iff,← Pass.productive]
  rfl

theorem bounded (s : Stem) : (derive.outputs s).length ≤ 1 := by
  rw [derive,Pass.outputs_chain]
  change (((candidates s).map Prod.snd).flatMap spelling.outputs).length ≤ 1
  cases h : pick s with
  | none => simp [candidates,h]
  | some k => cases e : fits s.word k <;>
      simp [candidates,h,Pass.outputs,spelling,e]

def forms (s : Stem) := (derive.outputs s).map String.mk

theorem singleton {s : Stem} {o : List Char} (h : Reading s o) :
    forms s = [String.mk o] := by
  have mem := (complete s o).mpr h
  have size := bounded s
  unfold forms
  cases ho : derive.outputs s with
  | nil => simp [ho] at mem
  | cons a as =>
    rw [ho] at size mem
    have hnil : as = [] := by simpa using size
    subst as
    simp only [List.mem_singleton] at mem
    rw [mem]
    rfl

/-- Keep exactly the same derivation and evaluate both schools.
The defeated ṅīp proposal exists in both. -/
theorem school_variation {s : Stem} (h : Clan s) :
    priorYanj {s with eastern := false} ∧ priorYanj {s with eastern := true} ∧
    forms {s with eastern := false} = ["āvaṭyā"] ∧
    forms {s with eastern := true} = ["āvaṭyāyanī"] := by
  have c (b : Bool) : Clan {s with eastern := b} := h
  have p (b : Bool) : priorYanj {s with eastern := b} :=
    ((Bool.and_eq_true _ _).mp ((family_iff _).mpr (c b))).2
  exact ⟨p false,p true,
    singleton (o := "āvaṭyā".toList) (Or.inr (Or.inr (Or.inl ⟨c false,rfl,rfl⟩))),
    singleton (o := "āvaṭyāyanī".toList)
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨c true,rfl,rfl⟩))))⟩

/-! ## Examples and controls -/

private def limb : Stem :=
  {word := "vāmoru",first := "vāma",last := "ūru",comparison := true}

example : grounds limb = [.simile,.four] ∧ forms limb = ["vāmorū"] ∧
    forms {limb with comparison := false} = ["vāmorū"] ∧
    forms {limb with word := "vṛttoru",first := "vṛtta",comparison := false} =
      ["vṛttoru"] ∧
    forms {limb with
      word := "hastisvāmyūru",first := "hastin",last := "svāmyūru",innerFinals := ["ūru"]} =
      ["hastisvāmyūru"] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

private def armStem : Stem :=
  {word := "bhadrabāhu",last := "bāhu",name := true}

example : forms armStem = ["bhadrabāhū"] ∧
    forms {armStem with name := false} = ["bhadrabāhu"] ∧
    forms {armStem with last := ""} = [] ∧
    forms {armStem with dependent := true} = [] ∧
    forms {armStem with ending := some .iNj} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

example : forms {word := "kuru",kind := .humanKind} = ["kurū"] ∧
    forms {word := "adhvaryu",kind := .humanKind} = ["adhvaryu"] ∧
    forms {word := "paṅgu"} = ["paṅgū"] ∧
    forms {word := "nau",kind := .humanKind} = [] ∧
    forms {word := "paṅgu",feminine := false} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

example : grounds {word := "kadru",vedic := true,name := true} = [.vedic] ∧
    grounds {word := "kadru",name := true} = [.properName] ∧
    forms {word := "kadru",name := true} = ["kadrū"] ∧
    forms {word := "kadru"} = ["kadru"] ∧
    forms {word := "kamaṇḍalu",vedic := true} = ["kamaṇḍalū"] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

private def clanStem : Stem :=
  {word := "āvaṭya",original := "avaṭa",descent := .gotra,ending := some .yaNj}

example : priorYanj clanStem = true ∧ forms clanStem = ["āvaṭyā"] ∧
    forms {clanStem with eastern := true} = ["āvaṭyāyanī"] ∧
    forms {clanStem with ending := some .ShyaNg} = [] ∧
    forms {clanStem with descent := .unrelated} = [] ∧
    priorN {word := "yuvan"} = true ∧ forms {word := "yuvan"} = ["yuvati"] ∧
    forms {word := "yuvan",kind := .humanKind} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.BodyStem
