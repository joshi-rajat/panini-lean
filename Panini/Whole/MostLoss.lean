import Panini.Whole.BetterBase
import Panini.Certified.Bases

/-!
# Which part of a comparison disappears?

Ordinary nominal quality readings of bahu in the sense of amplitude,
pṛthu, mṛdu and ṛju. The input gives a rank and a nonempty set of
standards presented either as other individuals in the same selection,
or as one separately expressed standard. The latter can be a group
with an already assessed rank. Counts refer to meanings, not the number
ending of the accompanying word. Strict superiority over every rival is
required here. We exclude implicit comparisons, ties for supremacy,
compounds, agents, possession, repeated intensification and Vedic uses.

NityaScale supplies the ordinary grants. AdhyaStem follows gha alone
on two different words. BetterBase treats exceptional grants and named
substitutions. Here the effective suffix itself determines whether the
base is bha, and the lexical edit determines the input to ṭi loss.
We use the ordinary residue procedure from BetterBase only where it
applies. Output is a pair of SLP1 tapes and its joined stem, before
inflection and accent. No abstract noun in imanic is generated.

Kāśikā on the superlative, the two narrower frames overriding it, and
the permission for quality words to retain both suffix families
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.55.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.57.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.58.htm
Kāśikā on bha and ṭi. Bālamanoramā on 155 illustrates ra and ṭi loss.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.18.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.155.htm
Nyāsa on 158 restricts loss to the initial vowel. Bālamanoramā
specifies vaipulya. Kāśikā on 159 takes y as the exception to loss.
Tattvabodhinī also records a deletion plus yi analysis of the same
surface form. We prove the former analysis only.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.158.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.159.htm
Kāśikā on 161 lists the six stems and contrasts initial ṛ in ṛju.
Only its two u-final positive examples pṛthu and mṛdu are used here.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.161.htm
-/

namespace Panini.Whole.MostLoss

open Batch Certified
open B112 (Degree Tape)
open BetterBase (Pieces Grade)
open StemEndings (w)

inductive Quality where
  | abundant | broad | soft | straight
  deriving DecidableEq

def Quality.base : Quality → Tape
  | .abundant => w "bahu"
  | .broad => w "pfTu"
  | .soft => w "mfdu"
  | .straight => w "fju"

/-- The first rival is required. The list contains all additional rivals
when the target is singled out from the same collection. -/
inductive Context where
  | among (others : List Nat)
  | apart

def Context.rest : Context → List Nat
  | .among xs => xs
  | .apart => []

def Context.frame : Context → Comparisons.Frame
  | .among [] => .pair
  | .among (_ :: _) => .unmarked
  | .apart => .separated

structure Input where
  quality : Quality
  rank : Nat
  first : Nat
  context : Context

def scale (i : Input) : Nitya.Scale :=
  ⟨i.rank, i.context.rest.foldr Nat.max i.first, i.context.frame⟩

def Wins (i : Input) : Prop :=
  i.first < i.rank ∧ ∀ n ∈ i.context.rest, n < i.rank

theorem wins_iff (i : Input) : (scale i).standard < (scale i).rank ↔ Wins i := by
  unfold scale Wins
  change i.context.rest.foldr Nat.max i.first < i.rank ↔ _
  induction i.context.rest with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldr_cons, Nat.max_lt, ih]
    simp [and_assoc, and_left_comm, and_comm]

def Fits (c : Context) (d : Degree) : Prop :=
  (c.rest ≠ [] ∧ (d = .tamap ∨ d = .isthan)) ∨
  (c.rest = [] ∧ (d = .tarap ∨ d = .iyasun))

def grants (i : Input) :=
  [Degree.tamap,.isthan,.tarap,.iyasun].filter (Nitya.licenses (scale i) false)

theorem grant_iff (i : Input) (d : Degree) :
    Nitya.licenses (scale i) false d = true ↔ Wins i ∧ Fits i.context d := by
  rw [Nitya.filter, ← wins_iff]
  simp only [Comparisons.generalDegree, Comparisons.feasible, Comparisons.nominal,
    Comparisons.higher, Comparisons.narrower, Nitya.Scale.site, Bool.false_eq_true,
    if_false, true_or, true_and, and_true]
  apply and_congr_right
  intro _
  simp only [scale]
  cases i.context with
  | among xs => cases xs <;> simp [Fits, Context.frame, Context.rest]
  | apart => simp [Fits, Context.frame, Context.rest]

theorem grants_iff (i : Input) (d : Degree) :
    d ∈ grants i ↔ Wins i ∧ Fits i.context d := by
  rw [grants, List.mem_filter, grant_iff]
  exact and_iff_right (by cases d <;> simp)

theorem grants_size (i : Input) :
    (grants i).length = if (scale i).standard < (scale i).rank then 2 else 0 := by
  by_cases h : Wins i
  · rw [if_pos ((wins_iff i).mpr h)]
    by_cases small : i.context.rest = [] <;>
      simp [grants, List.filter_cons, grant_iff, h, Fits, small]
  · rw [if_neg (mt (wins_iff i).mp h)]
    simp [grants, List.filter_cons, grant_iff, h]

abbrev Site := Quality × Degree

def issue : Pass Input Unit Site where
  accepts := Wins
  allows i _ s := s.1 = i.quality ∧ Wins i ∧ Fits i.context s.2
  run i := (grants i).map (fun d => ((), (i.quality,d)))
  checked := by
    rintro i ⟨⟩ ⟨q,d⟩
    simp [grants_iff, eq_comm, and_assoc, and_left_comm, and_comm]
  progress := by
    intro i
    constructor
    · intro h
      by_cases a : i.context.rest = []
      · exact ⟨(),(i.quality,.tarap),rfl,h,.inr ⟨a,.inl rfl⟩⟩
      · exact ⟨(),(i.quality,.tamap),rfl,h,.inl ⟨a,.inl rfl⟩⟩
    · rintro ⟨_,_,_,h,_⟩
      exact h

/-! Each base ends in u. The sound model collapses i and ī at
the onset test. The working tape keeps their lengths distinct. -/

def edge (d : Degree) : Bases.Edge :=
  ⟨[.u], some {
    family := .afterSupThroughKap d.material
    onset := if d.vocalic then .i else .t
    markers := if d.vocalic then [.n] else [.p]}, .bha⟩

def bha (d : Degree) := Bases.classify Bases.bha (edge d)

theorem bha_iff (d : Degree) : bha d = true ↔ d = .isthan ∨ d = .iyasun := by
  rw [bha, Bases.exactBha.iff_spec]
  cases d <;> simp [Bases.bhaSpec, Bases.normal, edge, Degree.vocalic,
    Degree.material, B112.isVowel] <;> decide

def suffix : Degree → StemEndings.DegreeSuffix
  | .isthan => .istha
  | .iyasun => .iyas
  | _ => .other

def grade : Degree → Grade
  | .isthan | .tamap => .highest
  | .iyasun | .tarap => .comparative

def proposal (q : Quality) (d : Degree) (right : Tape) : StemEndings.Pair :=
  ⟨bha d, q.base, suffix d, w "BU", right⟩

def retainI (q : Quality) (d : Degree) :=
  StemEndings.augmentY (proposal q d ('y' :: w d.material))

def loseI (q : Quality) (d : Degree) :=
  StemEndings.abundance (proposal q d (w d.material).tail)

theorem retain_iff (q : Quality) (d : Degree) :
    retainI q d = true ↔ q = .abundant ∧ d = .isthan := by
  rw [retainI, StemEndings.exactMost.iff_spec]
  simp only [proposal, bha_iff]
  cases q <;> cases d <;> decide

theorem lose_iff (q : Quality) (d : Degree) :
    loseI q d = true ↔ q = .abundant ∧ d = .iyasun := by
  rw [loseI, StemEndings.exactAbundance.iff_spec]
  simp only [proposal, bha_iff]
  cases q <;> cases d <;> decide

def shift (q : Quality) (d : Degree) :=
  StemEndings.onGroup B159.raGroup B159.lightRa
    {bha := bha d, stem := q.base, suffix := suffix d, out := B159.lightRa q.base}

theorem shift_iff (q : Quality) (d : Degree) :
    shift q d = true ↔ (d = .isthan ∨ d = .iyasun) ∧ (q = .broad ∨ q = .soft) := by
  rw [shift, StemEndings.exactLight.iff_spec]
  simp only [StemEndings.Degree, bha_iff]
  cases q <;> cases d <;> decide

def encountered (q : Quality) (d : Degree) : Tape :=
  if shift q d then B159.lightRa q.base else q.base

def realize (s : Site) : List Pieces :=
  let (q,d) := s
  if bha d then
    if retainI q d then [(w "BU",'y' :: w d.material)]
    else if loseI q d then [(w "BU",(w d.material).tail)]
    else BetterBase.normalPairs (grade d) (encountered q d)
  else [(q.base,w d.material)]

/-- Lexical input to the ordinary ṭi operation, before loss of final u.
No such continuation is offered on bahu before an ajādi suffix. -/
def Prepared (q : Quality) (b : Tape) : Prop :=
  (q = .broad ∧ b = w "praTu") ∨ (q = .soft ∧ b = w "mradu") ∨
  (q = .straight ∧ b = w "fju")

def Boundary (s : Site) (z : Pieces) : Prop :=
  ((s.2 = .tamap ∨ s.2 = .tarap) ∧ z = (s.1.base,w s.2.material)) ∨
  (s.1 = .abundant ∧
    ((s.2 = .isthan ∧ z = (w "BU",w "yizWa")) ∨
     (s.2 = .iyasun ∧ z = (w "BU",w "yas")))) ∨
  ((s.2 = .isthan ∨ s.2 = .iyasun) ∧
    ∃ b, Prepared s.1 b ∧ BetterBase.Residue b z.1 ∧ z.2 = w s.2.material)

-- connects: Panini.Certified.StemEndings | Panini.Whole.BetterBase | boundary_iff | The bahu exception edits the suffix, while ra on the eligible bases supplies the new left input for ordinary ṭi loss.
theorem boundary_iff (s : Site) (z : Pieces) : z ∈ realize s ↔ Boundary s z := by
  rcases s with ⟨q,d⟩
  simp only [realize, bha_iff, retain_iff, lose_iff, encountered, shift_iff]
  cases q <;> cases d <;>
    simp [Boundary, Prepared, BetterBase.normal_iff, BetterBase.Normal]
  all_goals rfl

theorem one (s : Site) : (realize s).length = 1 := by
  rcases s with ⟨q,d⟩
  cases q <;> cases d <;> decide

def finish : Pass Site Unit Pieces where
  accepts _ := True
  allows s _ z := Boundary s z
  run s := (realize s).map fun z => ((),z)
  checked := by
    rintro s ⟨⟩ z
    simp [boundary_iff]
  progress := by
    intro s
    obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp (one s)
    exact iff_of_true trivial ⟨(),z,(boundary_iff s z).mp (by simp [hz])⟩

theorem feeds : issue.Feeds finish := fun _ _ _ _ => trivial
def pipeline := issue.chain finish feeds
def forms (i : Input) := pipeline.outputs i
def words (i : Input) := (forms i).map fun z => String.mk (z.1 ++ z.2)

def Reading (i : Input) (z : Pieces) : Prop :=
  Wins i ∧ ∃ d, Fits i.context d ∧ Boundary (i.quality,d) z

-- connects: Panini.Whole.NityaScale | Panini.Certified.StemEndings | complete | Actual rank and frame grants supply the suffix for bha, the two bahu outcomes and the residue of the revised ṛ stem.
theorem complete (i : Input) (z : Pieces) : z ∈ forms i ↔ Reading i z := by
  rw [forms, Pass.realizes]
  constructor
  · rintro ⟨⟨_,⟨q,d⟩,_⟩,⟨e,h,k⟩,b⟩
    change q = i.quality at e
    subst q
    exact ⟨h,d,k,b⟩
  · rintro ⟨h,d,k,b⟩
    exact ⟨((),(i.quality,d),()),⟨rfl,h,k⟩,b⟩

theorem words_iff (i : Input) (t : String) :
    t ∈ words i ↔ ∃ z, Reading i z ∧ String.mk (z.1 ++ z.2) = t := by
  simp only [words, List.mem_map, complete]

theorem continues {i : Input} {d : Degree} (h : d ∈ grants i) :
    ∃ z, (((),(i.quality,d),()),z) ∈ pipeline.run i := by
  have m := (issue.checked i () (i.quality,d)).mpr ⟨rfl,(grants_iff i d).mp h⟩
  obtain ⟨⟨⟩,z,k⟩ := issue.continues finish feeds m
  exact ⟨z,k⟩

theorem progress (i : Input) : forms i ≠ [] ↔ Wins i := by
  change pipeline.outputs i ≠ [] ↔ pipeline.accepts i
  rw [Pass.productive]
  simp [Pass.outputs]

/-- One structural fold over the rivals, a fixed inventory of four
affixes, and finite tape scans. Each successful grant continues once. -/
theorem count (i : Input) :
    (forms i).length = if (scale i).standard < (scale i).rank then 2 else 0 := by
  have h (xs : List Site) : (xs.flatMap finish.outputs).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons s xs ih =>
      rw [List.flatMap_cons, List.length_append, ih]
      simp [Pass.outputs, finish, one, Nat.add_comm]
  rw [forms, pipeline, Pass.outputs_chain, h]
  simp only [Pass.outputs, issue, List.length_map, grants_size]

theorem bound (i : Input) : (forms i).length ≤ 2 := by
  rw [count]
  split <;> decide

/-- Recover the comparison from the actual material after bhū. This
also rules out a simultaneous y insertion and initial deletion. -/
-- connects: Panini.Whole.NityaScale | Panini.Certified.StemEndings | after_bhu | On bahu the suffix after bhū distinguishes selection among at least three individuals from a pair or separate comparison.
theorem after_bhu (i : Input) (a : i.quality = .abundant) (r : Tape) :
    (w "BU",r) ∈ forms i ↔ Wins i ∧
      ((i.context.rest ≠ [] ∧ r = w "yizWa") ∨ (i.context.rest = [] ∧ r = w "yas")) := by
  rw [complete, Reading, a]
  apply and_congr_right
  intro _
  have ne : Quality.abundant.base ≠ w "BU" := by decide
  simp only [Boundary, Prod.mk.injEq, ne.symm, false_and, and_false, false_or,
    true_and, Prepared, reduceCtorEq, or_false, exists_const]
  constructor
  · rintro ⟨d,h,⟨rfl,e⟩ | ⟨rfl,e⟩⟩
    · exact .inl ⟨by simpa [Fits] using h,e⟩
    · exact .inr ⟨by simpa [Fits] using h,e⟩
  · rintro (⟨h,e⟩ | ⟨h,e⟩)
    · exact ⟨.isthan,.inl ⟨h,.inr rfl⟩,.inl ⟨rfl,e⟩⟩
    · exact ⟨.iyasun,.inr ⟨h,.inr rfl⟩,.inr ⟨rfl,e⟩⟩

private def pair (q : Quality) : Input := ⟨q,5,4,.among []⟩
private def group (q : Quality) : Input := ⟨q,5,1,.among [2,4]⟩

/-- The commentaries on 158, 159 and 161 give inflected bhūyān,
bhūyiṣṭhaḥ, prathīyān, mradiṣṭhaḥ and ṛjiṣṭhaḥ. The corresponding
stems are derived below. The consonant-initial partners are predictions. -/
theorem contrasts :
    words (pair .abundant) = ["bahutara","BUyas"] ∧
    words (group .abundant) = ["bahutama","BUyizWa"] ∧
    words ⟨.abundant,5,4,.apart⟩ = ["bahutara","BUyas"] ∧
    words (pair .broad) = ["pfTutara","praTIyas"] ∧
    words (group .soft) = ["mfdutama","mradizWa"] ∧
    words (group .straight) = ["fjutama","fjizWa"] := by decide

theorem controls :
    words ⟨.abundant,5,1,.among [2,5]⟩ = [] ∧
    words ⟨.broad,5,1,.among [6,2]⟩ = [] ∧
    "BUyizWa" ∉ words (pair .abundant) ∧
    "BUyzWa" ∉ words (group .abundant) ∧
    "BUtara" ∉ words (pair .abundant) ∧
    "pfTIyas" ∉ words (pair .broad) ∧
    "rajizWa" ∉ words (group .straight) := by decide

end Panini.Whole.MostLoss
