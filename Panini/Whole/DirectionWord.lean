import Panini.Certified.Adverbs
import Panini.Certified.CaseOptions
import Panini.Whole.Pass

/-!
# Direction words and their reference nouns

One dependency is given, e.g. the village in *uttareṇa grāmam*.
The input case belongs to the source of the adverb. The output case
and the numbered technical sup belong to the reference noun. The
spelling of the adverb is recorded at pause before external sandhi.

We project to the contributions of 5.3.28–38. We take para from 5.3.29
and prāñc (prepared prāk) as the sole representative of añc-final
stems. For adhara we include āti and enap, leaving the forms involving
5.3.39–41 outside the projection. No avara, other primary terms,
analytic paraphrases, accent, nominal spelling or 8.1.7 repetition.
As in Certified.Adverbs the supplied sense must be a genuine reading.
Distance is a contextual qualification of the axis, not an independent
distance predicate governing the noun under 2.3.34.

Kāśikā on 5.3.33 and 5.3.35–38, with the three-axis reading of enap.
Nyāsa on 5.3.36 specifically distinguishes the ā of paścā from āc.
We follow the audible-affix reading of 2.3.30 and the split reading
retaining the genitive at 2.3.31. The additional ablative with paścāt
reported by Tattvabodhinī is outside this three-rule competition.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.33.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.36.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.38.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.29.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.30.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.31.htm
-/

namespace Panini.Whole.DirectionWord
open Batch Certified
open B110 (Axis Ending Piece)
open B063 (Case Count)
open Adverbs (Bearing Point field gate mem_gate test test_iff)

abbrev Form := Ending × String

/-- Keep the independent āc once even when the far pair also offers it. -/
def axial (x : Bearing) (a : Axis) : List Form :=
  Adverbs.withBase a.base (Adverbs.changeEnding false x) ++
  Adverbs.axisAti x ++
  gate (test Adverbs.nearOption ⟨x,some .enap⟩) (Adverbs.withBase a.base [.enap]) ++
  Adverbs.southAc x ++
  gate (test (Adverbs.farForms .dakshina) ⟨x,(.aahi,"dakṣiṇāhi")⟩)
    (Adverbs.withBase Axis.dakshina.base [.aahi]) ++
  Adverbs.farForms .uttara x

def forms (x : Bearing) : List Form :=
  match x.stem with
  | .axis a => axial x a
  | .para => Adverbs.withBase "par" (Adverbs.changeEnding true x)
  | .ancFinal => Adverbs.withBase B110.Facing.praanc.base (Adverbs.ancDeletion (x,.astaati))
  | .urdhva => Adverbs.fixedForms .urdhva .ordinary x
  | .apara => Adverbs.fixedForms .apara x.register x
  | _ => []

def LocalCase (x : Bearing) := x.sourceCase = .nom ∨ x.sourceCase = .loc

/-- Direct criteria on the input features, technical ending and full word. -/
def AxisReading (x : Bearing) (p : Form) : Axis → Prop
  | .uttara =>
    p = (.atasuc,"uttarataḥ") ∨ p = (.aati,"uttarāt") ∨
    (LocalCase x ∧ x.distance = some .near ∧ p = (.enap,"uttareṇa")) ∨
    (LocalCase x ∧ x.distance = some .far ∧
      (p = (.aac,"uttarā") ∨ p = (.aahi,"uttarāhi")))
  | .adhara =>
    p = (.aati,"adharāt") ∨ (LocalCase x ∧ x.distance = some .near ∧ p = (.enap,"adhareṇa"))
  | .dakshina =>
    p = (.atasuc,"dakṣiṇataḥ") ∨ p = (.aati,"dakṣiṇāt") ∨
    (LocalCase x ∧ x.distance = some .near ∧ p = (.enap,"dakṣiṇena")) ∨
    (LocalCase x ∧ p = (.aac,"dakṣiṇā")) ∨
    (LocalCase x ∧ x.distance = some .far ∧ p = (.aahi,"dakṣiṇāhi"))

def Reading (x : Bearing) (p : Form) : Prop :=
  match x.stem with
  | .axis a => AxisReading x p a
  | .para => p = (.atasuc,"parataḥ") ∨ p = (.astaati,"parastāt")
  | .ancFinal => p = (.luk,"prāk")
  | .urdhva => p = (.ril,"upari") ∨ p = (.rishtaatil,"upariṣṭāt")
  | .apara => p = (.aati,"paścāt") ∨
    (x.register = .vedic ∧ (p = (.shortA,"paśca") ∨ p = (.longA,"paścā")))
  | _ => False

private theorem axial_iff (x : Bearing) (a : Axis) (p : Form) (hs : x.stem = .axis a) :
    p ∈ axial x a ↔ field x ∧ AxisReading x p a := by
  have atSuffix (e : Ending) : e ∈ Adverbs.changeEnding false x ↔ Adverbs.axesAtasuc ⟨x,e⟩ :=
    (test_iff _ ⟨x,e⟩).symm.trans (Adverbs.exactAxesAtasuc.iff_spec _)
  have ati : p ∈ Adverbs.axisAti x ↔ Adverbs.axisForms ⟨x,p⟩ :=
    (test_iff _ ⟨x,p⟩).symm.trans (Adverbs.exactAxialAti.iff_spec _)
  have ac : p ∈ Adverbs.southAc x ↔ Adverbs.southReading ⟨x,p⟩ :=
    (test_iff _ ⟨x,p⟩).symm.trans (Adverbs.exactSouthAc.iff_spec _)
  have pair := (test_iff _ ⟨x,p⟩).symm.trans (Adverbs.exactNorthFar.iff_spec _)
  simp only [axial, List.mem_append, mem_gate, ati, ac, pair, Adverbs.exactNear.iff_spec,
    Adverbs.exactSouthFar.iff_spec, Adverbs.withBase, List.mem_map, atSuffix, Adverbs.axesAtasuc,
    Adverbs.axisForms, Adverbs.nearReading, Adverbs.southReading, Adverbs.remote, hs]
  by_cases h : field x <;> cases a <;>
    simp [h, AxisReading, LocalCase, and_assoc, or_assoc, eq_comm (a := p)] <;> rfl

theorem forms_iff (x : Bearing) (p : Form) :
    p ∈ forms x ↔ field x ∧ Reading x p := by
  unfold forms Reading
  cases hs : x.stem with
  | axis a => exact axial_iff x a p hs
  | para =>
    have opt (e : Ending) : e ∈ Adverbs.changeEnding true x ↔ Adverbs.optionalAtasuc ⟨x,e⟩ :=
      (test_iff _ ⟨x,e⟩).symm.trans (Adverbs.exactParaAvara.iff_spec _)
    by_cases h : field x <;>
      simp [Adverbs.withBase, List.mem_map, opt, Adverbs.optionalAtasuc, hs, h,
        or_and_right, exists_or, eq_comm (a := p)] <;> rfl
  | ancFinal =>
    have zero (e : Ending) : e ∈ Adverbs.ancDeletion (x,.astaati) ↔
        Adverbs.ancReading ⟨(x,.astaati),e⟩ :=
      (test_iff _ ⟨(x,.astaati),e⟩).symm.trans (Adverbs.exactAncLuk.iff_spec _)
    by_cases h : field x <;>
      simp [Adverbs.withBase, List.mem_map, zero, Adverbs.ancReading, hs, h,
        eq_comm (a := p)] <;> rfl
  | urdhva =>
    have above := (test_iff _ ⟨x,p⟩).symm.trans (Adverbs.exactAbove.iff_spec _)
    simp [above, Adverbs.above, hs]
  | apara =>
    have a := (test_iff _ ⟨x,p⟩).symm.trans (Adverbs.exactBehind.iff_spec _)
    have v := (test_iff _ ⟨x,p⟩).symm.trans (Adverbs.exactVedicBehind.iff_spec _)
    cases hr : x.register <;> simp [a,v,Adverbs.behind,Adverbs.vedicBehind,hs,hr]
  | _ => simp

def Supported (x : Bearing) : Prop :=
  field x ∧ (match x.stem with
    | .axis _ | .para | .ancFinal | .urdhva | .apara => True
    | _ => False)

def lemmaOf : Point → String
  | .axis a => a.base ++ "a"
  | .para => "para"
  | .ancFinal => "prāñc"
  | .urdhva => "ūrdhva"
  | .apara => "apara"
  | _ => ""

def useOf : B110.Sense → CaseOptions.Domain
  | .direction => .direction
  | .place => .place
  | .time => .time
  | .other => .other

abbrev Mark := String × CaseOptions.Domain × Ending

def mark (x : Bearing) (e : Ending) : Mark := (lemmaOf x.stem, useOf x.sense, e)

def source : Pass Bearing String Mark where
  accepts := Supported
  allows x w m := field x ∧ Reading x (m.2.2,w) ∧ m = mark x m.2.2
  run x := (forms x).map fun p => (p.2, mark x p.1)
  checked := by
    rintro x w ⟨l,d,e⟩
    simp [List.mem_map, Prod.exists, mark, forms_iff, and_assoc, eq_comm]
    intro _
    constructor
    · rintro ⟨a,b,r,rfl,hl,hd,rfl⟩
      exact ⟨r,hl,hd⟩
    · rintro ⟨r,hl,hd⟩
      exact ⟨e,w,r,rfl,hl,hd,rfl⟩
  progress := by
    intro x
    constructor
    · rintro ⟨h,s⟩
      suffices ∃ e w, Reading x (e,w) by
        obtain ⟨e,w,r⟩ := this
        exact ⟨w,mark x e,h,r,rfl⟩
      unfold Reading
      cases hx : x.stem with
      | axis a =>
        cases a
        · exact ⟨.aati,"uttarāt",Or.inr (Or.inl rfl)⟩
        · exact ⟨.aati,"adharāt",Or.inl rfl⟩
        · exact ⟨.aati,"dakṣiṇāt",Or.inr (Or.inl rfl)⟩
      | para => exact ⟨.atasuc,"parataḥ",Or.inl rfl⟩
      | ancFinal => exact ⟨.luk,"prāk",rfl⟩
      | urdhva => exact ⟨.ril,"upari",Or.inl rfl⟩
      | apara => exact ⟨.aati,"paścāt",Or.inl rfl⟩
      | _ => simp [hx] at s
    · rintro ⟨w,m,h,r,_⟩
      refine ⟨h,?_⟩
      cases hx : x.stem <;> simp [Reading,hx] at r ⊢

/- The two case modules use different views of the same dependency.
The node number is immaterial since there is one given reference. -/
open CaseAssignment (Graph Query Reads Related)
open CaseOptions (DDK)

def edge {α : Type} (w : α) : Graph α := ⟨1,[(w,1)]⟩

def headWord (m : Mark) : CaseOptions.Word :=
  {lemma := m.1, directionalLexeme := true, domain := m.2.1, affixSense := m.2.1,
   elided := m.2.2 == .luk, ending := some (match m.2.2 with
    | .aac => .ac
    | .aahi => .ahi
    | _ => .other)}

def derivative (m : Mark) : CaseAssignment.Derivative :=
  ⟨m.1, if m.2.2 = .enap then some "enap" else none⟩

def ask {α : Type} (n : Count) (w : α) (c : Case) : Query (Graph α) :=
  ⟨edge w, n, c, B063.sup c n⟩

def Reserve (e : Ending) : Prop := e = .luk ∨ e = .aac ∨ e = .aahi

def Governs (e : Ending) (c : Case) : Prop :=
  (¬ Reserve e ∧ c = .gen) ∨ (e = .enap ∧ c = .acc) ∨ (Reserve e ∧ c = .abl)

def select (n : Count) (m : Mark) : List (Case × String) :=
  let gen := CaseOptions.directional (ask n (headWord m) .gen)
  let acc := CaseAssignment.nearSide (ask n (derivative m) .acc)
  let abl := CaseOptions.reference (ask n (headWord m) .abl)
  gate (CaseOptions.ddk m.2.1)
    (gate gen [(.gen,B063.sup .gen n)] ++ gate acc [(.acc,B063.sup .acc n)] ++
     gate (!gen && abl) [(.abl,B063.sup .abl n)])

private theorem general (n : Count) (m : Mark) (h : DDK m.2.1) :
    CaseOptions.reference (ask n (headWord m) .abl) = true := by
  rw [CaseOptions.exactReference.iff_spec]
  simp [CaseOptions.referenceSpec, Related, edge, ask, CaseOptions.Apart, headWord,
    Reads, B063.readSupIff, h]

private theorem specific (n : Count) (m : Mark) (h : DDK m.2.1) :
    CaseOptions.directional (ask n (headWord m) .gen) = true ↔ ¬ Reserve m.2.2 := by
  rw [CaseOptions.exactDirectional.iff_spec]
  cases he : m.2.2 <;>
    simp [CaseOptions.directionalSpec, Related, edge, ask, headWord,
      Reads, B063.readSupIff, h, he, Reserve]

private theorem extra (n : Count) (m : Mark) :
    CaseAssignment.nearSide (ask n (derivative m) .acc) = true ↔ m.2.2 = .enap := by
  rw [CaseAssignment.exactEnap.iff_spec]
  by_cases he : m.2.2 = .enap <;>
    simp [CaseAssignment.nearSideSpec, edge, ask, derivative, Reads, B063.readSupIff, he]

private theorem domain_iff (d : CaseOptions.Domain) : CaseOptions.ddk d = true ↔ DDK d := by
  simp [CaseOptions.ddk, DDK]

theorem select_iff (n : Count) (m : Mark) (c : Case) (s : String) :
    (c,s) ∈ select n m ↔ DDK m.2.1 ∧ Governs m.2.2 c ∧ (c,n) ∈ B063.readSup s := by
  simp only [select, mem_gate, domain_iff]
  apply and_congr_right
  intro h
  have g := specific n m h
  have noGen : CaseOptions.directional (ask n (headWord m) .gen) = false ↔
      Reserve m.2.2 := by
    rw [← Bool.not_eq_true, g]
    by_cases hr : Reserve m.2.2 <;> simp [hr]
  cases c <;>
    simp [mem_gate, general n m h, g, noGen, extra, Governs, B063.readSupIff,
      eq_comm (a := s)]

def reference (n : Count) : Pass Mark Case String where
  accepts m := DDK m.2.1
  allows m c s := DDK m.2.1 ∧ Governs m.2.2 c ∧ (c,n) ∈ B063.readSup s
  run := select n
  checked := select_iff n
  progress := by
    intro m
    constructor
    · intro h
      by_cases hr : Reserve m.2.2
      · exact ⟨.abl,_,h,Or.inr (Or.inr ⟨hr,rfl⟩),(B063.readSupIff _ _ _).mpr rfl⟩
      · exact ⟨.gen,_,h,Or.inl ⟨hr,rfl⟩,(B063.readSupIff _ _ _).mpr rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem use_valid (x : Bearing) (h : field x) : DDK (useOf x.sense) := by
  rcases h.2.2 with h | h | ⟨h,_⟩ <;> rw [h] <;> simp [DDK,useOf]

theorem feeds (n : Count) : source.Feeds (reference n) := by
  rintro x w m ⟨h,_,hm⟩
  change DDK m.2.1
  rw [hm]
  exact use_valid x h

def grammar (n : Count) := source.chain (reference n) (feeds n)

/-- A flat record preserves the conclusion and the technical identity
of the adverb ending, erasing the intermediate copy of its lemma and sense. -/
abbrev Record := String × Ending × Case × String

def derive (n : Count) (x : Bearing) : List Record :=
  (grammar n |>.run x).map fun ((w,m,c),s) => (w,m.2.2,c,s)

def Licensed (n : Count) (x : Bearing) (w : String) (e : Ending) (c : Case) (s : String) :=
  field x ∧ Reading x (e,w) ∧ Governs e c ∧ (c,n) ∈ B063.readSup s

-- connects: Panini.Certified.Adverbs | Panini.Certified.CaseOptions | sound_complete | The direction derivative supplies its actual ending and elision to the competition for the reference noun's numbered sup.
-- connects: Panini.Certified.Adverbs | Panini.Certified.CaseAssignment | sound_complete | Only actual enap adds the accusative beside the genitive after checking case, axis and nearness.
theorem sound_complete (n : Count) (x : Bearing) (w : String) (e : Ending)
    (c : Case) (s : String) :
    (w,e,c,s) ∈ derive n x ↔ Licensed n x w e c s := by
  constructor
  · intro k
    obtain ⟨⟨⟨u,m,d⟩,t⟩,path,eq⟩ := List.mem_map.mp k
    change (u,m.2.2,d,t) = (w,e,c,s) at eq
    simp only [Prod.mk.injEq] at eq
    rcases eq with ⟨rfl,rfl,rfl,rfl⟩
    obtain ⟨⟨h,r,_⟩,_,g,a⟩ := ((grammar n).checked _ _ _).mp path
    exact ⟨h,r,g,a⟩
  · rintro ⟨h,r,g,a⟩
    refine List.mem_map.mpr ⟨((w,mark x e,c),s),?_,rfl⟩
    apply ((grammar n).checked _ _ _).mpr
    exact ⟨⟨h,r,rfl⟩,use_valid x h,g,a⟩

theorem productive (n : Count) (x : Bearing) : derive n x ≠ [] ↔ Supported x := by
  change _ ↔ (grammar n).accepts x
  rw [(grammar n).productive]
  simp [derive]

theorem continues (n : Count) (x : Bearing) (e : Ending) (w : String)
    (k : (e,w) ∈ forms x) : ∃ c s, (w,e,c,s) ∈ derive n x := by
  obtain ⟨h,r⟩ := (forms_iff x _).mp k
  have h₁ : (w,mark x e) ∈ source.run x := (source.checked _ _ _).mpr ⟨h,r,rfl⟩
  obtain ⟨c,s,path⟩ := source.continues (reference n) (feeds n) h₁
  exact ⟨c,s,List.mem_map.mpr ⟨_,path,rfl⟩⟩

def Available (n : Count) (x : Bearing) (c : Case) :=
  ∃ w e s, (w,e,c,s) ∈ derive n x

/-- Forget both the spelling and the suffix. An accusative reference
still recovers the distance, the source case restriction and the axis class. -/
theorem accusative (n : Count) (x : Bearing) :
    Available n x .acc ↔
      field x ∧ LocalCase x ∧ x.distance = some .near ∧ ∃ a, x.stem = .axis a := by
  simp only [Available, sound_complete, Licensed, B063.readSupIff]
  simp [Governs, exists_and_left]
  cases hs : x.stem with
  | axis a => cases a <;> simp [Reading, hs, AxisReading, exists_and_left, and_assoc]
  | _ => simp [Reading,hs]

/-- Existential choices here may involve different words from one
source. North can give each of the three cases across different distances,
but only the south can give all three at a single fixed distance. -/
theorem three_cases (n : Count) (x : Bearing) :
    Available n x .acc ∧ Available n x .gen ∧ Available n x .abl ↔
      field x ∧ LocalCase x ∧ x.distance = some .near ∧ x.stem = .axis .dakshina := by
  rw [accusative]
  constructor
  · rintro ⟨⟨h,l,d,a,ha⟩,_,w,e,s,k⟩
    obtain ⟨_,r,g,_⟩ := (sound_complete _ _ _ _ _ _).mp k
    refine ⟨h,l,d,?_⟩
    cases a with
    | dakshina => exact ha
    | uttara =>
      simp [Reading,AxisReading,ha,l,d] at r
      rcases r with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [Governs,Reserve] at g
    | adhara =>
      simp [Reading,AxisReading,ha,l,d] at r
      rcases r with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [Governs,Reserve] at g
  · rintro ⟨h,l,d,hs⟩
    refine ⟨⟨h,l,d,.dakshina,hs⟩,?_,?_⟩
    · refine ⟨"dakṣiṇena",.enap,B063.sup .gen n,?_⟩
      simp [sound_complete,Licensed,h,Reading,hs,AxisReading,l,d,Governs,Reserve,B063.readSupIff]
    · refine ⟨"dakṣiṇā",.aac,B063.sup .abl n,?_⟩
      simp [sound_complete,Licensed,h,Reading,hs,AxisReading,l,d,Governs,Reserve,B063.readSupIff]

/- All branch lists are finite and the chain has exactly two stages.
The following bounds count even repeated traces, before any deduplication. -/
theorem form_bound (x : Bearing) : (forms x).length ≤ 4 := by
  unfold forms
  cases hx : x.stem with
  | axis a =>
    simp only [axial, Adverbs.changeEnding, Adverbs.defaultDirection,
      Adverbs.axisAti, Adverbs.nearOption,
      Adverbs.southAc, Adverbs.farForms, Adverbs.test, hx]
    cases Adverbs.directional x <;> cases a <;> cases x.sourceCase <;>
      cases x.distance with
      | none => decide
      | some d => cases d <;> decide
  | para =>
    simp only [Adverbs.changeEnding, Adverbs.defaultDirection, hx]
    cases Adverbs.directional x <;> decide
  | ancFinal =>
    cases h : Adverbs.directional x <;>
      simp [Adverbs.ancDeletion, Adverbs.defaultDirection, Adverbs.withBase, gate,h,hx]
  | urdhva | apara =>
    simp only [Adverbs.fixedForms, hx]
    cases Adverbs.directional x <;> cases x.register <;> decide
  | _ => simp

private theorem select_bound (n : Count) (m : Mark) : (select n m).length ≤ 2 := by
  unfold select
  cases CaseOptions.ddk m.2.1 <;>
    cases CaseOptions.directional (ask n (headWord m) .gen) <;>
    cases CaseAssignment.nearSide (ask n (derivative m) .acc) <;>
    cases CaseOptions.reference (ask n (headWord m) .abl) <;>
    simp [gate]

theorem bound (n : Count) (x : Bearing) : (derive n x).length ≤ 8 := by
  have aux (xs : List (String × Mark)) :
      (xs.flatMap fun p => (select n p.2).map fun q =>
        ((p.1,p.2,q.1),q.2)).length ≤ xs.length * 2 := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
      have k := select_bound n a.2
      omega
  rw [derive, List.length_map]
  refine Nat.le_trans (aux (source.run x)) ?_
  change ((forms x).map fun p => (p.2,mark x p.1)).length * 2 ≤ 8
  rw [List.length_map]
  exact Nat.mul_le_mul_right 2 (form_bound x)

/-- These are derivations of a single reference dependency. The same input
with ablative source still has āti and atasuc but loses enap and āc. -/
theorem near_south :
    derive .sg ⟨.axis .dakshina,.loc,.place,some .near,.ordinary⟩ =
      [("dakṣiṇataḥ",.atasuc,.gen,"ṅas"),("dakṣiṇāt",.aati,.gen,"ṅas"),
       ("dakṣiṇena",.enap,.gen,"ṅas"),("dakṣiṇena",.enap,.acc,"am"),
       ("dakṣiṇā",.aac,.abl,"ṅasi")] ∧
    derive .sg ⟨.axis .dakshina,.abl,.place,some .near,.ordinary⟩ =
      [("dakṣiṇataḥ",.atasuc,.gen,"ṅas"),("dakṣiṇāt",.aati,.gen,"ṅas")] := by
  exact ⟨rfl,rfl⟩

theorem distance_and_register :
    derive .du ⟨.axis .uttara,.nom,.direction,some .far,.vedic⟩ =
      [("uttarataḥ",.atasuc,.gen,"os"),("uttarāt",.aati,.gen,"os"),
       ("uttarā",.aac,.abl,"bhyām"),("uttarāhi",.aahi,.abl,"bhyām")] ∧
    derive .du ⟨.apara,.nom,.direction,some .far,.vedic⟩ =
      [("paścāt",.aati,.gen,"os"),("paśca",.shortA,.gen,"os"),("paścā",.longA,.gen,"os")] ∧
    derive .du ⟨.apara,.nom,.direction,some .far,.ordinary⟩ =
      [("paścāt",.aati,.gen,"os")] := by
  exact ⟨rfl,rfl,rfl⟩

theorem silent_and_blocked :
    derive .pl ⟨.ancFinal,.loc,.direction,none,.ordinary⟩ =
      [("prāk",.luk,.abl,"bhyas")] ∧
    derive .sg ⟨.axis .dakshina,.loc,.time,some .far,.ordinary⟩ = [] ∧
    derive .sg ⟨.axis .uttara,.acc,.place,some .near,.vedic⟩ = [] := by
  exact ⟨rfl,rfl,rfl⟩

end Panini.Whole.DirectionWord
