import Panini.Certified.Habitual
import Panini.Certified.KrtQualifications
import Panini.Certified.Relations
import Panini.Certified.Tense

/-!
# Present agent proposals across the boundary at 3.2.134

For one participant of one action, enumerate the marked proposals of
3.2.130–154. Each row gives the word in reading order and, where required,
the particular disposition, custom or excellence that supports it.
A single predication can support several of these independently. Its other
readings, e.g. motion, still condition the lexical rules. Śatṛ here is
independent of that qualification and of a finite pada choice.

Agency comes from the participant dependency graph (ordinary kartṛ only).
Time spans refer to this predication. The stem key, preceding elements
(nearest first), senses, Vedic register, principals of the sacrifice,
transitivity, sounds without markers and marker accents are analyzed
evidence as in Certified.Habitual. No inference of them from text.
We stop at marked proposals, with the nasal loss of 142, both yuc
prohibitions and the particular priority for alaṃkṛñ in Habitual.allowYuc.
In particular tṛn is still a proposal. Other competition, later affixes,
marker deletion, inflection and sandhi are outside the result.

Local readings and examples follow Certified.Habitual (Kāśikā and
Padamañjarī, especially 130, 132, 134, 141–142 and 148–154) and
Certified.KrtQualifications (Bālamanoramā on Vedic bhū at 138).
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.138.htm
-/

namespace Panini.Whole.CustomaryAgent
open Certified Habitual

structure Event where
  scene : Batch.B015.Scene
  person : Nat
  time : Tense.Calendar
  stem : Stem
  front : List Prior := []
  readings : List Reading
  principals : List Nat := []
  vedic : Bool := false
  sounds : List Segment
  markers : List Accent := []
  transitive : Bool

def Agent (x : Event) := Relations.Principal x.scene x.person
def Current (x : Event) := Tense.Present x.time ∧ Agent x
def Qualified (x : Event) := Current x ∧
  (.disposition ∈ x.readings ∨ .custom ∈ x.readings ∨ .excellence ∈ x.readings)

def independent (x : Event) := Relations.agentRun ⟨x.scene,x.person,[.kartr]⟩

theorem independent_iff (x : Event) : independent x = true ↔ Agent x := by
  simp [independent, Relations.exactAgent.iff_spec, Relations.agentSpec, Agent]

def base (x : Event) : Query :=
  {stem := x.stem, front := x.front, readings := x.readings, vedic := x.vedic,
   present := Tense.going x.time, role := if independent x then .agent else .other,
   result := .give []}

def test (x : Event) (k : String) : Query :=
  {base x with result := .give (attach (base x) k)}

theorem direct_test (x : Event) (k : String) : Direct (test x k) k ↔ Current x := by
  have h : Takes (test x k) k := (takes_iff ..).mp rfl
  rw [Direct, and_iff_left h]
  cases e : independent x <;>
    simp [Actor, test, base, Current, Tense.going_iff, ← independent_iff, e]

theorem licensed_test (x : Event) (k : String) :
    Licensed (test x k) k ↔ Qualified x := by
  have h : Takes (test x k) k := (takes_iff ..).mp rfl
  rw [Licensed, and_iff_left h]
  cases e : independent x <;>
    simp [Relevant, Typical, test, base, Qualified, Current, Tense.going_iff,
      ← independent_iff, e, and_assoc]

/-! The same person must be independent in the action and, at suñ,
one of the principals for whom the pressing is performed. -/

def Special (x : Event) :=
  ((x.stem = .root "iṅ" ∨ x.stem = .derived "dhṛ" "ṇic") ∧ .easyForAgent ∈ x.readings) ∨
  (x.stem = .root "dviṣ" ∧ .enemy ∈ x.readings) ∨
  (x.stem = .root "suñ" ∧ .sacrifice ∈ x.readings ∧ x.person ∈ x.principals) ∨
  (x.stem = .root "arh" ∧ .praise ∈ x.readings)

def shatr (x : Event) :=
  let q := test x "śatṛ"
  effortless q || enmity q || sacrifice ⟨q,x.person,x.principals⟩ || praise q

theorem shatr_iff (x : Event) : shatr x = true ↔ Special x ∧ Current x := by
  simp only [shatr, Bool.or_eq_true, exactEffortless.iff_spec, exactEnmity.iff_spec,
    exactSacrifice.iff_spec, exactPraise.iff_spec, Effortless, Enmity, Sacrifice,
    Praise, direct_test, Special, or_and_right, or_assoc, and_assoc]
  rfl

/-! At the entrance to 135, ask 134 which individual readings can
support the following group. Applying it only to the whole bundle
would incorrectly label motion or anger as a ground whenever, for
example, custom was present too. -/

def retain (x : Event) (r : Reading) :=
  let q := {test x "tṛn" with readings := [r]}
  scope ⟨3,2,135,[q],[q]⟩

def Ground (x : Event) (r : Reading) :=
  r ∈ x.readings ∧ (r = .disposition ∨ r = .custom ∨ r = .excellence)

def grounds (x : Event) := x.readings.filter (retain x)

theorem grounds_iff (x : Event) (r : Reading) :
    r ∈ grounds x ↔ Agent x ∧ Ground x r := by
  rw [grounds,List.mem_filter]
  simp only [retain,exactScope.iff_spec,ScopeSpec,Retained]
  cases e : independent x <;>
    simp [Relevant, Typical, test, base, Ground, ← independent_iff, e,
      eq_comm (a := r), and_comm, and_left_comm, and_assoc]

/-! The adjusted body belongs just to the ghinuṇ word of rañj. -/

def ghinTest (x : Event) : Query :=
  if x.stem == .root "rañj" then
    {base x with result := .give (assemble (base x) (.adjusted x.stem (String.mk ("rañj".toList.erase 'ñ'))) "ghinuṇ")}
  else test x "ghinuṇ"

theorem extended_iff (x : Event) :
    extended (ghinTest x) = true ↔ Sets142 (base x) ∧ Qualified x := by
  rw [exactExtended.iff_spec, Extended]
  have key : (ghinTest x).stem = x.stem := by
    unfold ghinTest
    split <;> rfl
  have prior : (ghinTest x).front = x.front := by
    unfold ghinTest
    split <;> rfl
  have same : Sets142 (ghinTest x) ↔ Sets142 (base x) := by
    simp only [Sets142,key,prior,base]
  rw [same,key]
  by_cases h : x.stem = .root "rañj"
  · have body : ∃ xs, (ghinTest x).result = .give xs ∧
        Formation (ghinTest x) (.adjusted (ghinTest x).stem "raj") "ghinuṇ" xs := by
      refine ⟨_,?_,(formation_iff ..).mpr rfl⟩
      rw [ghinTest,if_pos (beq_iff_eq.mpr h)]
      rfl
    have p : Changed (ghinTest x) "raj" "ghinuṇ" ↔ Qualified x := by
      rw [Changed,and_iff_left body,ghinTest,if_pos (beq_iff_eq.mpr h)]
      cases e : independent x <;>
        simp [Relevant, Typical, base, Qualified, Current, Tense.going_iff,
          ← independent_iff, e, and_assoc]
    simp [h,p]
  · rw [ghinTest,if_neg (mt beq_iff_eq.mp h)]
    simp [h,licensed_test]

/-! All four sources of yuc propose the same word. Reconstruct that
word under block to ask both prohibitions about precisely this proposal.
The final relation needs only a sound condition, a lexical exclusion
and the competing adornment construction. -/

def ySite (x : Event) : Yuc :=
  ⟨test x "yuc",x.sounds,x.markers,x.transitive⟩

def against (x : Event) : Yuc :=
  ⟨{base x with result := .block (attach (base x) "yuc")},x.sounds,x.markers,x.transitive⟩

def Basis (x : Event) :=
  (x.transitive = false ∧ (.motion ∈ x.readings ∨ .sound ∈ x.readings)) ∨
  ((∃ c rest, x.sounds = Segment.consonant c :: rest) ∧
    .low ∈ x.markers ∧ x.transitive = false) ∨
  x.stem ∈ ten ∨ (.anger ∈ x.readings ∨ .adornment ∈ x.readings)

def EndsY (x : Event) := ∃ xs, x.sounds = xs ++ [.consonant "y"]
def Exempt (x : Event) :=
  x.stem = .root "sūd" ∨ x.stem = .root "dīp" ∨ x.stem = .root "dīkṣ"
def Ornament (x : Event) :=
  x.front = [.word "alam"] ∧ x.stem = .root "kṛñ" ∧ .adornment ∈ x.readings

def OpenYuc (x : Event) := Basis x ∧ ¬ EndsY x ∧ ¬ Exempt x ∧ ¬ Ornament x

theorem basis_iff (x : Event) :
    positive (ySite x) = true ↔ Basis x ∧ Qualified x := by
  simp only [positive,Bool.or_eq_true,exactMotion.iff_spec,exactMarked.iff_spec,
    exactTen.iff_spec,exactFeeling.iff_spec,MotionSpec,MarkedSpec,TenSpec,FeelingSpec,
    ySite,licensed_test,Basis,ten,List.mem_cons,List.not_mem_nil,or_false,
    or_and_right,and_assoc,or_assoc]
  rfl

theorem against_iff (x : Event) : Prohibition (against x) ↔ Basis x ∧ Qualified x := by
  rw [← veto_iff]
  exact basis_iff x

theorem vetoes (x : Event) :
    (yFinal (against x) = true ↔ EndsY x ∧ Basis x ∧ Qualified x) ∧
    (excluded (against x) = true ↔ Exempt x ∧ Basis x ∧ Qualified x) := by
  rw [exactYFinal.iff_spec,exactExcluded.iff_spec,ExcludedSpec,against_iff]
  exact ⟨Iff.rfl,Iff.rfl⟩

def rival (x : Event) :=
  x.front == [.word "alam"] && x.stem == .root "kṛñ" &&
    x.readings.contains .adornment && ishnu (test x "iṣṇuc")

theorem rival_iff (x : Event) : rival x = true ↔ Ornament x ∧ Qualified x := by
  simp only [rival,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem,
    exactIshnu.iff_spec,licensed_test,Ornament,and_assoc]
  constructor
  · exact fun ⟨p,s,r,_,q⟩ => ⟨p,s,r,q⟩
  · exact fun ⟨p,s,r,q⟩ => ⟨p,s,r,.inl ⟨.inl p,s⟩,q⟩

theorem allowed_iff (x : Event) :
    allowYuc (ySite x) = true ↔ OpenYuc x ∧ Qualified x := by
  change (positive (ySite x) && !yFinal (against x) && !excluded (against x) &&
    !rival x) = true ↔ _
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, basis_iff, (vetoes x).1,
    (vetoes x).2, rival_iff, OpenYuc]
  constructor
  · rintro ⟨⟨⟨⟨b,q⟩,y⟩,e⟩,r⟩
    exact ⟨⟨b,fun h => y ⟨h,b,q⟩,fun h => e ⟨h,b,q⟩,fun h => r ⟨h,q⟩⟩,q⟩
  · rintro ⟨⟨b,y,e,r⟩,q⟩
    exact ⟨⟨⟨⟨b,q⟩,fun h => y h.1⟩,fun h => e h.1⟩,fun h => r h.1⟩

/-! Each lexical condition below is independent of a proposed output.
The two long lists of exact preverb combinations can reuse the local
relations on a citation containing only the lexical key and priors. -/

def citation (x : Event) : Query :=
  {stem := x.stem, front := x.front, result := .give []}

def IshnuHost (x : Event) :=
  IshnuRoots (citation x) ∨
  (x.vedic = true ∧
    ((∃ r, x.stem = .derived r "ṇic") ∨ (∃ r, x.stem = .derived r "ṇiṅ"))) ∨
  (x.vedic = true ∧ x.stem = .root "bhū")

def GhinHost (x : Event) :=
  Sets142 (citation x) ∨
  x.stem ∈ eight ∨
  (WithPreverb (citation x) "vi" ∧ x.stem ∈ viSet) ∨
  ((WithPreverb (citation x) "apa" ∨ WithPreverb (citation x) "vi") ∧
    x.stem = .root "laṣ") ∨
  (WithPreverb (citation x) "pra" ∧ x.stem ∈ praSet)

def VuHost (x : Event) :=
  ((x.front = [.upa "vi"] ∧ x.stem = .derived "naś" "ṇic") ∨
   (x.front = [.upa "pari"] ∧ (x.stem = .root "kṣip" ∨ x.stem = .root "raṭ" ∨
       x.stem = .derived "vad" "ṇic")) ∨
   (x.front = [.upa "ā",.upa "vi"] ∧ x.stem = .root "bhāṣ") ∨
   x.stem = .root "nind" ∨ x.stem = .root "hiṃs" ∨ x.stem = .root "kliś.afflict" ∨
   x.stem = .root "kliś.obstruct" ∨ x.stem = .root "khād" ∨
   x.stem = .derived "asū" "yak") ∨
  ((∃ p, Prior.upa p ∈ x.front) ∧
    (x.stem = .derived "div.play" "ṇic" ∨ x.stem = .derived "div.coo" "ṇic" ∨
      x.stem = .root "kruś"))

inductive Suffix where
  | trn | ishnu | gsnu | knu | ghin | vu | yuc | uka
  deriving DecidableEq

def Suffix.key : Suffix → String
  | .trn => "tṛn" | .ishnu => "iṣṇuc" | .gsnu => "gsnu" | .knu => "knu"
  | .ghin => "ghinuṇ" | .vu => "vuñ" | .yuc => "yuc" | .uka => "ukañ"

def Host (x : Event) : Suffix → Prop
  | .trn => True
  | .ishnu => IshnuHost x
  | .gsnu => x.stem ∈ gsnuBases
  | .knu => x.stem ∈ knuBases
  | .ghin => GhinHost x
  | .vu => VuHost x
  | .yuc => OpenYuc x
  | .uka => x.stem ∈ ukaSet

def offer (x : Event) : Suffix → Bool
  | .trn => grant (test x "tṛn") "tṛn"
  | .ishnu =>
    let q := test x "iṣṇuc"
    ishnu q || vedicIshnu q || KrtQualifications.becoming q
  | .gsnu => listed (test x "gsnu") gsnuBases "gsnu"
  | .knu => listed (test x "knu") knuBases "knu"
  | .ghin =>
    let q := test x "ghinuṇ"
    extended (ghinTest x) || listed q eight "ghinuṇ" || governed q ["vi"] viSet ||
      governed q ["apa","vi"] [.root "laṣ"] || governed q ["pra"] praSet
  | .vu => vu (test x "vuñ") || withUpa (test x "vuñ")
  | .yuc => allowYuc (ySite x)
  | .uka => listed (test x "ukañ") ukaSet "ukañ"

-- connects: Panini.Certified.Habitual | Panini.Certified.KrtQualifications | offer_iff | Vedic unextended bhū and the two ṇi derivations join the lexical iṣṇuc proposals for the same qualified agent.
theorem offer_iff (x : Event) (a : Suffix) :
    offer x a = true ↔ Host x a ∧ Qualified x := by
  cases a with
  | trn =>
    rw [offer,exactGeneral.iff_spec,Host,true_and]
    exact licensed_test x "tṛn"
  | ishnu =>
    simp only [offer,Bool.or_eq_true,exactIshnu.iff_spec,exactVedicIshnu.iff_spec,
      KrtQualifications.exactBecoming.iff_spec,VedicIshnuSpec,KrtQualifications.Becoming,
      licensed_test,Host,IshnuHost,or_and_right,or_assoc,and_assoc]
    rfl
  | gsnu =>
    rw [offer,exactGsnu.iff_spec,licensed_test]
    simp only [Host,gsnuBases,List.mem_cons,List.not_mem_nil,or_false]
    rfl
  | knu =>
    rw [offer,exactKnu.iff_spec,licensed_test]
    simp only [Host,knuBases,List.mem_cons,List.not_mem_nil,or_false]
    rfl
  | ghin =>
    simp only [offer,Bool.or_eq_true,extended_iff,exactEight.iff_spec,
      exactVi.iff_spec,exactDesire.iff_spec,exactPra.iff_spec,EightSpec,licensed_test]
    simp only [Host,GhinHost,eight,viSet,praSet,List.mem_cons,List.not_mem_nil,or_false,
      or_and_right,or_assoc,and_assoc]
    rfl
  | vu =>
    simp only [offer,Bool.or_eq_true,exactVu.iff_spec,exactWithUpa.iff_spec,
      VuSpec,WithUpaSpec,licensed_test,Host,VuHost,or_and_right,and_assoc]
    rfl
  | yuc => exact allowed_iff x
  | uka =>
    rw [offer,exactUka.iff_spec,UkaSpec,licensed_test]
    simp only [Host,ukaSet,List.mem_cons,List.not_mem_nil,or_false]
    rfl

def choices (x : Event) :=
  [Suffix.trn,.ishnu,.gsnu,.knu,.ghin,.vu,.yuc,.uka].filter (offer x)

theorem choices_iff (x : Event) (a : Suffix) :
    a ∈ choices x ↔ Host x a ∧ Qualified x := by
  rw [choices,List.mem_filter,offer_iff]
  exact and_iff_right (by cases a <;> decide)

/-! Read the marked word off the retained positive proposal. The specification
instead parses its right edge, including the radical and every prior. -/

def emit (x : Event) (a : Suffix) :=
  match (if a == .ghin then ghinTest x else test x a.key).result with
  | .give w => w
  | .block _ => []

def Radical (x : Event) (a : Suffix) :=
  if a = .ghin ∧ x.stem = .root "rañj" then Part.adjusted x.stem "raj" else .base x.stem

def Shape (x : Event) (a : Suffix) (w : List Part) :=
  w.reverse = .krt a.key :: Radical x a :: x.front.map Part.prior

theorem shape_iff (x : Event) (a : Suffix) (w : List Part) :
    w = emit x a ↔ Shape x a w := by
  change _ ↔ Formation (base x) (Radical x a) a.key w
  rw [formation_iff]
  by_cases ha : a = .ghin
  · subst a
    rw [emit,if_pos (beq_iff_eq.mpr (rfl : Suffix.ghin = .ghin)),ghinTest,Radical]
    by_cases h : x.stem = .root "rañj"
    · rw [if_pos (beq_iff_eq.mpr h),if_pos ⟨rfl,h⟩]
      rfl
    · rw [if_neg (mt beq_iff_eq.mp h),if_neg (fun p => h p.2)]
      rfl
  · rw [emit,if_neg (mt beq_iff_eq.mp ha),Radical,if_neg (fun p => ha p.1)]
    rfl

def run (x : Event) : List (Option Reading × List Part) :=
  (if shatr x then [(none,attach (base x) "śatṛ")] else []) ++
  (choices x).flatMap fun a => (grounds x).map fun r => (some r,emit x a)

def Derives (x : Event) (reason : Option Reading) (w : List Part) :=
  Current x ∧
  ((reason = none ∧ Special x ∧
    w.reverse = .krt "śatṛ" :: .base x.stem :: x.front.map Part.prior) ∨
   ∃ r a, reason = some r ∧ Ground x r ∧ Host x a ∧ Shape x a w)

theorem qualify {x : Event} {r : Reading} (c : Current x) (g : Ground x r) :
    Qualified x := by
  rcases g with ⟨hr,h|h|h⟩ <;> subst r
  · exact ⟨c,.inl hr⟩
  · exact ⟨c,.inr (.inl hr)⟩
  · exact ⟨c,.inr (.inr hr)⟩

-- connects: Panini.Certified.Relations | Panini.Certified.Habitual | run_iff | The same participant must pass the independence test, the sponsor test at suñ and the applicable semantic restrictions.
theorem run_iff (x : Event) (reason : Option Reading) (w : List Part) :
    (reason,w) ∈ run x ↔ Derives x reason w := by
  have directShape :
      w = attach (base x) "śatṛ" ↔
      w.reverse = .krt "śatṛ" :: .base x.stem :: x.front.map Part.prior :=
    (formation_iff (base x) (.base x.stem) "śatṛ" w).symm
  simp only [run,List.mem_append,List.mem_ite_nil_right,List.mem_singleton,Prod.mk.injEq,
    shatr_iff,directShape,List.mem_flatMap,List.mem_map,choices_iff,grounds_iff]
  constructor
  · rintro (⟨⟨s,c⟩,e,d⟩ | ⟨a,⟨l,q⟩,r,⟨_,g⟩,e,f⟩)
    · exact ⟨c,.inl ⟨e,s,d⟩⟩
    · exact ⟨q.1,.inr ⟨r,a,e.symm,g,l,(shape_iff ..).mp f.symm⟩⟩
  · rintro ⟨c,⟨e,s,d⟩|⟨r,a,e,g,l,f⟩⟩
    · exact .inl ⟨⟨s,c⟩,e,d⟩
    · exact .inr ⟨a,⟨l,qualify c g⟩,r,⟨c.2,g⟩,e.symm,((shape_iff ..).mpr f).symm⟩

/-- The direct route needs no qualifying reading. Every such reading
on a current agent, however, at least yields the general tṛn proposal. -/
theorem progress (x : Event) :
    run x ≠ [] ↔ Current x ∧ (Special x ∨ ∃ r, Ground x r) := by
  have nonempty : run x ≠ [] ↔ ∃ t, t ∈ run x := by
    cases run x with
    | nil => simp
    | cons y ys => exact iff_of_true (by simp) ⟨y,List.mem_cons_self⟩
  rw [nonempty]
  constructor
  · rintro ⟨⟨r,w⟩,h⟩
    obtain ⟨c,⟨_,s,_⟩|⟨u,_,_,g,_⟩⟩ := (run_iff ..).mp h
    · exact ⟨c,.inl s⟩
    · exact ⟨c,.inr ⟨u,g⟩⟩
  · rintro ⟨c,s|⟨r,g⟩⟩
    · exact ⟨(none,attach (base x) "śatṛ"),(run_iff ..).mpr
        ⟨c,.inl ⟨rfl,s,(formation_iff ..).mpr rfl⟩⟩⟩
    · exact ⟨(some r,emit x .trn),(run_iff ..).mpr
        ⟨c,.inr ⟨r,.trn,rfl,g,trivial,(shape_iff ..).mp rfl⟩⟩⟩

def priors : List Part → Option (List Prior)
  | [] => some []
  | .prior p :: ps => (priors ps).map (p :: ·)
  | _ => none

theorem priors_map (ps : List Prior) : priors (ps.map Part.prior) = some ps := by
  induction ps with
  | nil => rfl
  | cons p ps h => simp [priors,h]

/-- Recover lexical data from the positive word alone. This is a
projection on marked words, without a grammaticality claim on its own. -/
def recover (w : List Part) : Option (Stem × List Prior × String) :=
  match w.reverse with
  | .krt a :: .base s :: ps | .krt a :: .adjusted s _ :: ps =>
    (priors ps).map fun front => (s,front,a)
  | _ => none

theorem reads {x : Event} {r : Option Reading} {w : List Part}
    (h : (r,w) ∈ run x) :
    ∃ k, recover w = some (x.stem,x.front,k) ∧ (k = "śatṛ" ↔ r = none) := by
  obtain ⟨_,⟨e,_,f⟩|⟨_,a,e,_,_,f⟩⟩ := (run_iff ..).mp h
  · exact ⟨"śatṛ",by simp [recover,f,priors_map],iff_of_true rfl e⟩
  · refine ⟨a.key,?_,iff_of_false (by cases a <;> decide) (by simp [e])⟩
    rw [recover,f,Radical]
    by_cases h : a = .ghin ∧ x.stem = .root "rañj" <;> simp [h,priors_map]

theorem unambiguous_base {x y : Event} {r s : Option Reading} {w : List Part}
    (p : (r,w) ∈ run x) (q : (s,w) ∈ run y) :
    x.stem = y.stem ∧ x.front = y.front ∧ (r = none ↔ s = none) := by
  obtain ⟨a,ha,u⟩ := reads p
  obtain ⟨b,hb,v⟩ := reads q
  obtain ⟨e,f,rfl⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans hb))
    |>.imp_right Prod.mk.inj
  exact ⟨e,f,u.symm.trans v⟩

/-! Controls based on the local study, soma, ornament, knūy and dīp
examples. The participant IDs and time spans here are synthetic. -/

private def pressing : Event :=
  {scene := {participants := [1,2,3],controls := [(1,3)]}, person := 2,
   time := ⟨12,6,7,⟨11,none⟩,[]⟩, stem := .root "suñ",
   principals := [1,2], readings := [.sacrifice],
   sounds := [.consonant "s",.vowel "u"], transitive := true}

private def study : Event :=
  {pressing with
    stem := .root "iṅ", front := [.upa "adhi"], readings := [.easyForAgent],
    sounds := [.vowel "i"], principals := []}

theorem direct_controls :
    run pressing = [(none,[.base (.root "suñ"),.krt "śatṛ"])] ∧
    run {pressing with principals := [1]} = [] ∧
    run {pressing with person := 3, principals := [1,3]} = [] ∧
    run study = [(none,[.prior (.upa "adhi"),.base (.root "iṅ"),.krt "śatṛ"])] ∧
    run {study with readings := [.ability]} = [] ∧
    run {study with time := {study.time with more := [⟨5,some 2⟩]}} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private def ornament : Event :=
  {pressing with
    stem := .root "kṛñ", front := [.word "alam"],
    readings := [.excellence,.adornment], sounds := [.consonant "k",.vowel "ṛ"],
    principals := []}

private def knuy : Event :=
  {pressing with
    stem := .root "knūy", readings := [.disposition,.sound],
    sounds := [.consonant "k",.consonant "n",.vowel "ū",.consonant "y"],
    markers := [.low], transitive := false, principals := []}

private def dip : Event :=
  {knuy with
    stem := .root "dīp", readings := [.custom],
    sounds := [.consonant "d",.vowel "ī",.consonant "p"]}

theorem suppression :
    feelings (ySite ornament) = true ∧
    run ornament =
      [(some .excellence,[.prior (.word "alam"),.base (.root "kṛñ"),.krt "tṛn"]),
       (some .excellence,[.prior (.word "alam"),.base (.root "kṛñ"),.krt "iṣṇuc"])] ∧
    motion (ySite knuy) = true ∧ marked (ySite knuy) = true ∧
    choices knuy = [.trn] ∧ excluded (against dip) = true ∧ choices dip = [.trn] ∧
    excluded (against {dip with markers := []}) = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def desire : Event :=
  {pressing with
    stem := .root "laṣ", front := [.upa "apa"], readings := [.custom],
    sounds := [.consonant "l",.vowel "a",.consonant "ṣ"], principals := []}

private def color : Event :=
  {desire with
    stem := .root "rañj", front := [],
    sounds := [.consonant "r",.vowel "a",.consonant "ñ",.consonant "j"]}

private def become : Event :=
  {dip with stem := .root "bhū", sounds := [.consonant "bh",.vowel "ū"], markers := []}

theorem overlaps :
    choices desire = [.trn,.ghin,.yuc,.uka] ∧
    choices {desire with front := []} = [.trn,.yuc,.uka] ∧
    choices become = [.trn,.gsnu,.uka] ∧
    choices {become with vedic := true} = [.trn,.ishnu,.gsnu,.uka] ∧
    run color =
      [(some .custom,[.base (.root "rañj"),.krt "tṛn"]),
       (some .custom,[.adjusted (.root "rañj") "raj",.krt "ghinuṇ"])] ∧
    grounds {knuy with readings := [.custom,.sound,.disposition]} = [.custom,.disposition] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/- Distinguish preverb matching on the whole combination at 142
and 146 from the unrestricted root at 140. The second pair of
probes varies transitivity while keeping the motion reading. -/
private def throwing : Event :=
  {desire with
    stem := .root "kṣip", front := [.upa "pari"],
    sounds := [.consonant "k",.consonant "ṣ",.vowel "i",.consonant "p"]}

private def moving : Event :=
  {become with
    stem := .root "cal", readings := [.custom,.motion],
    sounds := [.consonant "c",.vowel "a",.consonant "l"]}

theorem context_changes :
    choices throwing = [.trn,.knu,.ghin,.vu] ∧
    choices {throwing with front := [.upa "pari",.upa "sam"]} = [.trn,.knu] ∧
    choices moving = [.trn,.yuc] ∧
    choices {moving with transitive := true} = [.trn] ∧
    run {study with readings := [.easyForAgent,.custom]} =
      [(none,[.prior (.upa "adhi"),.base (.root "iṅ"),.krt "śatṛ"]),
       (some .custom,[.prior (.upa "adhi"),.base (.root "iṅ"),.krt "tṛn"])] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.CustomaryAgent
