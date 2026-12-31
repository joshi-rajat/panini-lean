import Panini.Certified.Habitual
import Panini.Certified.Tense
import Panini.Derivation.Desiderative
import Panini.Whole.EmptyWitness
import Panini.Whole.FinalCluster
import Panini.Whole.HardenStem

/-!
# What becomes of the j of najiṅ?

Desiderative.resumed stops at svapnaj and tṛṣṇaj. Here the input to
3.2.172 is an unprefixed primary root with its own temporal spans,
predicated readings and role. Require ordinary agency in this study.
The Vedic restriction of 3.2.170–171 has ended. The dhṛṣ supplement is
outside the sūtra query. Use the earlier study for the actual spelling
with its protected ṛ, internal ṇatva and recitational i removed.

Given masculine nominative, derive the column from cardinality. Only
singular and dual, ordinary endings in either register. The singleton
s is lost after j. The resulting j belongs to the suffix, so the
root-specific ṣ operation does not take precedence over the velar
change. In the dual the same j stands before au, neither at pada end
nor before jhal. No later test uses the internal nasal in deciding
the edge. We reuse the normalized stem without attributing its ṇ to a
step earlier than 8.2. Return the left word at pause or before p or b
in contact. The other word is supplied in Sound, ignoring quantity.
No pitch, optional copying, special Vedic endings, other kṛts or case
assignment. The calendar is for the disposition, not a matrix verb.

Kāśikā on 3.2.134 and 172 gives svapnak and tṛṣṇak. Nyāsa on 172
explains the ṅ, i, velar and optional voiceless outcomes. Bālamanoramā
has svapnag and svapnajau. Bhaṭṭikāvya 7.25 and Mallinātha's analysis
give svapnak before prasādena. The b contact and tṛṣṇajau are model
predictions. We use the project numbering for vāvasāne.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/nyAsaH/03/
* https://akshara.ru/sutraani/3/2/172
* https://vishvasa.github.io/rAmAyaNam/kAvyam/padyam/bhaTTiH/sarva-prastutiH/07/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.30.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.39.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.56.htm
-/

namespace Panini.Whole.SleepKrt
open Batch Certified Derivation
open B063 (Count)
open B126 (Form Phone)
open FinalLoss (Edge text)

structure Input where
  root : String
  spans : Tense.Calendar
  readings : List Habitual.Reading
  role : Habitual.Role := .agent
  vedic : Bool := false
  count : Nat
  right : List Sound := []

def question (x : Input) : Habitual.Query :=
  {stem := .root x.root, present := Tense.going x.spans, role := x.role,
   readings := x.readings, vedic := x.vedic,
   result := .give [.base (.root x.root),.krt "najiṅ"]}

def license (x : Input) :=
  x.role == .agent && Habitual.listed (question x) [.root "svap",.root "tṛṣ"] "najiṅ"

def Qualified (x : Input) :=
  x.role = .agent ∧ (x.root = "svap" ∨ x.root = "tṛṣ") ∧ Tense.Present x.spans ∧
  (.disposition ∈ x.readings ∨ .custom ∈ x.readings ∨ .excellence ∈ x.readings)

-- connects: Panini.Certified.Tense | Panini.Certified.Habitual | license_iff | Every temporal alternative must cover now for the root to take najiṅ under one of the three readings.
theorem license_iff (x : Input) : license x = true ↔ Qualified x := by
  have t : Habitual.Takes (question x) "najiṅ" := (Habitual.takes_iff ..).mp rfl
  rw [license,Bool.and_eq_true,beq_iff_eq,Qualified]
  apply and_congr_right
  intro agent
  rw [Habitual.exactSleep.iff_spec,Habitual.Licensed,and_iff_left t]
  simp [question,Habitual.Relevant,Habitual.Typical,agent,Tense.going_iff]

/-- Single-character tokens suffice for the two output stems. Absence
of an analysis or an empty spelling blocks the handoff. -/
def inspect (s : String) : Option Edge := do
  let tip :: body := s.data.reverse | none
  let last ← Grammar.Phonemes.token? [tip]
  let left ← body.reverse.mapM (fun c => Grammar.Phonemes.token? [c])
  return ⟨left.map Grammar.Phonemes.to126,Grammar.Phonemes.to126 last⟩

def material (x : Input) : Option Edge := do
  guard (license x)
  let cited := Desiderative.forms AgentNoun.reference x.vedic (B047.simple x.root)
  let y ← cited.find? (fun a => a.1 == .second .najing)
  inspect y.2

def lead (r : String) : Form :=
  if r = "svap" then [.p .s,.p .v,.p .a,.p .p,.p .n,.p .a]
  else [.p .t,.p .«ṛ»,.p .«ṣ»,.p .«ṇ»,.p .a]

def stem (r : String) : Edge := ⟨lead r,.p .j⟩

-- connects: Panini.Certified.Habitual | Panini.Derivation.Desiderative | material_iff | Only a qualified reading reaches the two earlier stems, including the dental versus retroflex contrast in the very material sent to inflection.
theorem material_iff (x : Input) (e : Edge) :
    material x = some e ↔ Qualified x ∧ e = stem x.root := by
  by_cases h : Qualified x
  · have eq : material x = some (stem x.root) := by
      simp only [material,(license_iff x).mpr h,guard,↓reduceIte,Option.bind_eq_bind,
        Option.pure_def,Option.some_bind]
      rcases h.2.1 with a|a
      · rw [a,(Desiderative.resumed x.vedic).1]
        rfl
      · rw [a,(Desiderative.resumed x.vedic).2.1]
        rfl
    rw [eq,Option.some.injEq,and_iff_right h,eq_comm]
  · have no : license x ≠ true := mt (license_iff x).mp h
    simp [material,h,guard,no]
    exact nofun

/-! A seam contains the actual residue, not the requested cardinality. -/

def Onset (r : List Sound) :=
  r = [] ∨ (∃ t, r = .p :: t) ∨ ∃ t, r = .b :: t

def supported (r : List Sound) := [none,some Sound.p,some Sound.b].contains r.head?

theorem supported_iff (r : List Sound) : supported r ↔ Onset r := by
  cases r <;> simp [supported,Onset]

def residue (e : Edge) (n : Count) : Form :=
  if LexicalChanges.loss68 (FinalLoss.ending e n) then [] else FinalLoss.suffix n

-- connects: Panini.Whole.EmptyWitness | Panini.Certified.LexicalChanges | exposure | The consonant alone suffices for su loss, while neither the technical ending nor the surviving vowel of the dual permits it.
theorem exposure (e : Edge) (hj : e.last = .p .j) :
    residue e .sg = [] ∧ residue e .du = [.p .au] := by
  have sg := (EmptyWitness.drops_iff e).mpr (by rw [hj]; decide)
  have du : LexicalChanges.loss68 (FinalLoss.ending e .du) ≠ true := by
    rw [ne_eq,LexicalChanges.exactEnding.iff_spec]
    change ¬LexicalChanges.EndingLoss
      ⟨e.left,e.last,.neither,.other,false,.p .au,[],e.left ++ [e.last]⟩
    simp [LexicalChanges.EndingLoss]
  exact ⟨if_pos sg, (if_neg du).trans rfl⟩

structure Seam where
  base : Edge
  ending : Form
  right : List Sound

def place (x : Input) : Option (Count × Seam) := do
  let e ← material x
  let n ← Integration.NumberCase.number? x.count
  guard (n != .pl && supported x.right)
  return (n,⟨e,residue e n,x.right⟩)

def Domain (x : Input) :=
  Qualified x ∧ Onset x.right ∧ (x.count = 1 ∨ x.count = 2)

def AtNumber (x : Input) (n : Count) :=
  (n = .sg ∧ x.count = 1) ∨ (n = .du ∧ x.count = 2)

def boundary (x : Input) (n : Count) : Seam :=
  ⟨stem x.root,if n = .sg then [] else [.p .au],x.right⟩

def Placed (x : Input) (n : Count) (s : Seam) :=
  Qualified x ∧ Onset x.right ∧ AtNumber x n ∧ s = boundary x n

private theorem numbered (x : Input) (n : Count) :
    (Integration.NumberCase.number? x.count = some n ∧ n ≠ .pl) ↔ AtNumber x n := by
  rw [Nominal.column]
  cases n <;> simp [Nominal.Numbered,AtNumber]

-- connects: Panini.Derivation.Desiderative | Panini.Whole.FinalLoss | place_iff | The shared recovered j meets different marker-stripped nominative residues as a function of cardinality alone.
theorem place_iff (x : Input) (n : Count) (s : Seam) :
    (n,s) ∈ (place x).toList ↔ Placed x n s := by
  have form (n : Count) (hn : AtNumber x n) :
      Seam.mk (stem x.root) (residue (stem x.root) n) x.right = boundary x n := by
    obtain ⟨one,two⟩ := exposure (stem x.root) rfl
    rcases hn with ⟨rfl,_⟩|⟨rfl,_⟩
    · rw [one]; rfl
    · rw [two]; rfl
  have guard_iff (n : Count) :
      (guard (n != .pl && supported x.right) : Option Unit) = some () ↔
        n ≠ .pl ∧ Onset x.right := by
    simp [guard,supported_iff]
  simp only [place,Option.mem_toList,Option.mem_def,Option.bind_eq_bind,Option.bind_eq_some,
    material_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨q,rfl⟩,_,hn,⟨⟩,ok,rfl,rfl⟩
    obtain ⟨np,o⟩ := (guard_iff _).mp ok
    have a := (numbered x _).mp ⟨hn,np⟩
    exact ⟨q,o,a,form _ a⟩
  · rintro ⟨q,o,a,rfl⟩
    obtain ⟨hn,np⟩ := (numbered x n).mpr a
    exact ⟨_,⟨q,rfl⟩,n,hn,(),(guard_iff n).mpr ⟨np,o⟩,rfl,form n a⟩

def inflect : Pass Input Count Seam where
  accepts := Domain
  allows := Placed
  run x := (place x).toList
  checked := place_iff
  progress := by
    intro x
    constructor
    · rintro ⟨q,o,h|h⟩
      · exact ⟨.sg,_,q,o,.inl ⟨rfl,h⟩,rfl⟩
      · exact ⟨.du,_,q,o,.inr ⟨rfl,h⟩,rfl⟩
    · rintro ⟨_,_,q,o,⟨_,h⟩|⟨_,h⟩,_⟩
      · exact ⟨q,o,.inl h⟩
      · exact ⟨q,o,.inr h⟩

/-! Resolve the exposed consonant with no lexical root owner. In the
other branch the surviving au protects the j even before a hard onset. -/

def Ready (s : Seam) :=
  s.base.last = .p .j ∧ (s.ending = [] ∨ s.ending = [.p .au]) ∧ Onset s.right

def ready (s : Seam) :=
  s.base.last == .p .j && (s.ending.isEmpty || s.ending == [.p .au]) && supported s.right

theorem ready_iff (s : Seam) : ready s ↔ Ready s := by
  simp [ready,Ready,supported_iff,and_assoc]

def endSite (s : Seam) : FinalCluster.End :=
  ⟨s.base.left,s.base.last.radical,none⟩

def voiceSite (s : Seam) : ConsonantChoice.Contact :=
  let tip := FinalCluster.resolve (endSite s)
  {x := tip,right := s.right,out := HardenStem.voiced tip}

def edge (s : Seam) : HardenStem.Edge :=
  ⟨s.base.left.map Phone.radical,(voiceSite s).out,s.right⟩

-- connects: Panini.Whole.FinalCluster | Panini.Certified.ConsonantChoice | velar | Without a root-specific ṣ license the exposed palatal gives a velar, and the jaś check operates on that replacement.
theorem velar (s : Seam) (hj : s.base.last = .p .j) :
    ConsonantChoice.finalVoiced (voiceSite s) = true ∧ (edge s).stop = .g := by
  have k : FinalCluster.resolve (endSite s) = .g := by
    apply Eq.symm
    rw [← FinalCluster.realization_iff]
    refine .inr ⟨?_,.inl ⟨.inl rfl,?_⟩⟩
    · rintro ⟨_,_,⟨_,h,_⟩,_⟩
      contradiction
    · rw [← ConsonantChoice.velarize_iff]
      change ConsonantChoice.velarize s.base.last.radical = some .g
      rw [hj]
      rfl
  rw [ConsonantChoice.exactFinalVoiced.iff_spec]
  simp only [edge,voiceSite,k]
  exact ⟨⟨rfl,(ConsonantChoice.voice_iff ..).mp rfl⟩,rfl⟩

def choices (s : Seam) : List Sound :=
  if s.ending.isEmpty then
    if ConsonantChoice.finalVoiced (voiceSite s) then HardenStem.grades (edge s) else []
  else [s.base.last.radical]

def Grade (r : List Sound) (z : Sound) :=
  ((r = [] ∨ ∃ t, r = .b :: t) ∧ z = .g) ∨
  ((r = [] ∨ ∃ t, r = .p :: t) ∧ z = .k)

def Choice (s : Seam) (z : Sound) :=
  (s.ending = [] ∧ Grade s.right z) ∨ (s.ending = [.p .au] ∧ z = .j)

private theorem classes (r : List Sound) (h : Onset r) :
    (HardenStem.Soft r ↔ ∃ t, r = .b :: t) ∧
    (HardenStem.Hard r ↔ ∃ t, r = .p :: t) := by
  rcases h with rfl|⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [HardenStem.Soft,HardenStem.Hard]

-- connects: Panini.Whole.FinalCluster | Panini.Whole.HardenStem | choices_iff | Only the j exposed by ending loss can enter the stop competition. It admits both voices at pause and exactly the matching one at a labial contact.
theorem choices_iff (s : Seam) (h : Ready s) (z : Sound) :
    z ∈ choices s ↔ Choice s z := by
  obtain ⟨j,f,o⟩ := h
  rcases f with a|a
  · obtain ⟨v,k⟩ := velar s j
    obtain ⟨soft,hard⟩ := classes s.right o
    simp only [choices,a,List.isEmpty_nil,if_true,v,HardenStem.grades_iff,
      HardenStem.Grade,k,show (edge s).right = s.right from rfl,soft,hard,
      show HardenStem.unvoice .g = .k from rfl]
    simp [Choice,a,Grade]
  · simp [choices,a,j,Choice,B126.Phone.radical]

def written (s : Seam) (z : Sound) := text (s.base.left ++ .p z :: s.ending)

def finish (s : Seam) :=
  if ready s then (choices s).map (fun z => (z,written s z)) else []

def Audible (s : Seam) (z : Sound) (w : String) :=
  Ready s ∧ Choice s z ∧ w = written s z

theorem finish_iff (s : Seam) (z : Sound) (w : String) :
    (z,w) ∈ finish s ↔ Audible s z w := by
  by_cases h : Ready s
  · simp [finish,ready_iff,h,Audible,choices_iff s h,eq_comm (a := w)]
    exact ⟨fun ⟨_,c,rfl,e⟩ => ⟨c,e⟩,fun ⟨c,e⟩ => ⟨z,c,rfl,e⟩⟩
  · simp [finish,ready_iff,h,Audible]

def pronounce : Pass Seam Sound String where
  accepts := Ready
  allows := Audible
  run := finish
  checked := finish_iff
  progress := by
    intro s
    constructor
    · intro h
      suffices ∃ z, Choice s z by
        obtain ⟨z,k⟩ := this
        exact ⟨z,_,h,k,rfl⟩
      rcases h.2.1 with a|a
      · rcases h.2.2 with r|r|r
        · exact ⟨.g,.inl ⟨a,.inl ⟨.inl r,rfl⟩⟩⟩
        · exact ⟨.k,.inl ⟨a,.inr ⟨.inr r,rfl⟩⟩⟩
        · exact ⟨.g,.inl ⟨a,.inl ⟨.inr r,rfl⟩⟩⟩
      · exact ⟨.j,.inr ⟨a,rfl⟩⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem feeds : inflect.Feeds pronounce := by
  intro x n s h
  change Placed x n s at h
  obtain ⟨_,o,_,rfl⟩ := h
  exact ⟨rfl,by cases n <;> simp [boundary],o⟩

def grammar := inflect.chain pronounce feeds

-- connects: Panini.Certified.Habitual | Panini.Whole.HardenStem | trace_iff | A live najiṅ analysis controls which nominative exposes the stem to pausal variation or obligatory contact.
theorem trace_iff (x : Input) (n : Count) (s : Seam) (z : Sound) (w : String) :
    ((n,s,z),w) ∈ grammar.run x ↔ Placed x n s ∧ Audible s z w :=
  grammar.checked x (n,s,z) w

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] :=
  grammar.productive x

theorem continues {x : Input} {n : Count} {s : Seam} (h : place x = some (n,s)) :
    ∃ z w, ((n,s,z),w) ∈ grammar.run x :=
  inflect.continues pronounce feeds (show (n,s) ∈ (place x).toList from
    Option.mem_toList.mpr h)

/-! A criterion on the audible word alone, without any hidden seam,
technical affix or column supplied by the caller. -/

def Realizes (x : Input) (w : String) :=
  Qualified x ∧ Onset x.right ∧
    ((x.count = 1 ∧ ∃ z, Grade x.right z ∧ w = text (lead x.root ++ [.p z])) ∨
      (x.count = 2 ∧ w = text (lead x.root ++ [.p .j,.p .au])))

-- connects: Panini.Derivation.Desiderative | Panini.Whole.FinalCluster | sound_complete | Recover the whole output language from temporal, role, root, quantity and right-context evidence, with no intermediate analysis assumed.
-- connects: Panini.Certified.Habitual | Panini.Whole.HardenStem | sound_complete | The singular stop alternatives of both najiṅ agents depend on the actual following onset and disappear in the dual.
theorem sound_complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Realizes x w := by
  rw [Pass.realizes]
  change (∃ t : Count × Seam × Sound, Placed x t.1 t.2.1 ∧ Audible t.2.1 t.2.2 w) ↔ _
  constructor
  · rintro ⟨⟨n,s,z⟩,p,e⟩
    change Placed x n s at p
    change Audible s z w at e
    obtain ⟨q,o,a,rfl⟩ := p
    obtain ⟨_,c,rfl⟩ := e
    refine ⟨q,o,?_⟩
    rcases a with ⟨rfl,k⟩|⟨rfl,k⟩
    · have g : Grade x.right z := by simpa [Choice,boundary] using c
      exact .inl ⟨k,z,g,rfl⟩
    · have j : z = .j := by simpa [Choice,boundary] using c
      subst z
      exact .inr ⟨k,rfl⟩
  · rintro ⟨q,o,⟨k,z,g,rfl⟩|⟨k,rfl⟩⟩
    · exact ⟨(.sg,boundary x .sg,z),⟨q,o,.inl ⟨rfl,k⟩,rfl⟩,
        ⟨rfl,.inl rfl,o⟩,.inl ⟨rfl,g⟩,rfl⟩
    · exact ⟨(.du,boundary x .du,.j),⟨q,o,.inr ⟨rfl,k⟩,rfl⟩,
        ⟨rfl,.inr rfl,o⟩,.inr ⟨rfl,rfl⟩,rfl⟩

/-- Fixed acyclic chain. The time and reading tests are structural list
traversals. The first option produces at most one seam. The last pass
filters at most two stop choices and never re-enters the first. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  have last (s : Seam) : (finish s).length ≤ 2 := by
    unfold finish
    split
    · rw [List.length_map]
      unfold choices
      split
      · split
        · unfold HardenStem.grades
          split
          · exact List.length_filter_le ..
          · decide
        · decide
      · simp
    · decide
  have eq : (grammar.run x).length = (grammar.outputs x).length := by simp [Pass.outputs]
  rw [eq,grammar,Pass.outputs_chain]
  change (((place x).toList.map Prod.snd).flatMap pronounce.outputs).length ≤ 2
  cases place x with
  | none => decide
  | some p =>
    simp only [Option.toList_some,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Pass.outputs,List.length_map]
    exact last p.2

def scene (r : String) (k : Nat) (nextWord : List Sound := []) : Input :=
  {root := r,spans := ⟨10,5,8,⟨8,some 3⟩,[]⟩,readings := [.disposition],
   count := k,right := nextWord}

def prasadena : List Sound := [.p,.r,.a,.s,.a,.d,.e,.n,.a]
def balena : List Sound := [.b,.a,.l,.e,.n,.a]

theorem witnesses :
    grammar.outputs (scene "svap" 1) = ["svapnag","svapnak"] ∧
    grammar.outputs (scene "svap" 1 prasadena) = ["svapnak"] ∧
    grammar.outputs (scene "svap" 1 balena) = ["svapnag"] ∧
    grammar.outputs (scene "svap" 2 prasadena) = ["svapnajau"] ∧
    grammar.outputs (scene "tṛṣ" 1) = ["tṛṣṇag","tṛṣṇak"] ∧
    grammar.outputs {scene "tṛṣ" 2 with vedic := true} = ["tṛṣṇajau"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs (scene "dhṛṣ" 1) = [] ∧
    grammar.outputs {scene "svap" 1 with role := .object} = [] ∧
    grammar.outputs {scene "svap" 1 with readings := [.ability]} = [] ∧
    grammar.outputs {scene "tṛṣ" 1 with spans := ⟨10,5,8,⟨8,some 3⟩,[⟨1,some 1⟩]⟩} = [] ∧
    grammar.outputs (scene "svap" 3) = [] ∧
    grammar.outputs (scene "svap" 1 [.a]) = [] ∧
    "svapnag" ∉ grammar.outputs (scene "svap" 1 prasadena) ∧
    "svapnakau" ∉ grammar.outputs (scene "svap" 2 prasadena) ∧
    "tṛṣnak" ∉ grammar.outputs (scene "tṛṣ" 1) ∧
    "tarṣṇak" ∉ grammar.outputs (scene "tṛṣ" 1) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [witnesses.2.1,witnesses.2.2.2.1,witnesses.2.2.2.2.1]
  decide

end Panini.Whole.SleepKrt
