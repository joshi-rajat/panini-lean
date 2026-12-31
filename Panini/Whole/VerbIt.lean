import Panini.Whole.Agreement
import Panini.Whole.Pass
import Panini.Certified.RootChanges
import Panini.Certified.AugmentChoices
import Panini.Certified.SibilantLimits
import Panini.Derivation.WishMood

/-!
# A middle ending across replacement, śap-luk, iṭ and ṣatva

Scope is ordinary agentive īś (rule) and īḍ (praise), both adādi
ātmanepada entries supplied as lexical analyses. The single controller
may have a spoken or understood associate. The generator requests the
*augmented* second-person cells of 7.2.77–78. A dual or an imperfect
falls outside that request. In particular the same dhvam has different
histories in loṭ and laṅ. No derivation of the unaugmented paradigm,
tense choice, accent, preverbs, external sandhi or exceptional jan
constructions is intended. Local sounds are SLP1, display is IAST.

Kāśikā and Nyāsa give the two se forms and śap-luk in the adādi entry
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.77.htm
and extend īś to dhve, explicitly distinguishing the origins of dhvam
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.78.htm
For the two imperative changes and the suffixal s in close contact see
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.91.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.59.htm
-/

namespace Panini.Whole.VerbIt
open Batch Grammar Certified
open B018 (Vacana)

inductive Root where
  | ish | id
  deriving DecidableEq

def Root.key : Root → String
  | .ish => "IS"
  | .id => "Iq"

def Root.name : Root → String
  | .ish => "īś"
  | .id => "īḍ"

inductive Tense where
  | lat | lot | lang
  deriving DecidableEq

structure Request where
  root : Root
  tense : Tense
  agent : Personal.Party
  associate : Option B018.Associate

def select (x : Request) : List Agreement.Ending :=
  ((Personal.controller x.agent x.associate).toList.filter
    (fun a => a.person == .madhyama)).map fun a =>
      Agreement.make .atmane a.person a.number

def Agrees (x : Request) (e : Agreement.Ending) :=
  Agreement.CertifiedChoice x.agent x.associate .atmane e ∧ e.person = .madhyama

theorem select_iff (x : Request) (e : Agreement.Ending) :
    e ∈ select x ↔ Agrees x e := by
  simp only [select, List.mem_map, List.mem_filter, Option.mem_toList, beq_iff_eq,
    Agrees, Agreement.controls]
  constructor
  · rintro ⟨⟨p,n⟩,⟨h,g⟩,rfl⟩
    exact ⟨⟨h,rfl⟩,g⟩
  · rintro ⟨⟨h,g⟩,a⟩
    exact ⟨⟨e.person,e.number⟩,⟨h,a⟩,g.symm⟩

structure Slot where
  root : Root
  tense : Tense
  n : Vacana

def atNumber (x : Request) (n : Vacana) : Slot := ⟨x.root,x.tense,n⟩

def cell (s : Slot) : AgreementEndings.Cell :=
  ⟨match s.tense with
    | .lat => .lat | .lot => .lot | .lang => .lang,
   .atma,.madhyama,Personal.number62 s.n⟩

/-- Preserve the e-bearing stage as a grammatical identity even when the
imperative later changes e. Laṅ has no such stage. -/
def earlier (s : Slot) :=
  if (cell s).mode.marker == some 'ṭ' then (AgreementEndings.middle (cell s)).2
  else (cell s).name

def visible (s : Slot) : B062.Sounds :=
  match s.tense with
  | .lat => B062.middleE .madhyama (cell s).number
  | .lot => (B062.imperative .ordinary .atma .madhyama (cell s).number).body
  | .lang => B062.raw .atma .madhyama (cell s).number

def sounds (s : Slot) := (visible s).map Derivation.WishMood.slp

open AgreementEndings in
def History (s : Slot) :=
  let c := cell s
  let past := earlier s
  let now := visible s
  assignment ⟨c,(Agreement.make .atmane .madhyama s.n).citation⟩ ∧
  ((s.tense = .lang ∧ assignment ⟨c,past⟩ ∧ spell now = past) ∨
   ((middleSpec .thas ⟨c,past⟩ ∨ middleSpec .ti ⟨c,past⟩) ∧
    ((s.tense = .lat ∧ spell now = past) ∨
     (s.tense = .lot ∧ (editSpec .afterSV ⟨c,now⟩ ∨ editSpec .toAm ⟨c,now⟩)))))

open AgreementEndings in
theorem history (s : Slot) : History s := by
  simp only [History, ← exactTing.iff_spec, ← exactThas.iff_spec, ← exactTi.iff_spec,
    ← exactSV.iff_spec, ← exactAm.iff_spec]
  rcases s with ⟨r,m,n⟩
  cases r <;> cases m <;> cases n <;> decide

def designation (s : Slot) : Absolutives.Designation :=
  let l : Absolutives.Mode := match s.tense with
    | .lat => .lat | .lot => .lot | .lang => .lang
  let n : B063.Count := match s.n with
    | .eka => .sg | .dvi => .du | .bahu => .pl
  {basis := .dhatoh, personal := some (l,⟨.atmane,.second,n⟩),
   markers := [], out := [.sarvadhatuka]}

def theme (s : Slot) : PastStems.Query :=
  PastStems.trial
    {root := .lex s.root.name, gana := .ad, current := none,
     next := .other (AgreementEndings.spell (visible s)),
     sarva := Absolutives.assigns (designation s) .sarvadhatuka} .sap

/-- The proposed sign from the stem rule itself supplies the target of luk. -/
def loss (s : Slot) : RootChanges.Theme :=
  ⟨if (theme s).x.gana == .ad then .adadi else .other,
   if (theme s).out.slot == .sap then .sap else .other, .luk⟩

def exposed (s : Slot) :=
  Absolutives.assigns (designation s) .sarvadhatuka &&
  PastStems.run PastStems.sap (theme s) && RootChanges.sapBy .luk (loss s)

def Contact (s : Slot) :=
  Absolutives.SarvaSpec (designation s) ∧ PastStems.Sap (theme s) ∧ RootChanges.adSpec (loss s)

theorem exposed_iff (s : Slot) : exposed s = true ↔ Contact s := by
  simp only [exposed, Contact, Bool.and_eq_true, Absolutives.exactSarva.iff_spec,
    PastStems.exactSap.iff_spec, RootChanges.exactAd.iff_spec, and_assoc]

def origin (p : String) : AugmentChoices.Affix :=
  if p == "se" then .se else if p == "dhve" then .dhve else .other

def ask (s : Slot) (z : List Char) : AugmentChoices.Query :=
  {root := s.root.key, onset := (sounds s).headD '?', tail := (sounds s).tail,
   affix := origin (earlier s), category := .sarva, pada := .atma, out := z}

def licenses (s : Slot) (z : List Char) :=
  AugmentChoices.ishSeRun (ask s z) || AugmentChoices.idJanRun (ask s z)

def augmented (s : Slot) : List (List Char) :=
  if exposed s then
    (AugmentChoices.realize .requireIt (ask s [])).filter (licenses s)
  else []

def Granted (s : Slot) (z : List Char) :=
  History s ∧ Contact s ∧
    (AugmentChoices.IshSe (ask s z) ∨ AugmentChoices.IdJan (ask s z))

-- connects: Panini.Certified.AgreementEndings | Panini.Certified.AugmentChoices | augmented_iff | Feed the actual middle ending and its earlier identity into the competing iṭ licenses.
-- connects: Panini.Certified.PastStems | Panini.Certified.RootChanges | augmented_iff | Require loss of the very śap proposed before the classified ending.
theorem augmented_iff (s : Slot) (z : List Char) :
    z ∈ augmented s ↔ Granted s z := by
  have gate : licenses s z = true ↔
      AugmentChoices.IshSe (ask s z) ∨ AugmentChoices.IdJan (ask s z) := by
    simp only [licenses, Bool.or_eq_true, AugmentChoices.exactIshSe.iff_spec,
      AugmentChoices.exactIdJan.iff_spec]
  have short : licenses s z = true → z ∈ AugmentChoices.realize .requireIt (ask s []) := by
    intro h
    have hs : AugmentChoices.Short (ask s z) := by
      rcases gate.mp h with a | a
      · exact a.2.2.2.2
      · exact a.2.2.2
    exact List.mem_singleton.mpr hs
  unfold augmented Granted
  rw [← gate, ← exposed_iff]
  split
  · rename_i h
    rw [List.mem_filter]
    exact ⟨fun hz => ⟨history s,h,hz.2⟩,fun hz => ⟨short hz.2.2,hz.2.2⟩⟩
  · rename_i h
    simp [h]

def OpenCell (s : Slot) := s.tense ≠ .lang ∧ s.n ≠ .dvi

theorem aug_shape (s : Slot) :
    augmented s = if s.tense != .lang && s.n != .dvi then ['i' :: sounds s] else [] := by
  rcases s with ⟨r,m,n⟩
  cases r <;> cases m <;> cases n <;> rfl

theorem granted_iff (s : Slot) (z : List Char) :
    Granted s z ↔ OpenCell s ∧ z = 'i' :: sounds s := by
  rw [← augmented_iff, aug_shape]
  simp [OpenCell]

structure Splice where
  root : Root
  suffix : List Char
  deriving DecidableEq

def packet (s : Slot) : Splice := ⟨s.root,'i' :: sounds s⟩

def start (x : Request) : List (Agreement.Ending × Splice) :=
  (select x).flatMap fun e =>
    (augmented (atNumber x e.number)).map fun z => (e,⟨x.root,z⟩)

def Licensed (x : Request) (e : Agreement.Ending) (p : Splice) :=
  Agrees x e ∧ p.root = x.root ∧ Granted (atNumber x e.number) p.suffix

-- connects: Panini.Whole.Agreement | Panini.Certified.AugmentChoices | start_iff | The counted controller's own tiṅ cell determines the affix available at the exposed root.
theorem start_iff (x : Request) (e : Agreement.Ending) (p : Splice) :
    (e,p) ∈ start x ↔ Licensed x e p := by
  simp only [start, List.mem_flatMap, select_iff, List.mem_map, augmented_iff,
    Prod.mk.injEq, Licensed]
  constructor
  · rintro ⟨_,ha,z,hz,rfl,rfl⟩
    exact ⟨ha,rfl,hz⟩
  · rcases p with ⟨r,z⟩
    rintro ⟨ha,h,hz⟩
    exact ⟨e,ha,z,hz,rfl,by rw [← show r = x.root from h]⟩

def Domain (x : Request) :=
  B018.agree x.agent.id x.associate = .madhyama ∧ x.tense ≠ .lang ∧
  (x.agent.count = 1 ∨ 3 ≤ x.agent.count)

theorem witness (x : Request) (n : Vacana)
    (a : B018.agree x.agent.id x.associate = .madhyama)
    (c : Personal.CountFits x.agent.count n) (h : OpenCell (atNumber x n)) :
    Licensed x (Agreement.make .atmane .madhyama n) (packet (atNumber x n)) := by
  refine ⟨⟨(Agreement.controls _ _ _ _).mpr ⟨?_,rfl⟩,rfl⟩,rfl,
    (granted_iff _ _).mpr ⟨h,rfl⟩⟩
  exact (Personal.controller_iff _ _ _ _).mpr ⟨a.symm,c⟩

theorem start_progress (x : Request) : Domain x ↔ ∃ e p, Licensed x e p := by
  constructor
  · rintro ⟨a,m,c|c⟩
    · exact ⟨_,_,witness x .eka a c ⟨m,by simp [atNumber]⟩⟩
    · exact ⟨_,_,witness x .bahu a c ⟨m,by simp [atNumber]⟩⟩
  · rintro ⟨e,p,⟨he,hm⟩,_,hg⟩
    obtain ⟨a,c⟩ := (Personal.controller_iff _ _ _ _).mp
      ((Agreement.controls _ _ _ _).mp he).1
    have ready : x.tense ≠ .lang ∧ e.number ≠ .dvi := ((granted_iff _ _).mp hg).1
    refine ⟨a.symm.trans hm,ready.1,?_⟩
    cases hn : e.number with
    | eka => rw [hn] at c; exact .inl c
    | dvi => exact (ready.2 hn).elim
    | bahu => rw [hn] at c; exact .inr c

def insert : Pass Request Agreement.Ending Splice where
  accepts := Domain
  allows := Licensed
  run := start
  checked := start_iff
  progress := start_progress

/-! The site is the second segment of the actual augmented ending. For
ṣatva the preceding window reaches back to iṭ. For the alternative ḍh
test the separate morphological left context ends *before* that iṭ. -/

open Retroflexion (Letter lit)

def readLetter (c : Char) : Letter :=
  match Phonemes.readChar? c with
  | some p => .simple (Phonemes.to126 p)
  | none => .other

def site (p : Splice) (candidate : Sound) : Retroflexion.Site :=
  let before := (p.suffix.take 1).map readLetter
  let after := (p.suffix.drop 2).map readLetter
  {before, after, focus := readLetter (p.suffix[1]?.getD '?'),
   out := before ++ (lit candidate :: after)}

def testS (p : Splice) : SibilantLimits.Source :=
  {site := site p .«ṣ», inAffix := true}

def testDh (p : Splice) : Retroflexion.Endings :=
  {site := site p .«ḍh», left := p.root.key.toList.map readLetter,
   owner := .other, contact := .it}

def allowed (p : Splice) (retro : Bool) : Bool :=
  if retro then SibilantLimits.suffixS (testS p)
  else p.suffix[1]? == some 'D' && !Retroflexion.itDh (testDh p)

def SoundLaw (p : Splice) (retro : Bool) : Prop :=
  if retro then SibilantLimits.SuffixSSpec (testS p)
  else p.suffix[1]? = some 'D' ∧ ¬ Retroflexion.ItDhSpec (testDh p)

theorem allowed_iff (p : Splice) (b : Bool) : allowed p b = true ↔ SoundLaw p b := by
  cases b <;> simp [allowed,SoundLaw,← SibilantLimits.exactSuffixS.iff_spec,
    ← Retroflexion.exactItDh.iff_spec]

def combine (p : Splice) (b : Bool) : String :=
  String.mk (p.root.key.toList ++ if b then p.suffix.set 1 'z' else p.suffix)

def printWord (p : Splice) (b : Bool) := Phonemes.slpToIAST? (combine p b)

def finish (p : Splice) : List (Bool × String) :=
  ([true,false].filter (allowed p)).flatMap fun b =>
    (printWord p b).toList.map fun w => (b,w)

def Spelling (p : Splice) (b : Bool) (w : String) :=
  SoundLaw p b ∧ printWord p b = some w

theorem finish_iff (p : Splice) (b : Bool) (w : String) :
    (b,w) ∈ finish p ↔ Spelling p b w := by
  simp only [finish,List.mem_flatMap,List.mem_filter,allowed_iff,List.mem_map,
    Option.mem_toList,Prod.mk.injEq,Spelling]
  constructor
  · rintro ⟨_,⟨_,h⟩,_,g,rfl,rfl⟩
    exact ⟨h,g⟩
  · rintro ⟨h,g⟩
    exact ⟨b,⟨by cases b <;> simp,h⟩,w,g,rfl,rfl⟩

def CanJoin (p : Splice) :=
  (SoundLaw p true ∧ (printWord p true).isSome = true) ∨
  (SoundLaw p false ∧ (printWord p false).isSome = true)

def join : Pass Splice Bool String where
  accepts := CanJoin
  allows := Spelling
  run := finish
  checked := finish_iff
  progress p := by
    simp only [CanJoin, Option.isSome_iff_exists, Spelling]
    constructor
    · rintro (⟨h,w,g⟩ | ⟨h,w,g⟩)
      · exact ⟨true,w,h,g⟩
      · exact ⟨false,w,h,g⟩
    · rintro ⟨b,w,h,g⟩
      cases b
      · exact .inr ⟨h,w,g⟩
      · exact .inl ⟨h,w,g⟩

/-- An independent surface description on eligible slots only. -/
def expected (s : Slot) : String :=
  s.root.name ++
    if s.n = .eka then (if s.tense = .lat then "iṣe" else "iṣva")
    else (if s.tense = .lat then "idhve" else "idhvam")

theorem finished (s : Slot) (h : OpenCell s) :
    finish (packet s) = [(s.n == .eka,expected s)] := by
  rcases s with ⟨r,m,n⟩
  obtain ⟨hm,hn⟩ := h
  cases m <;> cases n <;> first
    | exact (hm rfl).elim
    | exact (hn rfl).elim
    | cases r <;> rfl

theorem handoff (x : Request) (e : Agreement.Ending) (p : Splice)
    (h : Licensed x e p) : OpenCell (atNumber x e.number) ∧ p = packet (atNumber x e.number) := by
  obtain ⟨_,hr,ha⟩ := h
  obtain ⟨o,z⟩ := (granted_iff _ _).mp ha
  refine ⟨o,?_⟩
  rcases p with ⟨r,t⟩
  simp only at hr z
  subst r
  subst t
  rfl

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.SibilantLimits | feeds | Every licensed iṭ spelling yields a surviving suffix whose second segment can be resolved.
theorem feeds : insert.Feeds join := by
  intro x e p h
  obtain ⟨o,rfl⟩ := handoff x e p h
  apply (join.productive _).mpr
  change finish _ ≠ []
  rw [finished _ o]
  simp

def grammar := insert.chain join feeds

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.SibilantLimits | derivation_iff | The inserted i forms the actual left window of suffixal s in each singular.
-- connects: Panini.Certified.AugmentChoices | Panini.Certified.Retroflexion | derivation_iff | The plural dh retains its dental place after the very same augmentation.
theorem derivation_iff (x : Request) (w : String) :
    w ∈ grammar.outputs x ↔
      ∃ e p b, Licensed x e p ∧ Spelling p b w := by
  rw [Pass.realizes]
  change (∃ t : Agreement.Ending × Splice × Bool,
    Licensed x t.1 t.2.1 ∧ Spelling t.2.1 t.2.2 w) ↔ _
  simp only [Prod.exists]

/-- No intermediate states or execution tests in this surface criterion. -/
def Reading (x : Request) (w : String) :=
  B018.agree x.agent.id x.associate = .madhyama ∧
  ∃ n, Personal.CountFits x.agent.count n ∧ OpenCell (atNumber x n) ∧
    w = expected (atNumber x n)

-- connects: Panini.Whole.Agreement | Panini.Certified.AugmentChoices | forms_iff | Characterize all joined spellings directly by controller identity, count, mood and lexical entry.
theorem forms_iff (x : Request) (w : String) :
    w ∈ grammar.outputs x ↔ Reading x w := by
  rw [derivation_iff]
  constructor
  · rintro ⟨e,p,b,h,k⟩
    obtain ⟨o,rfl⟩ := handoff _ _ _ h
    obtain ⟨a,c⟩ := (Personal.controller_iff _ _ _ _).mp
      ((Agreement.controls _ _ _ _).mp h.1.1).1
    have hw := (finish_iff _ _ _).mpr k
    rw [finished _ o,List.mem_singleton] at hw
    exact ⟨a.symm.trans h.1.2,e.number,c,o,congrArg Prod.snd hw⟩
  · rintro ⟨a,n,c,o,rfl⟩
    refine ⟨_,_,n == .eka,witness x n a c o,(finish_iff _ _ _).mp ?_⟩
    rw [finished _ o]
    exact List.mem_singleton.mpr rfl

theorem progress (x : Request) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  constructor
  · rintro ⟨a,m,g|g⟩
    · exact ⟨_,(forms_iff _ _).mpr ⟨a,.eka,g,⟨m,by simp [atNumber]⟩,rfl⟩⟩
    · exact ⟨_,(forms_iff _ _).mpr ⟨a,.bahu,g,⟨m,by simp [atNumber]⟩,rfl⟩⟩
  · rintro ⟨w,h⟩
    obtain ⟨e,p,_,k,_⟩ := (derivation_iff _ _).mp h
    exact (start_progress x).mpr ⟨e,p,k⟩

/- The passes are acyclic. Selection visits at most one controller,
augmentation filters a singleton, and realization tests two possible
loci treatments. The following bound is on complete traces. -/
private theorem oneFlat {α β : Type} (xs : List α) (f : α → List β)
    (h : xs.length ≤ 1) (k : ∀ a ∈ xs, (f a).length ≤ 1) :
    (xs.flatMap f).length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simpa using k a (by simp)
    | cons b tail => simp at h

theorem bound (x : Request) : (grammar.run x).length ≤ 1 := by
  have first : (start x).length ≤ 1 := by
    unfold start
    apply oneFlat
    · unfold select
      rw [List.length_map]
      apply Nat.le_trans (List.length_filter_le _ _)
      cases Personal.controller x.agent x.associate <;> simp
    · intro e _
      rw [List.length_map,aug_shape]
      split <;> simp
  unfold grammar Pass.chain
  apply oneFlat _ _ first
  rintro ⟨e,p⟩ h
  obtain ⟨o,rfl⟩ := handoff _ _ _ ((start_iff _ _ _).mp h)
  change ((finish _).map _).length ≤ 1
  rw [List.length_map,finished _ o]
  exact Nat.le_refl _

def sample (r : Root) (m : Tense) (n : Nat) : Request :=
  ⟨r,m,⟨7,n⟩,some ⟨.yusmad,7,.understood⟩⟩

theorem imperative_contrast :
    sounds ⟨.ish,.lot,.bahu⟩ = sounds ⟨.ish,.lang,.bahu⟩ ∧
    origin (earlier ⟨.ish,.lot,.bahu⟩) = .dhve ∧
    origin (earlier ⟨.ish,.lang,.bahu⟩) = .other ∧
    grammar.outputs (sample .ish .lot 3) = ["īśidhvam"] ∧
    grammar.outputs (sample .ish .lang 3) = [] := by decide

example : grammar.outputs (sample .ish .lat 1) = ["īśiṣe"] ∧
    grammar.outputs (sample .ish .lot 1) = ["īśiṣva"] ∧
    grammar.outputs (sample .id .lat 5) = ["īḍidhve"] ∧
    grammar.outputs (sample .id .lot 1) = ["īḍiṣva"] := by decide

example : grammar.outputs (sample .id .lot 2) = [] ∧
    grammar.outputs (sample .id .lat 0) = [] ∧
    grammar.outputs {sample .id .lat 1 with associate := some ⟨.yusmad,6,.spoken⟩} = [] ∧
    "īḍise" ∉ grammar.outputs (sample .id .lat 1) ∧
    "īśiḍhvam" ∉ grammar.outputs (sample .ish .lot 4) := by decide

end Panini.Whole.VerbIt
