import Panini.Certified.Associations
import Panini.Certified.FeminineDerivations
import Panini.Whole.Pass

/-!
# Effective derivation on the association readings of 4.2.1–23

The domain is the derivative branch, with the same sense-disambiguated IAST
citations and semantic analyses as Certified.Associations. Each input names
one relation and its two participants in a larger frame. The nominal
source's actual case, order, dependency and the interpretation must license
the relation before *any* exception can displace aṇ. Other participants
in the frame are outside this binary projection. Lexical membership, the
denotations of mansion names, dates and the interpretation of conventional
names come from the analysis. No prior affix, list of exceptions or
permission to delete one is an input.

Sources for the readings and the scope of the exceptions:
* Kāśikā, 4.2.1–23, including the additional aṇ for śakala and kardama,
  the first analysis of 4.2.13 and the instrumental and locative boundaries.
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
* Kāśikā and Nyāsa on exclusion of an operative exception from 4.1.83.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.83.htm
* Kāśikā on cha before lup for a stellar dvandva and on the two branches
  for the four full moons (numbering as in the project's sūtrapāṭha).
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.6.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.23.htm

The output retains the source occurrence, stem, marked affix and effective
treatment, including the stipulated citation in 4.2.13. Scope ends before
agreement, grading, accent, marker deletion or inflection. Other supplements,
competing constructions elsewhere and retaining the analytic expression
are outside this selection. The two passes are acyclic. Each traverses
only finite lists, with no iteration on a new derivative.
-/

namespace Panini.Whole.DyeCalendar

open Certified.Associations
open Certified

structure Sky where
  source : Basis
  nearMoon : Bool
  span : Span
  named : Bool

def Sky.atStep (s : Sky) (pending : Option String) : Conjunction :=
  ⟨s.source,s.nearMoon,s.span,s.named,pending⟩

inductive Intent where
  | dye (d : Dye)
  | lunar (s : Sky)
  | hymn (v : Vision)
  | carriage (w : Wrap)
  | spouses (m : Marriage)
  | leftover (m : Serving)
  | vow (v : Sleep)
  | food (x : Preparation)
  | calendar (c : Calendar)

structure Request where
  frame : Frame
  headStem : String
  sense : Intent

def Request.key (q : Request) := q.frame.source.stem
def Request.id (q : Request) := q.frame.source.token

def requiredCase : Intent → Fin 7
  | .dye _ | .lunar _ | .hymn _ | .carriage _ => 2
  | .spouses m => wedding.row m
  | .leftover _ | .vow _ | .food _ => 6
  | .calendar _ => 0

def Interpretation (k : String) : Intent → Prop
  | .dye d => dyeing.meaning d
  | .lunar s => joining.meaning (s.atStep none)
  | .hymn v => revelation.meaning v
  | .carriage w => enclosure.meaning w
  | .spouses m => wedding.meaning m ∧ k = "kumārī"
  | .leftover m => settingAside.meaning m
  | .vow v => observance.meaning v ∧ k = "sthaṇḍila"
  | .food x => cooking.meaning x
  | .calendar c => naming.meaning c

def Ground (q : Request) :=
  Related q.frame (requiredCase q.sense) ∧ Interpretation q.key q.sense

def ordinaryMode : Intent → Mode
  | .spouses m =>
    .stipulated (if m.described == .wife then "kaumārī" else "kaumāra")
  | _ => .live

def ask {α : Type} (f : Frame) (a : α) (t : String) (z : Mode := .live) : Query α :=
  ⟨f,a,f.source.token,⟨f.source.stem,t,z⟩⟩

/-- Probe the meaning rule before resolving any competing prescription. -/
def admissible (q : Request) : Bool :=
  let f := q.frame
  match q.sense with
  | .dye d => generic dyeing (ask f d "aṇ")
  | .lunar s => generic joining (ask f (s.atStep none) "aṇ")
  | .hymn v => generic revelation (ask f v "aṇ")
  | .carriage w => generic enclosure (ask f w "aṇ")
  | .spouses m => applyPlan wedding partners (ask f m "aṇ" (ordinaryMode (.spouses m)))
  | .leftover m => generic settingAside (ask f m "aṇ")
  | .vow v => offer observance (fromWords ["sthaṇḍila"] ["aṇ"]) (ask f v "aṇ")
  | .food x => generic cooking (ask f x "aṇ")
  | .calendar c => generic naming (ask f c "aṇ")

private theorem initial {α : Type} {s : Setting α} {r : String}
    (h : RuleExact r (generic s) (Default s)) (f : Frame) (a : α) :
    generic s (ask f a "aṇ") = true ↔ Related f (s.row a) ∧ s.meaning a := by
  rw [h.iff_spec]
  simp [Default, Permits, Allows, Attached, ask]

theorem admissible_iff (q : Request) : admissible q = true ↔ Ground q := by
  rcases q with ⟨f,k,i⟩
  cases i with
  | dye a => exact initial exactDyeing f a
  | lunar s => exact initial exactConjunction f (s.atStep none)
  | hymn a => exact initial exactRevelation f a
  | carriage a => exact initial exactChariot f a
  | spouses m =>
    cases hm : m.described <;>
      simp [admissible, exactMarriage.iff_spec, Allows, ask, Partner, Ground, Request.key,
        requiredCase, Interpretation, ordinaryMode, hm]
  | leftover a => exact initial exactServing f a
  | vow a =>
    simp only [admissible, exactSleeper.iff_spec]
    simp [Permits, Allows, Attached, ask, Ground, Request.key, requiredCase, Interpretation,
      observance]
  | food a => exact initial exactFood f a
  | calendar a => exact initial exactCalendar f a

/-! The specific grants are alternatives inside the current meaning. An
explicitly restored aṇ in this relation permits the default branch even
though another suffix is available. -/

def Specific (k : String) (t : String) : Intent → Prop
  | .dye d => ColourSuffix k d t
  | .lunar s => StarSuffix k (s.atStep none) t
  | .hymn _ => (k = "kali" ∧ t = "ḍhak") ∨
      (k = "vāmadeva" ∧ (t = "ḍya" ∨ t = "ḍyat"))
  | .carriage _ => (k = "pāṇḍukambala" ∧ t = "ini") ∨
      ((k = "dvaipa" ∨ k = "vaiyāghra") ∧ t = "añ")
  | .food _ =>
      ((k = "śūla" ∨ k = "ukhā") ∧ t = "yat") ∨
      (k = "dadhi" ∧ t = "ṭhak") ∨
      (k = "udaśvit" ∧ (t = "aṇ" ∨ t = "ṭhak")) ∨
      (k = "kṣīra" ∧ t = "ḍhañ")
  | .calendar c => ((k = "āgrahāyaṇī" ∨ k = "aśvattha") ∧ t = "ṭhak") ∨
      AlternativeMoon k c t
  | _ => False

def offers {α : Type} (s : Setting α) (p : Affixes α) (f : Frame) (a : α) :=
  if linked f (s.row a) && s.test a then p f.source.stem a else []

private theorem offered {α : Type} {s : Setting α} {r : String}
    {p : Affixes α} {l : RuleOf α}
    (cert : RuleExact r (offer s p) (Permits s l)) (f : Frame) (a : α) (t : String)
    (hg : Related f (s.row a) ∧ s.meaning a) :
    t ∈ offers s p f a ↔ l f.source.stem a t := by
  have on := (linked_iff _ _).mpr hg.1
  have ok := (s.check _).mpr hg.2
  have eq : t ∈ offers s p f a ↔ offer s p (ask f a t) = true := by
    simp [offers, offer, applyPlan, ask, generate, ordinary, on, ok]
  rw [eq, cert.iff_spec]
  simp [Permits, Allows, Attached, ask, hg.1, hg.2]

def grants (q : Request) : List String :=
  let f := q.frame
  match q.sense with
  | .dye d => offers dyeing coloured f d
  | .lunar s => offers joining starSuffix f (s.atStep none)
  | .hymn v =>
      offers revelation (fromWords ["kali"] ["ḍhak"]) f v ++
      offers revelation (fromWords ["vāmadeva"] ["ḍyat","ḍya"]) f v
  | .carriage w =>
      offers enclosure (fromWords ["pāṇḍukambala"] ["ini"]) f w ++
      offers enclosure (fromWords ["dvaipa","vaiyāghra"] ["añ"]) f w
  | .food x =>
      offers cooking (fromWords ["śūla","ukhā"] ["yat"]) f x ++
      (offers cooking (fromWords ["dadhi"] ["ṭhak"]) f x ++
      (offers cooking (fromWords ["udaśvit"] ["ṭhak","aṇ"]) f x ++
       offers cooking (fromWords ["kṣīra"] ["ḍhañ"]) f x))
  | .calendar c =>
      offers naming (fromWords ["āgrahāyaṇī","aśvattha"] ["ṭhak"]) f c ++
      offers naming (fromWords Batch.B073.optionalMoons ["ṭhak","aṇ"]) f c
  | _ => []

theorem grant_iff (q : Request) (t : String) (h : Ground q) :
    t ∈ grants q ↔ Specific q.key t q.sense := by
  rcases q with ⟨f,k,e⟩
  cases e with
  | dye d => exact offered exactFourDyes f d t h
  | lunar s => exact offered exactStarPair f (s.atStep none) t h
  | hymn v =>
    exact List.mem_append.trans
      (or_congr (offered exactKali f v t h) (offered exactVamadeva f v t h))
  | carriage w =>
    exact List.mem_append.trans
      (or_congr (offered exactRoyalWrap f w t h) (offered exactHides f w t h))
  | food x =>
    exact List.mem_append.trans (or_congr (offered exactSpit f x t h)
      (List.mem_append.trans (or_congr (offered exactCurd f x t h)
        (List.mem_append.trans (or_congr (offered exactButtermilk f x t h)
          (offered exactMilk f x t h))))))
  | calendar c =>
    exact List.mem_append.trans
      (or_congr (offered exactTwoMoons f c t h) (offered exactFourMoons f c t h))
  | _ => simp [grants, Specific]

/-! Project just the actual support and its dependent. The identifier
of that link serves as the common group in the 4.1.83 query. -/

def offset : Intent → Fin 24
  | .dye _ => 1
  | .lunar _ => 3
  | .hymn _ => 7
  | .carriage _ => 10
  | .spouses _ => 13
  | .leftover _ => 14
  | .vow _ => 15
  | .food _ => 16
  | .calendar _ => 21

def binary (q : Request) : FeminineDerivations.Domain.Construction :=
  ⟨42000 + (offset q.sense).val,⟨q.id,q.key,.stem,q.id⟩,
    [⟨q.frame.focus,q.headStem,.stem,q.id⟩]⟩

/-- The branch declining a special suffix is open when the specific
prescription itself permits aṇ. All other grants block the fallback. -/
def blockers (q : Request) :=
  if (grants q).contains "aṇ" then [] else (grants q).map (q.id, ·)

def baseOK (q : Request) :=
  FeminineDerivations.Domain.basic ⟨binary q,blockers q,q.id,q.key,"aṇ"⟩

theorem base_iff (q : Request) (h : Ground q) :
    baseOK q = true ↔
      Specific q.key "aṇ" q.sense ∨ ¬ ∃ u, Specific q.key u q.sense := by
  have rel : FeminineDerivations.Domain.Related (binary q) := by
    have ne : q.frame.focus ≠ q.id := Ne.symm h.1.2.1
    simp [FeminineDerivations.Domain.Related, binary, Certified.Feminines.Nominal, ne]
  have lo : 41083 < (binary q).meaningRule := by
    change 41083 < 42000 + (offset q.sense).val
    omega
  have hi : (binary q).meaningRule < 44002 := by
    change 42000 + (offset q.sense).val < 44002
    omega
  have no : (∀ u, (q.id,u) ∉ blockers q) ↔
      Specific q.key "aṇ" q.sense ∨ ¬ ∃ u, Specific q.key u q.sense := by
    by_cases ha : "aṇ" ∈ grants q
    · simp [blockers, ha, (grant_iff q _ h).mp ha]
    · simp [blockers, ha, ← grant_iff q _ h]
  rw [baseOK, FeminineDerivations.Domain.exactDefault.iff_spec]
  simp only [FeminineDerivations.Domain.basicSpec, lo, hi, rel, true_and]
  simpa [binary] using no

def Selected (q : Request) (t : String) :=
  Ground q ∧ (Specific q.key t q.sense ∨
    (t = "aṇ" ∧ ¬ ∃ u, Specific q.key u q.sense))

def choose (q : Request) : List String :=
  if admissible q then
    ((grants q).filter (· != "aṇ")) ++ (if baseOK q then ["aṇ"] else [])
  else []

theorem choose_iff (q : Request) (t : String) : t ∈ choose q ↔ Selected q t := by
  by_cases h : Ground q
  · have ok := (admissible_iff q).mpr h
    by_cases ht : t = "aṇ"
    · subst t
      simp [choose, ok, base_iff q h, Selected, h]
    · simp [choose, ok, ht, Selected, h, grant_iff q t h]
  · simp [choose, admissible_iff, Selected, h]

theorem has_selection (q : Request) : Ground q ↔ ∃ t, Selected q t := by
  constructor
  · intro g
    by_cases h : ∃ u, Specific q.key u q.sense
    · obtain ⟨t,h⟩ := h
      exact ⟨t,g,.inl h⟩
    · exact ⟨"aṇ",g,.inr ⟨rfl,h⟩⟩
  · rintro ⟨_,g,_⟩
    exact g

def attach : Pass Request Unit (Request × String) where
  accepts := Ground
  allows q _ p := p.1 = q ∧ Selected q p.2
  run q := (choose q).map fun t => ((),q,t)
  checked := by
    rintro q ⟨⟩ ⟨q',t⟩
    simp only [List.mem_map, Prod.mk.injEq, choose_iff]
    constructor
    · rintro ⟨_,hs,_,h,rfl⟩
      exact ⟨h.symm,hs⟩
    · rintro ⟨h,hs⟩
      exact ⟨t,hs,True.intro,h.symm,rfl⟩
  progress := by
    intro q
    rw [has_selection]
    constructor
    · rintro ⟨t,h⟩
      exact ⟨(),(q,t),rfl,h⟩
    · rintro ⟨_,⟨_,t⟩,_,h⟩
      exact ⟨t,h⟩

/-! Lup reads the *chosen* mark. For a stellar coordination neither
4.2.4 nor 4.2.5 can remove the cha which displaced aṇ. -/

def LossSite (q : Request) : Prop :=
  match q.sense with
  | .lunar s =>
      (∃ x, s.source = .single x) ∧
        (s.span = .undivided ∨
          ((q.key = "śravaṇa" ∨ q.key = "aśvattha") ∧
            (∃ n, s.span = .portion n) ∧ s.named = true))
  | _ => False

def erase (q : Request) (t : String) : Bool :=
  match q.sense with
  | .lunar s =>
    let a := ask q.frame (s.atStep (some t)) t .lup
    applyPlan joining wholeTime a || applyPlan joining namedTime a
  | _ => false

theorem erase_iff (q : Request) (t : String) (h : Ground q) :
    erase q t = true ↔ LossSite q := by
  rcases q with ⟨f,k,e⟩
  cases e with
  | lunar s =>
    have rel : Related f 2 := h.1
    have valid : joining.meaning (s.atStep (some t)) := h.2
    simp only [erase, Bool.or_eq_true, exactUndivided.iff_spec, exactNamedTime.iff_spec,
      Allows, ask, valid, WholeTime, NamedTime, Loss, LossSite, Request.key]
    simp [joining, Sky.atStep, rel, and_or_left] at valid ⊢
    all_goals simp [valid, and_or_left]
  | _ => simp [erase,LossSite]

def Treatment (q : Request) (z : Mode) : Prop :=
  (LossSite q ∧ z = .lup) ∨ (¬ LossSite q ∧ z = ordinaryMode q.sense)

def realize (q : Request) (t : String) : Mode :=
  if erase q t then .lup else ordinaryMode q.sense

theorem treatment_iff (q : Request) (t : String) (z : Mode) (h : Ground q) :
    z = realize q t ↔ Treatment q z := by
  by_cases hl : LossSite q <;> simp [realize, erase_iff q t h, Treatment, hl]

def record (q : Request) (t : String) (z : Mode) : Nat × Mark := (q.id,⟨q.key,t,z⟩)

def finish : Pass (Request × String) Mode (Nat × Mark) where
  accepts p := Ground p.1
  allows p z o := Ground p.1 ∧ Treatment p.1 z ∧ o = record p.1 p.2 z
  run p := if admissible p.1 then
    let z := realize p.1 p.2
    [(z, record p.1 p.2 z)]
    else []
  checked := by
    rintro ⟨q,t⟩ z o
    by_cases h : Ground q
    · simp [admissible_iff, h, ← treatment_iff q t z h]
      intro e
      rw [e]
    · simp [admissible_iff,h]
  progress := by
    rintro ⟨q,t⟩
    constructor
    · intro h
      exact ⟨realize q t,_,h,(treatment_iff _ _ _ h).mp rfl,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem safe : attach.Feeds finish := by
  rintro q _ ⟨r,t⟩ ⟨e,hs⟩
  change r = q at e
  subst r
  exact hs.1

def derive := attach.chain finish safe

/-- Both the source occurrence and the selected marked suffix have to
survive the complete trace on the same request. -/
-- connects: Panini.Certified.Associations | Panini.Certified.FeminineDerivations | complete | All and only the linked association proposals surviving the aṇ default, exceptions and stellar deletion pass reach the output.
theorem complete (q : Request) (i : Nat) (m : Mark) :
    (i,m) ∈ derive.outputs q ↔
    i = q.id ∧ m.base = q.key ∧ Selected q m.suffix ∧ Treatment q m.mode := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨_,⟨r,t⟩,z⟩,⟨he,hs⟩,_,ht,ho⟩
    change r = q at he
    subst r
    change (i,m) = (q.id,⟨q.key,t,z⟩) at ho
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ho
    exact ⟨rfl,rfl,hs,ht⟩
  · rcases m with ⟨k,t,z⟩
    change i = q.id ∧ k = q.key ∧ Selected q t ∧ Treatment q z → _
    rintro ⟨rfl,rfl,hs,ht⟩
    exact ⟨((),(q,t),z),⟨rfl,hs⟩,hs.1,ht,rfl⟩

theorem progress (q : Request) : derive.outputs q ≠ [] ↔ Ground q := by
  simpa [Pass.outputs] using (derive.productive q).symm

/-- A vanished mark can only be the default aṇ of a *single* mansion.
This is an equivalence even for malformed inputs and arbitrary suffixes. -/
theorem lup_iff (q : Request) (t : String) :
    record q t .lup ∈ derive.outputs q ↔ Ground q ∧ t = "aṇ" ∧ LossSite q := by
  have live : Mode.lup ≠ ordinaryMode q.sense := by
    cases q.sense <;> simp [ordinaryMode]
  have incompatible : LossSite q → ∀ u, ¬ Specific q.key u q.sense := by
    unfold LossSite
    cases q.sense with
    | lunar s =>
      rintro ⟨⟨x,hx⟩,_⟩ u
      simp [Specific, StarSuffix, Sky.atStep, hx]
    | _ => simp
  simp only [record, complete, Treatment, live, and_true, and_false, or_false, true_and,
    Selected]
  constructor
  · rintro ⟨⟨hg,hs⟩,hl⟩
    exact ⟨hg,hs.elim (fun h => (incompatible hl t h).elim) And.left,hl⟩
  · rintro ⟨hg,rfl,hl⟩
    exact ⟨⟨hg,.inr ⟨rfl,fun ⟨u,h⟩ => incompatible hl u h⟩⟩,hl⟩

/-- The 4.2.6 override in both whole and particular intervals, including
the negative direction on coordinations with a non-mansion constituent. -/
theorem coordinated (q : Request) (s : Sky) (he : q.sense = .lunar s)
    (hc : ∃ x y zs, s.source = .coordination x y zs) (i : Nat) (m : Mark) :
    (i,m) ∈ derive.outputs q ↔ Ground q ∧ (i,m) = record q "cha" .live := by
  obtain ⟨x,y,zs,hs⟩ := hc
  rcases m with ⟨k,t,z⟩
  have special (u : String) : Specific q.key u q.sense ↔ u = "cha" := by
    simp [he, Specific, StarSuffix, Sky.atStep, hs]
  have keep : ¬ LossSite q := by simp [LossSite, he, hs]
  have norm : ordinaryMode q.sense = .live := by rw [he]; rfl
  simp [complete, Selected, special, Treatment, keep, record, norm,
    and_comm, and_left_comm, and_assoc]

/-- Three different semantic domains preserve the same two marked
alternatives. Outside these domains aṇ and ṭhak cannot both survive. -/
def Alternation (k : String) : Intent → Prop
  | .dye _ => k = "śakala" ∨ k = "kardama"
  | .food _ => k = "udaśvit"
  | .calendar _ => k = "phālgunī" ∨ k = "śravaṇā" ∨ k = "kārttikī" ∨ k = "caitrī"
  | _ => False

theorem both_iff (q : Request) :
    (record q "aṇ" .live ∈ derive.outputs q ∧ record q "ṭhak" .live ∈ derive.outputs q) ↔
    Ground q ∧ Alternation q.key q.sense := by
  have alt : Specific q.key "aṇ" q.sense ↔ Alternation q.key q.sense := by
    cases q.sense <;> simp [Specific, ColourSuffix, StarSuffix, AlternativeMoon, Alternation]
  simp only [record, complete, true_and]
  constructor
  · rintro ⟨⟨⟨g,ha⟩,_⟩,⟨⟨_,ht⟩,_⟩⟩
    have special := ht.resolve_right (by simp)
    exact ⟨g,alt.mp (ha.resolve_right fun h => h.2 ⟨_,special⟩)⟩
  · rintro ⟨g,h⟩
    have ok : Specific q.key "ṭhak" q.sense ∧ Treatment q .live := by
      unfold Treatment LossSite
      cases e : q.sense <;> simp [e,Alternation] at h
      all_goals simp [Specific, ColourSuffix, AlternativeMoon, ordinaryMode, h]
    exact ⟨⟨⟨g,.inl (alt.mpr h)⟩,ok.2⟩,⟨⟨g,.inl ok.1⟩,ok.2⟩⟩

/-! Contrasts on a common frame. The ordinal of the actual suP, rather
than a separate declaration of case, determines the supporting row. -/

private def sample (k : String) (n : Fin 21) (head : String) (a : Intent) : Request :=
  ⟨⟨⟨7,k,.sup n⟩,9,[7,9],[(7,9)]⟩,head,a⟩

private def dyeSample (k : String) (a : Contribution := .colourant) :=
  sample k 6 "vastra" (.dye ⟨a,"white","red"⟩)

example : derive.outputs (dyeSample "kardama") =
    [(7,⟨"kardama","ṭhak",.live⟩),(7,⟨"kardama","aṇ",.live⟩)] := by decide
example : derive.outputs (dyeSample "rocanā") = [(7,⟨"rocanā","ṭhak",.live⟩)] := by decide
example : derive.outputs (dyeSample "kaṣāya") = [(7,⟨"kaṣāya","aṇ",.live⟩)] := by decide
example : derive.outputs (dyeSample "kardama" .worker) = [] := by decide

private def stars (k : String) (b : Basis) (t : Span) (name : Bool) :=
  sample k 6 "kāla" (.lunar ⟨b,true,t,name⟩)

example : derive.outputs (stars "rādhānurādhā" (.coordination (.mansion 2) (.mansion 3) [])
    .undivided false) = [(7,⟨"rādhānurādhā","cha",.live⟩)] := by decide
example : derive.outputs (stars "mixed" (.coordination (.mansion 2) (.mansion 3) [.moon])
    .undivided false) = [] := by decide
example : derive.outputs (stars "puṣya" (.single (.mansion 1)) .undivided false) =
    [(7,⟨"puṣya","aṇ",.lup⟩)] := by decide
example : derive.outputs (stars "aśvattha" (.single (.mansion 4)) (.portion 2) true) =
    [(7,⟨"aśvattha","aṇ",.lup⟩)] := by decide
example : derive.outputs (stars "aśvattha" (.single (.mansion 4)) (.portion 2) false) =
    [(7,⟨"aśvattha","aṇ",.live⟩)] := by decide

private def fullMoon (k : String) (n : Fin 21) (date : Nat) :=
  sample k n "māsa" (.calendar ⟨.full,date,.month,List.range 30,.name⟩)

example : derive.outputs (fullMoon "aśvattha" 0 15) = [(7,⟨"aśvattha","ṭhak",.live⟩)] := by decide
example : derive.outputs (fullMoon "aśvattha" 6 15) = [] := by decide
example : derive.outputs (fullMoon "phālgunī" 0 15) =
    [(7,⟨"phālgunī","ṭhak",.live⟩),(7,⟨"phālgunī","aṇ",.live⟩)] := by decide
example : derive.outputs (fullMoon "phālgunī" 0 31) = [] := by decide

example : derive.outputs (sample "vāmadeva" 6 "sāman" (.hymn ⟨.saman,.discerned⟩)) =
    [(7,⟨"vāmadeva","ḍyat",.live⟩),(7,⟨"vāmadeva","ḍya",.live⟩)] := by decide
example : derive.outputs (sample "dvaipa" 6 "ratha" (.carriage ⟨.chariot,.wrapped,[1,2],[1]⟩)) =
    [] := by decide
example : derive.outputs (sample "kumārī" 3 "pati" (.spouses ⟨.husband,true,[],[4]⟩)) =
    [(7,⟨"kumārī","aṇ",.stipulated "kaumāra"⟩)] := by decide
example : derive.outputs (sample "kumārī" 3 "bhāryā" (.spouses ⟨.wife,true,[],[4]⟩)) =
    [] := by decide
example : derive.outputs (sample "udaśvit" 18 "bhakṣa" (.food ⟨.bhaksa,true,.locus⟩)) =
    [(7,⟨"udaśvit","ṭhak",.live⟩),(7,⟨"udaśvit","aṇ",.live⟩)] := by decide
example : derive.outputs (sample "dadhi" 6 "bhakṣa" (.food ⟨.bhaksa,true,.enhancingAgent⟩)) =
    [] := by decide

example : derive.outputs (sample "kumārī" 0 "bhāryā" (.spouses ⟨.wife,true,[],[4]⟩)) =
    [(7,⟨"kumārī","aṇ",.stipulated "kaumārī"⟩)] := by decide
example : derive.outputs (sample "śarāva" 20 "odana"
    (.leftover ⟨.vessel,.mealRemainder,true⟩)) = [(7,⟨"śarāva","aṇ",.live⟩)] := by decide
example : derive.outputs (sample "sthaṇḍila" 18 "bhikṣu"
    (.vow ⟨1,true,[(2,.prescribedObservance)]⟩)) = [] := by decide
example :
    let q := dyeSample "kardama"
    derive.outputs {q with frame := {q.frame with dependencies := [(9,7)]}} = [] := by decide

end Panini.Whole.DyeCalendar
