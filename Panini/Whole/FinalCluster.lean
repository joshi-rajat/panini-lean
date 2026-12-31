import Panini.Whole.Attachment
import Panini.Grammar.Phonemes
import Panini.Certified.WordEndings
import Panini.Certified.FinalConsonants
import Panini.Certified.ConsonantChoice
import Panini.Certified.VowelJunctions
import Panini.Certified.Pause

/-!
# A two-consonant pada end, from loss to the surviving contact

The first interface takes one complete, currently visible pada. It finds a
final VCC, with quantity retained and any earlier material untouched. A root
key, if supplied, belongs to the *last* consonant and survives only with it.
This is an analysis supplied by the caller. No lexicon recognition, external
glides, longer clusters, internal jhal, sic operations or iteration. Outputs
here are intermediate forms after the cluster and palatal decisions, before
jaś, pause alternatives and all other operations on the new final.

Take the specific initial loss of 8.2.29 over 8.2.23 for sC and kC. For
other pairs the restriction in 8.2.24 protects rC except rs. Compare the
Kāśikā and Nyāsa on gomān, pituḥ, ūrk, amārṭ, sādhulak and taṭ. The
surviving j of ūrj and mṛj takes different paths at 8.2.30 and 8.2.36.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.24.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.29.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.30.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.36.htm
* https://www.cam.ac.uk/system/files/rajpopat_phd_thesis_15_dec_2022.pdf#page=143

The second interface constructs the cluster itself for the ordinary
ablative and genitive singular of exposed short-ṛ stems. It follows that
path through plain r to visarga at pause. Case assignment, the stem and
the marker-free as of these two endings are upstream. No claim about the
rest of an inflectional paradigm, accent or Vedic variation.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.111.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.15.htm
-/

namespace Panini.Whole.FinalCluster

open Batch Certified
open B126 (Phone Form)
open ConsonantChoice (Hal)

structure Word where
  text : Form
  root : Option String := none
  deriving DecidableEq, Repr

structure Cluster where
  lead : Form
  vowel : Phone
  first : Sound
  last : Sound
  deriving DecidableEq, Repr

def Cluster.before (c : Cluster) := c.lead ++ [c.vowel]
def Cluster.whole (c : Cluster) := c.before ++ [.p c.first, .p c.last]

def Valid (c : Cluster) :=
  WordEndings.Vowel c.vowel ∧ Hal c.first ∧ Hal c.last

def valid (c : Cluster) :=
  c.vowel.vowel && ConsonantChoice.hal c.first && ConsonantChoice.hal c.last

theorem valid_iff (c : Cluster) : valid c = true ↔ Valid c := by
  simp only [valid, Valid, Bool.and_eq_true, WordEndings.vowel_iff,
    ConsonantChoice.hal_iff, and_assoc]

def scan (w : Form) : Option Cluster :=
  match w.reverse with
  | .p final :: .p penult :: v :: xs => some ⟨xs.reverse, v, penult, final⟩
  | _ => none

theorem scan_iff (w : Form) (c : Cluster) : scan w = some c ↔ w = c.whole := by
  constructor
  · unfold scan
    split
    · rename_i final penult v xs h
      intro e
      cases Option.some.inj e
      simpa [Cluster.whole, Cluster.before] using congrArg List.reverse h
    · intro h
      contradiction
  · rintro rfl
    simp [scan, Cluster.whole, Cluster.before]

structure End where
  body : Form
  tip : Sound
  root : Option String
  deriving DecidableEq, Repr

def shortenedLeft (c : Cluster) (r : Option String) : End := ⟨c.before, c.last, r⟩
def protectedPair (c : Cluster) (r : Option String) : End :=
  ⟨c.before ++ [.p c.first], c.last, r⟩
def shortenedRight (c : Cluster) : End := ⟨c.before, c.first, none⟩

/-! ## Three proposals on the same span

Only 29 uses the quantity-insensitive projection. The returned prefix is
always taken from the input with all distinctions of quantity still present.
-/

def initialSite (c : Cluster) : ConsonantChoice.SpanLoss :=
  let p := c.before.map Phone.radical
  {initial := c.first, remaining := [c.last], earlier := p,
   padaBoundary := true, out := p ++ [c.last]}

def ordinarySite (c : Cluster) : WordEndings.Edge :=
  let p := c.before ++ [.p c.first]
  {front := p, last := .p c.last, out := p}

def alternate : Phone → B186.Phone
  | .p sym => .basic sym
  | .aa => .«ā»
  | .ii => .«ī»
  | .uu => .«ū»
  | .rr => .«ṝ»

def keepSite (c : Cluster) : FinalConsonants.Proposal FinalConsonants.Cluster B186.Form :=
  let p := c.before.map alternate
  ⟨⟨p, .basic c.first, .basic c.last, true⟩, p ++ [.basic c.first, .basic c.last]⟩

theorem initial_iff (c : Cluster) (h : Valid c) :
    ConsonantChoice.loseInitial (initialSite c) = true ↔ c.first = .s ∨ c.first = .k := by
  have l : ¬ ConsonantChoice.Vowel c.last := h.2.2
  rw [ConsonantChoice.exactLoseInitial.iff_spec]
  simp [ConsonantChoice.LoseInitialSpec, initialSite, l]

theorem ordinary_iff (c : Cluster) (h : Valid c) :
    WordEndings.dropCluster (ordinarySite c) = true ↔ (c.first = .r → c.last = .s) := by
  have f : ¬ WordEndings.Vowel (.p c.first) := h.2.1
  have l : ¬ WordEndings.Vowel (.p c.last) := h.2.2
  rw [WordEndings.exactDropCluster.iff_spec]
  simp [WordEndings.DropClusterSpec, ordinarySite, f, l]

theorem protected_iff (c : Cluster) (h : Valid c) :
    FinalConsonants.test FinalConsonants.restrictR (keepSite c) = true ↔
      c.first = .r ∧ c.last ≠ .s := by
  have l : c.last ∈ decode .h 14 :=
    List.contains_iff_mem.mp ((ConsonantChoice.hal_iff _).mpr h.2.2)
  rw [FinalConsonants.exactAfterR.iff_spec]
  by_cases r : c.first = .r <;>
    simp [FinalConsonants.afterR, keepSite, B186.Phone.base, l, r]

def reduce (c : Cluster) (r : Option String) : Option End :=
  if ConsonantChoice.loseInitial (initialSite c) then some (shortenedLeft c r)
  else if FinalConsonants.test FinalConsonants.restrictR (keepSite c) then
    some (protectedPair c r)
  else if WordEndings.dropCluster (ordinarySite c) then some (shortenedRight c)
  else none

/-- The alternatives specify the surviving segment and its provenance,
including the case of a jointly visible but protected pair. -/
def Survives (c : Cluster) (r : Option String) (e : End) :=
  ((c.first = .s ∨ c.first = .k) ∧ e = ⟨c.before, c.last, r⟩) ∨
  (c.first = .r ∧ c.last ≠ .s ∧ e = ⟨c.before ++ [.p c.first], c.last, r⟩) ∨
  (c.first ≠ .s ∧ c.first ≠ .k ∧ (c.first = .r → c.last = .s) ∧
    e = ⟨c.before, c.first, none⟩)

-- connects: Panini.Certified.WordEndings | Panini.Certified.FinalConsonants | reduction_iff | Resolve the ordinary loss against the positive retention after r on the same two sounds.
-- connects: Panini.Certified.ConsonantChoice | Panini.Certified.WordEndings | reduction_iff | Prefer deletion of an initial s or k to the competing deletion of the final consonant.
theorem reduction_iff (c : Cluster) (r : Option String) (h : Valid c) (e : End) :
    reduce c r = some e ↔ Survives c r e := by
  unfold reduce
  by_cases i : c.first = .s ∨ c.first = .k
  · rw [if_pos ((initial_iff c h).mpr i), Option.some.injEq, eq_comm]
    rcases i with s | k
    · simp [s, Survives, shortenedLeft]
    · simp [k, Survives, shortenedLeft]
  rw [if_neg (mt (initial_iff c h).mp i)]
  by_cases p : c.first = .r ∧ c.last ≠ .s
  · rw [if_pos ((protected_iff c h).mpr p), Option.some.injEq, eq_comm]
    simp [p.1, p.2, Survives, protectedPair]
  have allow : c.first = .r → c.last = .s :=
    fun r => Classical.byContradiction fun s => p ⟨r,s⟩
  rw [if_neg (mt (protected_iff c h).mp p), if_pos ((ordinary_iff c h).mpr allow),
    Option.some.injEq, eq_comm]
  simp only [Survives, i, false_and, false_or, ← and_assoc, p, shortenedRight]
  exact (and_iff_right ⟨⟨fun a => i (.inl a), fun a => i (.inr a)⟩, allow⟩).symm

theorem survivor (c : Cluster) (r : Option String) (h : Valid c) :
    ∃ e, Survives c r e := by
  simp only [← reduction_iff c r h, reduce]
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  · rename_i no
    have allow : c.first = .r → c.last = .s := by
      intro r
      exact Classical.byContradiction fun s => no ((protected_iff c h).mpr ⟨r,s⟩)
    rw [if_pos ((ordinary_iff c h).mpr allow)]
    exact ⟨_, rfl⟩

/-! ## Reinspect the surviving edge -/

def contact (e : End) (dest : Sound) : ConsonantChoice.Contact :=
  {x := e.tip, root := e.root, out := dest}

def velar (e : End) :=
  [Sound.k, .kh, .g, .gh, .«ṅ»].find? fun dest => ConsonantChoice.cu (contact e dest)

theorem velar_iff (e : End) (dest : Sound) :
    velar e = some dest ↔ ConsonantChoice.CuSpec (contact e dest) := by
  have k : velar e = ConsonantChoice.velarize e.tip := by
    rcases e with ⟨p,tip,r⟩
    cases tip <;> rfl
  rw [k, ← ConsonantChoice.exactCu.iff_spec]
  simp [ConsonantChoice.cu, ConsonantChoice.contact, contact]

def resolve (e : End) :=
  if ConsonantChoice.turn (contact e .«ṣ») then Sound.«ṣ»
  else (velar e).getD e.tip

def Realized (e : End) (dest : Sound) :=
  ConsonantChoice.TurnSpec (contact e dest) ∨
  ((¬ ∃ z, ConsonantChoice.TurnSpec (contact e z)) ∧
    (ConsonantChoice.CuSpec (contact e dest) ∨
      ((¬ ∃ z, ConsonantChoice.CuSpec (contact e z)) ∧ dest = e.tip)))

theorem realization_iff (e : End) (dest : Sound) : Realized e dest ↔ dest = resolve e := by
  have turn (z : Sound) : ConsonantChoice.TurnSpec (contact e z) ↔
      ConsonantChoice.Special (contact e .«ṣ») ∧ z = .«ṣ» := by
    simp [ConsonantChoice.TurnSpec, ConsonantChoice.ContactSpec,
      ConsonantChoice.Special, contact]
  have criterion : ConsonantChoice.turn (contact e .«ṣ») = true ↔
      ConsonantChoice.Special (contact e .«ṣ») := by
    rw [ConsonantChoice.exactTurn.iff_spec, turn, and_iff_left rfl]
  simp only [Realized, resolve, turn, ← velar_iff]
  by_cases h : ConsonantChoice.Special (contact e .«ṣ»)
  · rw [if_pos (criterion.mpr h)]
    simp [h]
  · rw [if_neg (mt criterion.mp h)]
    cases velar e <;> simp [h]
    exact eq_comm

abbrev Trace := Cluster × End

def Derives (x : Word) (t : Trace) (out : Form) :=
  x.text = t.1.whole ∧ Valid t.1 ∧ Survives t.1 x.root t.2 ∧
    ∃ z, Realized t.2 z ∧ out = t.2.body ++ [.p z]

def Domain (x : Word) := ∃ c : Cluster, x.text = c.whole ∧ Valid c

def path (x : Word) : Option (Trace × Form) := do
  let c ← scan x.text
  guard (valid c)
  let e ← reduce c x.root
  return ((c,e), e.body ++ [.p (resolve e)])

def run (x : Word) := (path x).toList

-- connects: Panini.Certified.FinalConsonants | Panini.Certified.ConsonantChoice | exact | The protected j of a final rj reaches the palatal decision with the identity of its root intact.
theorem exact (x : Word) (t : Trace) (w : Form) : (t,w) ∈ run x ↔ Derives x t w := by
  rcases t with ⟨c,e⟩
  simp only [run, path, Option.mem_toList, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq, Derives, realization_iff]
  constructor
  · rintro ⟨d,hd,u,ok,f,hf,⟨rfl,rfl⟩,rfl⟩
    have h : Valid d := (valid_iff d).mp (by
      by_cases z : valid d = true
      · exact z
      · simp [guard,z] at ok)
    exact ⟨(scan_iff ..).mp hd, h, (reduction_iff _ _ h _).mp hf, _, rfl, rfl⟩
  · rintro ⟨hd,h,hf,_,rfl,rfl⟩
    exact ⟨c, (scan_iff ..).mpr hd, (), by simp [guard,(valid_iff _).mpr h],
      e, (reduction_iff _ _ h _).mpr hf, ⟨rfl,rfl⟩, rfl⟩

theorem progress (x : Word) : Domain x ↔ ∃ t w, Derives x t w := by
  constructor
  · rintro ⟨c,k,h⟩
    obtain ⟨e,s⟩ := survivor c x.root h
    exact ⟨(c,e), _, k, h, s, resolve e, (realization_iff ..).mpr rfl, rfl⟩
  · rintro ⟨t,_,d⟩
    exact ⟨t.1,d.1,d.2.1⟩

def grammar : Pass Word Trace Form := ⟨Domain, Derives, run, exact, progress⟩

/-- One structural reverse, a three-way loss decision and at most five
velar trials. No reduction is fed back into the cluster scanner. -/
theorem bound (x : Word) : (run x).length ≤ 1 := by
  unfold run
  cases path x <;> simp

theorem length_accounting {x : Word} {t : Trace} {w : Form} (d : Derives x t w) :
    w.length + (if t.1.first = .r ∧ t.1.last ≠ .s then 0 else 1) = x.text.length := by
  rcases t with ⟨c,e⟩
  simp only [Derives, Survives] at d
  obtain ⟨rfl',_,s,z,_,rfl⟩ := d
  rw [rfl']
  rcases s with ⟨a|a,rfl⟩ | ⟨a,b,rfl⟩ | ⟨_,_,h,rfl⟩
  · simp [Cluster.whole,a]
  · simp [Cluster.whole,a]
  · simp [Cluster.whole,a,b]
  · have k : ¬ (c.first = .r ∧ c.last ≠ .s) := fun ⟨a,b⟩ => b (h a)
    simp [Cluster.whole,k]

/-! ## Generate a final rs and follow its surviving r to pause -/

def spell (w : Form) := Integration.Nasal.spell (w.map Grammar.Phonemes.from126)

structure Request where
  stemBody : Form
  stemEnd : Phone
  cas : B063.Case
  count : Nat

def ending (x : Request) : Sandhi.Sup :=
  match Nominal.notationOf (Nominal.recorded x.cas .sg) with
  | "ṅasi" => .ngasi
  | "ṅas" => .ngas
  | _ => .other

def window (x : Request) : Sandhi.Nominal :=
  ⟨⟨.ordinary x.stemEnd, Sandhi.basic .a, true, [Sandhi.basic .u, Sandhi.basic .r]⟩,
    ending x, false⟩

def eligible (x : Request) :=
  Nominal.acceptsNumber x.cas x.count .sg && VowelJunctions.oblique (window x)

def Accepted (x : Request) :=
  x.count = 1 ∧ (x.cas = .abl ∨ x.cas = .gen) ∧ x.stemEnd = .p .«ṛ»

-- connects: Panini.Whole.Attachment | Panini.Certified.VowelJunctions | eligible_iff | Test the actual singular case citation and the currently exposed vowel together.
theorem eligible_iff (x : Request) : eligible x = true ↔ Accepted x := by
  rw [eligible, Bool.and_eq_true, Nominal.number_iff, VowelJunctions.exactOblique.iff_spec]
  unfold VowelJunctions.Oblique window ending
  rw [(Nominal.recitations x.cas .sg).2.1]
  cases h : x.cas <;> simp [Accepted, Nominal.Numbered, Sandhi.basic, h, B063.sup]

def ordinaryPhone : Sandhi.Letter → Option Phone
  | .ordinary p => some p
  | _ => none

def exposed (x : Request) : Word :=
  ⟨x.stemBody ++ (window x).w.out.filterMap ordinaryPhone ++ [.p .s], none⟩

def preLoss (x : Request) : Word :=
  ⟨x.stemBody ++ [.p .u, .p .r, .p .s], none⟩

theorem exposed_eq (x : Request) : exposed x = preLoss x := by
  change Word.mk (x.stemBody ++ [.p .u, .p .r] ++ [.p .s]) none = _
  simp [preLoss]

def pause (w : Form) : Option String :=
  match w.reverse with
  | .p .r :: rest =>
    let p := (spell rest.reverse).data
    let result := p ++ ['ḥ']
    if Pause.visargaRun ⟨p,.r,.pause,result⟩ then some (String.mk result) else none
  | _ => none

def Paused (w : Form) (s : String) :=
  ∃ p : Form, w = p ++ [.p .r] ∧ Pause.Visarga ⟨(spell p).data,.r,.pause,s.data⟩

theorem pause_iff (w : Form) (s : String) : pause w = some s ↔ Paused w s := by
  constructor
  · unfold pause
    split
    · rename_i rest h
      simp only [Pause.exactVisarga.iff_spec, Pause.Visarga, Pause.Environment,
        true_or, or_true, true_and, if_true, Option.some.injEq]
      rintro rfl
      exact ⟨rest.reverse, by simpa using congrArg List.reverse h,
        Or.inl rfl, Or.inl rfl, rfl⟩
    · intro h
      contradiction
  · rintro ⟨p,rfl,_,_,k⟩
    cases s
    simp [pause, Pause.exactVisarga.iff_spec, Pause.Visarga, Pause.Environment]
    exact k.symm

def takePause (p : Trace × Form) := (pause p.2).map (fun s => (p.1,s))

def nominalRun (x : Request) :=
  if eligible x then (run (exposed x)).filterMap takePause else []

def Reading (x : Request) (t : Trace) (s : String) :=
  Accepted x ∧ ∃ w, Derives (preLoss x) t w ∧ Paused w s

-- connects: Panini.Certified.VowelJunctions | Panini.Certified.Pause | nominal_exact | The merged ur leaves rs at the word end. Only the r exposed after s loss feeds the pausal prescription.
theorem nominal_exact (x : Request) (t : Trace) (s : String) :
    (t,s) ∈ nominalRun x ↔ Reading x t s := by
  unfold nominalRun
  rw [exposed_eq]
  split
  · rename_i yes
    have h := (eligible_iff x).mp yes
    simp only [Reading, h, true_and, List.mem_filterMap, Prod.exists, exact,
      takePause, Option.map_eq_some', Prod.mk.injEq, pause_iff]
    constructor
    · rintro ⟨_,_,w,d,_,p,ht,rfl⟩
      subst t
      exact ⟨w,d,p⟩
    · rintro ⟨w,d,p⟩
      exact ⟨t.1,t.2,w,d,s,p,rfl,rfl⟩
  · rename_i no
    simp [Reading,mt (eligible_iff x).mpr no]

def obliqueTrace (p : Form) : Trace :=
  (⟨p, .p .u, .r, .s⟩, ⟨p ++ [.p .u], .r, none⟩)

def atPause (p : Form) := String.mk ((spell (p ++ [.p .u])).data ++ ['ḥ'])

theorem oblique_witness (x : Request) (h : Accepted x) :
    Reading x (obliqueTrace x.stemBody) (atPause x.stemBody) := by
  let p := x.stemBody
  refine ⟨h, (p ++ [.p .u]) ++ [.p .r], ?_, p ++ [.p .u], rfl,
    Or.inl rfl, Or.inl rfl, rfl⟩
  refine ⟨by simp [preLoss, obliqueTrace, Cluster.whole, Cluster.before],
    (valid_iff _).mp rfl,
    Or.inr (Or.inr ⟨by simp [obliqueTrace], by simp [obliqueTrace], fun _ => rfl, rfl⟩),
    .r, (realization_iff ..).mpr rfl, rfl⟩

theorem nominal_progress (x : Request) : Accepted x ↔ ∃ t s, Reading x t s := by
  constructor
  · intro h
    exact ⟨_,_,oblique_witness x h⟩
  · rintro ⟨_,_,h,_⟩
    exact h

def obliques : Pass Request Trace String :=
  ⟨Accepted, Reading, nominalRun, nominal_exact, nominal_progress⟩

theorem nominal_bound (x : Request) : (nominalRun x).length ≤ 1 := by
  unfold nominalRun
  split
  · exact Nat.le_trans (List.length_filterMap_le _ _) (bound _)
  · decide

/-- Every successful oblique history has this exact pre-pausal trace,
even when the genitive and ablative surface forms coincide. -/
theorem nominal_unique (x : Request) (t : Trace) (s : String) :
    Reading x t s ↔ Accepted x ∧ t = obliqueTrace x.stemBody ∧ s = atPause x.stemBody := by
  constructor
  · intro d
    have a := (nominal_exact ..).mpr d
    have b := (nominal_exact ..).mpr (oblique_witness x d.1)
    have n := nominal_bound x
    refine ⟨d.1, ?_⟩
    cases h : nominalRun x with
    | nil => simp [h] at a
    | cons y ys =>
      have k : ys = [] := by simpa [h] using n
      simp only [h, k, List.mem_singleton] at a b
      exact Prod.mk.inj (a.trans b.symm)
  · rintro ⟨h,rfl,rfl⟩
    exact oblique_witness x h

/-! ## End-sensitive controls -/

def urj : Word := ⟨[.uu,.p .r,.p .j], some "ūrj"⟩
def amarj : Word := ⟨[.p .a,.p .m,.aa,.p .r,.p .j], some "mṛj"⟩
def lasj : Word :=
  ⟨[.p .s,.aa,.p .dh,.p .u,.p .l,.p .a,.p .s,.p .j], some "lasj"⟩
def taks : Word := ⟨[.p .t,.p .a,.p .k,.p .«ṣ»], some "takṣ"⟩
def goman : Word := ⟨[.p .g,.p .o,.p .m,.aa,.p .n,.p .t], none⟩

def readings (x : Word) := (grammar.outputs x).map spell

theorem competition :
    let c : Cluster := ⟨[.p .t], .p .a, .k, .«ṣ»⟩
    WordEndings.dropCluster (ordinarySite c) = true ∧
    ConsonantChoice.loseInitial (initialSite c) = true ∧
    readings taks = ["taṣ"] ∧ readings goman = ["gomān"] ∧
    readings urj = ["ūrg"] ∧ readings amarj = ["amārṣ"] ∧
    readings lasj = ["sādhulag"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def father : Request := ⟨[.p .p,.p .i,.p .t], .p .«ṛ», .gen, 1⟩
def mother : Request := ⟨[.p .m,.aa,.p .t], .p .«ṛ», .abl, 1⟩

theorem family :
    spell (exposed father).text = "piturs" ∧ readings (exposed father) = ["pitur"] ∧
    obliques.outputs father = ["pituḥ"] ∧
    obliques.outputs {father with cas := .abl} = ["pituḥ"] ∧
    obliques.outputs mother = ["mātuḥ"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    run {taks with text := taks.text ++ [.p .a]} = [] ∧
    run {goman with text := goman.text ++ [.p .au]} = [] ∧
    run ⟨[.p .r,.p .s],none⟩ = [] ∧
    nominalRun {father with stemEnd := .rr} = [] ∧
    nominalRun {father with count := 2} = [] ∧
    nominalRun {mother with cas := .dat} = [] ∧
    "tak" ∉ readings taks ∧ "ūr" ∉ readings urj ∧ "amārg" ∉ readings amarj ∧
    "piturḥ" ∉ obliques.outputs father := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [competition.2.2.1, competition.2.2.2.2.1, competition.2.2.2.2.2.1,
    family.2.2.1]
  decide

end Panini.Whole.FinalCluster
