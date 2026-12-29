import Panini.Derivation.IndeclinablePractice
import Panini.Batch.B117
import Panini.Batch.B178
import Panini.Batch.B185
import Panini.Batch.B193

/-!
# Particle readings, accent and gati compounds

Local consequences for analysed tokens in the pinned numbering. In the
Sanskrit Documents files for 1.4.58–67 the combined prādi/upasarga entry
shifts the URL numbers. Use the sūtra titles and internal Kāśikā numbers.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.56.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.57.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.71.htm

Only the cādi sample and prādi are queried in the accent section. Each
action-linked prādi is related to the supplied verb. A separate use
includes no such link. We set aside karmapravacanīya analyses. Tracks
are supplied before these two accent rules, with the pitch of the whole
finite verb settled independently.
-/

namespace Panini.Derivation.Particles

open Batch

/-- Normalized spelling to typed key. In particular ā is āṅ and ud is ut.
Both lists are aligned in their traditional sequence. -/
def lexicon := B015.pradi.zip B016.pradi

theorem keys :
    lexicon.map Prod.fst = B015.pradi ∧ lexicon.map Prod.snd = B016.pradi ∧
    B015.pradi.Nodup ∧ B016.pradi.Nodup ∧
    lexicon.lookup "ā" = some .aang ∧ lexicon.lookup "ud" = some .ut := by decide

theorem keyDomain (w : String) :
    (lexicon.lookup w).isSome ↔ w ∈ B015.pradi := by
  rw [List.lookup_isSome_iff, ← keys.1, List.mem_map]
  simp only [beq_iff_eq, eq_comm (a := w)]

theorem keyMember {w : String} {k : B016.Word} (h : lexicon.lookup w = some k) :
    k ∈ B016.pradi := by
  obtain ⟨xs, ys, he, _⟩ := List.lookup_eq_some_iff.mp h
  rw [← keys.2.1, he]
  simp

/-- Non-prādi cases in this restricted vocabulary have no gati entry.
Only the action-linked reading supplies a verb to the classifier. -/
def linked (w : String) (u : B015.Use) (v : B016.Verb) : Bool :=
  match lexicon.lookup w with
  | none => false
  | some k =>
    let rel := if u = .withAction then some v else none
    decide ((B016.classify (B016.particle k) rel).gati = .required)

-- coverage: 1.4.59 | linked_iff | Upasarga from the written key and its use determines the linked reading in this inventory.
-- coverage: 1.4.60 | linked_iff | Typed obligatory gati agrees with the independent upasarga computation across all normalized prādi keys.
-- connects: Panini.Batch.B015 | Panini.Batch.B016 | linked_iff | Compare string-based tags and typed gati after resolving the spelling.
theorem linked_iff (w : String) (u : B015.Use) (v : B016.Verb) :
    linked w u v ↔ .upasarga ∈ B015.tags w u := by
  rw [B015.upasarga_iff, ← keyDomain]
  unfold linked
  cases h : lexicon.lookup w with
  | none => simp
  | some k =>
    have hc : B016.classify (B016.particle k) (some v) = ⟨.required, true⟩ :=
      (B016.combinedDesignation ..).mpr ⟨by simp, rfl, keyMember h⟩
    cases u <;> simp [hc, B016.unlinked]

def names (w : String) (u : B015.Use) (v : B016.Verb) :=
  B015.tags w u ++ if linked w u v then [.gati] else []

-- coverage: 1.4.56 | three_names | Inherited nipāta remains present alongside both names in the 1.4.59–60 prādi reading.
-- coverage: 1.4.58 | three_names | Non-substantial prādi keeps nipāta even without a verb. All three names require an action link.
theorem three_names (w : String) (u : B015.Use) (v : B016.Verb) :
    (names w u v = [.nipata, .upasarga, .gati] ↔ w ∈ B015.pradi ∧ u = .withAction) ∧
    (w ∈ B015.pradi → (.nipata ∈ names w u v ↔ u ≠ .substance)) := by
  by_cases hp : w ∈ B015.pradi <;> by_cases hc : w ∈ B015.cadi <;>
    cases u <;> simp [names, linked_iff, B015.upasarga_iff, B015.tags, B015.inContext, hp, hc]

-- coverage: 1.4.57 | cadi_effect | For the seven cādi readings, lone nipāta coincides with default su loss and never licenses preverb accent.
-- connects: Panini.Derivation.IndeclinablePractice | Panini.Batch.B015 | cadi_effect | A lexical su probe without independent svarādi entries distinguishes substantial use.
theorem cadi_effect (w : String) (u : B015.Use) (v : B016.Verb) (hc : w ∈ B015.cadi) :
    linked w u v = false ∧
    (names w u v = [.nipata] ↔ u ≠ .substance) ∧
    (IndeclinablePractice.defaultSu (IndeclinablePractice.lexical [] w u) = [[]] ↔
      names w u v = [.nipata]) := by
  have disj : ∀ x ∈ B015.cadi, x ∉ B015.pradi := by decide
  have hf : linked w u v = false := by
    simp [Bool.eq_false_iff, linked_iff, B015.upasarga_iff, disj w hc]
  simp [names, hf, B015.cadi_nipata _ _ hc, IndeclinablePractice.contextual_loss, hc]

structure Token where
  key : String
  use : B015.Use
  track : B185.Track

def Token.before (t : Token) (v : B016.Verb) := linked t.key t.use v

/-- A non-gati blocks lowering across it. Its own accent is left alone
by these two rules. No separate rule for cādi pitch is being applied. -/
def accents (v : B016.Verb) (verb : B185.Track) : List Token → List B185.Track
  | [] => []
  | [t] => [if t.before v ∧ .high ∈ verb then B185.lower t.track else t.track]
  | t :: q :: rest =>
    (if t.before v ∧ q.before v then B185.lower t.track else t.track) ::
      accents v verb (q :: rest)

theorem eligible (t : Token) (v : B016.Verb) :
    t.before v ↔ t.key ∈ B015.pradi ∧ t.use = .withAction :=
  (linked_iff ..).trans (B015.upasarga_iff ..)

-- coverage: 8.1.70 | chain | For arbitrarily many contiguous action-linked prādi tokens, local adjacency gives the full gati-chain calculation.
-- connects: Panini.Batch.B016 | Panini.Batch.B185 | chain | Compute eligibility before comparing token-level accent to the homogeneous preverb algorithm.
theorem chain (v : B016.Verb) (verb : B185.Track) (ts : List Token)
    (h : ∀ t ∈ ts, t.key ∈ B015.pradi ∧ t.use = .withAction) :
    accents v verb ts = B185.gatiChain verb (ts.map Token.track) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht := (eligible t v).mpr (h t (by simp))
    cases ts with
    | nil => simp [accents, ht, B185.gatiChain]
    | cons q rest =>
      have hq := (eligible q v).mpr (h q (by simp))
      have hr := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [accents, ht, hq, and_self, ↓reduceIte, hr, List.map_cons, B185.gatiChain]

-- coverage: 8.1.71 | terminal_change | With a high on the input particle, actual change recovers prādi status, its link and a high in the root or the ending.
theorem terminal_change (v : B016.Verb) (t : Token) (root ending : B185.Track)
    (high : .high ∈ t.track) :
    accents v (root ++ ending) [t] ≠ [t.track] ↔
      (t.key ∈ B015.pradi ∧ t.use = .withAction) ∧
        (.high ∈ root ∨ .high ∈ ending) := by
  have changed : B185.lower t.track ≠ t.track := by
    intro he
    have bad := (B185.lower_spec t.track).2 .high (by rw [he]; exact high)
    contradiction
  simp [accents, eligible, changed, and_assoc, Classical.or_iff_not_imp_left]

/-- The high in the ending suffices, but an intervening non-gati
prevents the first lowering. The supplied tracks are test data. -/
theorem chain_break :
    accents .kr [.low, .high] [⟨"abhi", .withAction, [.high, .low]⟩,
        ⟨"ud", .withAction, [.high]⟩] = [[.low, .low], [.low]] ∧
    accents .kr [.low] [⟨"abhi", .withAction, [.high, .low]⟩,
        ⟨"ud", .withAction, [.high]⟩] = [[.low, .low], [.high]] ∧
    accents .kr [.high] [⟨"abhi", .withAction, [.high, .low]⟩,
        ⟨"ca", .separate, [.low]⟩, ⟨"ud", .withAction, [.high]⟩] =
        [[.high, .low], [.low], [.low]] := by decide

/-! ## Gati followed by a gerund of kṛ or han

Ordinary, affirmative, non-repeated sequence, no other cause of a
compound. As in B016, gati supplies a compulsory compound with this kṛt
and hence lyap. We take the two right-member alternations from the
Kāśikā, without deriving the internal phonology of hatya or kṛtya.
The absence of a license at this stage only excludes this construction.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.21.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.60.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.61.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.62.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.63.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.65.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.66.htm
-/

inductive Root where
  | kr | han
  deriving DecidableEq

def Root.verb : Root → B016.Verb
  | .kr => .kr
  | .han => .han

def Root.right (r : Root) (g : Bool) : String :=
  match r with
  | .kr => (IndeclinablePractice.rightMember g).1
  | .han => if g then "hatya" else "hatvā"

/-- Preserve each decision until the final junction operation. -/
def members (r : Root) (x : B016.Expression) (a b : B058.Event) :=
  if B058.sequenceForms a b (.plain 0) = [.single .ktva] then
    (IndeclinablePractice.decisions x r.verb).reverse.map fun g => (g, r.right g)
  else []

-- coverage: 3.4.21 | member_iff | Within the plain sequence analysis both kṛ and han branches require the same actor and strict precedence.
-- connects: Panini.Batch.B058 | Panini.Derivation.IndeclinablePractice | member_iff | Temporal licensing controls every output of the resolved gati decisions.
theorem member_iff (r : Root) (x : B016.Expression) (a b : B058.Event)
    (g : Bool) (right : String) :
    (g, right) ∈ members r x a b ↔
      B058.prior a b ∧ g ∈ B016.paths x r.verb ∧ r.right g = right := by
  unfold members
  rw [IndeclinablePractice.gati_agreement]
  by_cases h : B058.prior a b
  · rw [if_pos ((B058.earlierAgent a b).mpr h)]
    simp only [h, true_and, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨_, hp, rfl, hr⟩
      exact ⟨hp, hr⟩
    · rintro ⟨hp, hr⟩
      exact ⟨g, hp, rfl, hr⟩
  · simp [B058.earlierAgent, h, show ¬(a.actor = b.actor ∧ a.finish < b.start) from h]

theorem kr_projection (x : B016.Expression) (a b : B058.Event) :
    (members .kr x a b).map (fun p => (p.2, [[]])) =
      IndeclinablePractice.gerunds x a b := by
  unfold members IndeclinablePractice.gerunds
  split
  · rw [List.map_map]
    apply congrArg (fun f : Bool → String × List (List String) =>
      (IndeclinablePractice.decisions x .kr).reverse.map f)
    funext g
    cases g <;> rfl
  · rfl

/-- Write the boundary only after establishing the right member.
The function may offer several spellings of a single grammatical path. -/
def surface (r : Root) (x : B016.Expression) (write : Bool → String → List String)
    (a b : B058.Event) :=
  (members r x a b).flatMap fun p => write p.1 p.2

theorem surface_single (r : Root) (x : B016.Expression) (write : Bool → String → List String)
    (a b : B058.Event) (g : Bool) (h : B016.paths x r.verb = [g]) :
    surface r x write a b =
      if B058.prior a b then write g (r.right g) else [] := by
  unfold surface members
  rw [IndeclinablePractice.gati_agreement, h]
  by_cases hp : B058.prior a b
  · simp [hp, (B058.earlierAgent a b).mpr hp]
  · simp [hp, mt (B058.earlierAgent a b).mp hp]

/-- Compact sandhi spelling without word spaces. The left allomorphs
before k and h (including alaṅ-, mano-) are supplied. Only the boundary
of puras below is computed by the visarga rules. -/
def join (pre : String) (_ : Bool) (right : String) := [pre ++ right]

/-- Six pairs of lexical item and following root, as in the local
examples. The sense is a diagnostic feature. A failed test predicts
only the absence of this gati license. In particular, we do not try to
assign semantics to every combination of a word and an arbitrary sense.
The special upasarga treatment of antar for other operations in the
vārttika is outside the gerund test. -/
inductive Reading where
  | sat | asat | alam | antar | kane | manas
  deriving DecidableEq, Repr

namespace Reading

def word : Reading → B016.Word
  | .sat => .sat
  | .asat => .asat
  | .alam => .alam
  | .antar => .antar
  | .kane => .kane
  | .manas => .manas

def first : Reading → String
  | .sat => "sat"
  | .asat => "asat"
  | .alam => "alaṅ"
  | .antar => "antar"
  | .kane => "kaṇe"
  | .manas => "mano"

def root : Reading → Root
  | .sat | .asat | .alam => .kr
  | .antar | .kane | .manas => .han

def condition (p : Reading) (s : B016.Sense) : Bool :=
  match p with
  | .sat => decide (s = .respect)
  | .asat => decide (s = .disrespect)
  | .alam => decide (s = .adornment)
  | .antar => decide (s ≠ .takingPossession)
  | .kane | .manas => decide (s = .satiety)

def forms (p : Reading) (s : B016.Sense) (a b : B058.Event) :=
  surface p.root (B016.particle p.word s) (join p.first) a b

theorem exact_forms (p : Reading) (s : B016.Sense) (a b : B058.Event) :
    p.forms s a b = if B058.prior a b then
      [p.first ++ p.root.right (p.condition s)] else [] := by
  unfold forms
  apply surface_single
  cases p with
  | sat => exact (B016.respectPair .kr s).1
  | asat => exact (B016.respectPair .kr s).2
  | alam => exact B016.ornament .kr s
  | antar => exact B016.excludePossession .han s
  | kane => exact (B016.satiation .han s).1
  | manas => exact (B016.satiation .han s).2

theorem distinguish (p : Reading) (g g' : Bool) :
    p.first ++ p.root.right g = p.first ++ p.root.right g' ↔ g = g' := by
  cases p <;> cases g <;> cases g' <;> decide

end Reading

-- coverage: 1.4.63 | reading_iff | A sat or asat gerund in -kṛtya recovers the appropriate respect or disrespect feature, in addition to event licensing.
-- coverage: 1.4.64 | reading_iff | In the alam plus kṛ test only adornment yields alaṅkṛtya.
-- coverage: 1.4.65 | reading_iff | Antar with han yields antarhatya outside possession, antarhatvā for possession.
-- coverage: 1.4.66 | reading_iff | Kaṇe and manas with han distinguish satiety from the ordinary hatvā reading.
-- connects: Panini.Batch.B016 | Panini.Batch.B058 | reading_iff | Recover both the sense test and the event relation from either of the two gerund forms.
theorem reading_iff (p : Reading) (s : B016.Sense) (a b : B058.Event) (g : Bool) :
    p.first ++ p.root.right g ∈ p.forms s a b ↔
      B058.prior a b ∧ g = p.condition s := by
  rw [Reading.exact_forms]
  by_cases h : B058.prior a b <;> simp [h, Reading.distinguish]

/-- Bare khāṭ or quoted khāṭ followed by iti. These are the only
intervening-token possibilities admitted for the printed sequence. -/
def echo (quoted : Bool) (a b : B058.Event) :=
  surface .kr (.imitation (if quoted then ["iti"] else []))
    (join (if quoted then "khāḍiti" else "khāṭ")) a b

-- coverage: 1.4.62 | echo_result | With khāṭ, intervening iti removes the compound license while preserving a licensed temporal ktvā.
theorem echo_result (quoted : Bool) (a b : B058.Event) :
    echo quoted a b = if B058.prior a b then
      if quoted then ["khāḍitikṛtvā"] else ["khāṭkṛtya"] else [] := by
  cases quoted
  · exact surface_single .kr (.imitation []) (join "khāṭ") a b true rfl
  · exact surface_single .kr (.imitation ["iti"]) (join "khāḍiti") a b false rfl

/-! ### The cvi branch

We compute one offered 5.4.50 derivative, śukla with kṛ. Absence of
this option says nothing about paraphrases or sāti. On the surviving
branch the output of the earlier stem operation is known to end in
short a. Split off that a for the vowel operation in B178.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.32.htm
-/

def whitening (s : B117.Scope) (subject : Bool) (a b : B058.Event) : List String :=
  match B117.cvi "śukla" s subject .kr with
  | none => []
  | some stem =>
    let left := B178.ordinary ⟨stem.dropRight 1, .a⟩ .cvi
    surface .kr (.derived [.cvi]) (join left) a b

-- coverage: 1.4.61 | whitening_result | An actually offered cvi on śukla with kṛ yields compulsory gati and kṛtya in a licensed gerund.
-- coverage: 7.4.32 | whitening_result | Replace the final a of the admitted śukla stem by ī before adjoining the right member.
-- connects: Panini.Batch.B117 | Panini.Batch.B178 | whitening_result | The derivative offer supplies the stem to the cvi vowel operation.
-- connects: Panini.Batch.B178 | Panini.Batch.B016 | whitening_result | The cvi output joins the required gati branch of the gerund.
theorem whitening_result (s : B117.Scope) (subject : Bool) (a b : B058.Event) :
    whitening s subject a b =
      if subject ∧ s.novel ∧ B058.prior a b then ["śuklīkṛtya"] else [] := by
  have hc : B117.cvi "śukla" s subject .kr =
      if subject ∧ s.novel then some "śukla" else none := by
    simp [B117.cvi, B117.basic, B117.offer, show B117.beforeCvi "śukla" = "śukla" by rfl]
  unfold whitening
  rw [hc]
  by_cases h : subject ∧ s.novel
  · rw [if_pos h]
    change surface .kr (.derived [.cvi]) (join (B178.ordinary ⟨"śukl", .a⟩ .cvi)) a b = _
    rw [(B178.cviA "śukl").1, surface_single _ _ _ _ _ true rfl]
    simp only [h.1, h.2, true_and]
    rfl
  · rw [if_neg h, if_neg (fun ha => h ⟨ha.1, ha.2.1⟩)]

-- coverage: 5.4.50 | whitening_iff | Recover the transforming subject, universal initial absence and at least one newly white part in the supplied scope.
theorem whitening_iff (s : B117.Scope) (subject : Bool) (a b : B058.Event) :
    "śuklīkṛtya" ∈ whitening s subject a b ↔
      subject = true ∧
      (∀ ps ∈ s.objects, ∀ p ∈ ps, p.before = false) ∧
      (∃ ps ∈ s.objects, ∃ p ∈ ps, p.after = true) ∧ B058.prior a b := by
  rw [whitening_result]
  simp [B117.Scope.novel, and_assoc]

/-! ### Puras with kṛ

At the visarga stage B193 takes the pre-visarga string. In the
compact transcription ẖ represents jihvāmūlīya. External and compound
boundaries both print without spaces. The morphological contrast
is between the indeclinable and an inflected form of pur.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.40.htm
-/

def junction (g : Bool) (right : String) :=
  B193.forms { left := "pura", right := right, link := if g then .gati else .free }

def puras (m : B016.Morph) (a b : B058.Event) :=
  surface .kr (.lexical .puras m .ordinary) junction a b

-- coverage: 1.4.67 | puras_result | Indeclinability controls both gerund formation and the initial member's sibilant in puras with kṛ.
-- coverage: 8.3.40 | puras_result | The gati reading produces the dental s before kṛtya while the declined homonym lacks this substitution.
-- coverage: 8.3.37 | puras_result | A free inflected puraḥ before kṛtvā permits both ordinary visarga and jihvāmūlīya.
-- connects: Panini.Batch.B016 | Panini.Batch.B193 | puras_result | The same gati decision is consumed twice, first by the gerund and then by the visarga site.
theorem puras_result (m : B016.Morph) (a b : B058.Event) :
    puras m a b = if B058.prior a b then
      if m = .indeclinable then ["puraskṛtya"] else ["puraḥkṛtvā", "puraẖkṛtvā"]
      else [] := by
  unfold puras
  rw [surface_single _ _ _ _ _ _ (B016.purasMorphology .kr m)]
  cases m <;> rfl

/-- Independent choice of the junction and the right member would
overgenerate. Even the two spellings of the free case have one source. -/
theorem puras_inverse (m : B016.Morph) (a b : B058.Event) :
    ("puraskṛtya" ∈ puras m a b ↔ B058.prior a b ∧ m = .indeclinable) ∧
    ((puras m a b).length = 2 ↔ B058.prior a b ∧ m = .inflected) ∧
    "puraḥkṛtya" ∉ puras m a b ∧ "puraskṛtvā" ∉ puras m a b := by
  by_cases h : B058.prior a b <;> cases m <;> rw [puras_result] <;>
    simp only [h, ↓reduceIte] <;> decide

private def early : B058.Event := ⟨1, 0, 1, by decide⟩
private def later : B058.Event := ⟨1, 2, 3, by decide⟩
private def different : B058.Event := ⟨2, 2, 3, by decide⟩

theorem examples :
    Reading.sat.forms .respect early later = ["satkṛtya"] ∧
    Reading.sat.forms .ordinary early later = ["satkṛtvā"] ∧
    Reading.asat.forms .disrespect early later = ["asatkṛtya"] ∧
    Reading.alam.forms .adornment early later = ["alaṅkṛtya"] ∧
    Reading.antar.forms .ordinary early later = ["antarhatya"] ∧
    Reading.antar.forms .takingPossession early later = ["antarhatvā"] ∧
    Reading.kane.forms .satiety early later = ["kaṇehatya"] ∧
    Reading.manas.forms .satiety early later = ["manohatya"] ∧
    Reading.manas.forms .ordinary early later = ["manohatvā"] ∧
    Reading.manas.forms .satiety early different = [] ∧
    puras .indeclinable later early = [] ∧
    puras .inflected early later = ["puraḥkṛtvā", "puraẖkṛtvā"] ∧
    whitening (.item [B117.marked]) true early later = ["śuklīkṛtya"] ∧
    whitening (.item [⟨true, true⟩]) true early later = [] := by decide

end Panini.Derivation.Particles
