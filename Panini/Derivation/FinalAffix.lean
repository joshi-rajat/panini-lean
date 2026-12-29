import Panini.Batch.B016
import Panini.Batch.B117
import Panini.Batch.B118
import Panini.Batch.B127

/-!
# Long ḍāc across the change of governor in 5.4.57–67

The imitative construction allows kṛ, bhū or as. The lexical series keeps
only kṛ. For the latter we generate the 3sg present with karoti, and parse
that same spelling back to a segmented input with its possible contexts.
We inherit B117's two numerals and B118's restricted inventory. In particular
satya already presupposes a suitable use. Non-oath tags beside satya are a
negative test only and do not assign seven distinct meanings to it.
The later compound-final ḍac lies outside this fragment.

See the Kāśikā on the governor, injury terms and accommodation at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.57.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.61.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.63.htm
For gati see the commentary numbered 1.4.61–62 inside the following pages.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.60.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.61.htm
-/

namespace Panini.Derivation.FinalAffix
open Batch

def earlier : B016.Verb → B117.Verb
  | .kr => .kr | .bhu => .bhu | .as => .asRoot | _ => .other

def later : B016.Verb → B118.Verb
  | .kr => .kr | .bhu => .bhu | .as => .asRoot | _ => .other

theorem earlier_kr (v : B016.Verb) : earlier v = .kr ↔ v = .kr := by cases v <;> decide
theorem later_kr (v : B016.Verb) : later v = .kr ↔ v = .kr := by cases v <;> decide

inductive Use where
  | plough | delay | event (e : B118.Event)
  deriving Repr, DecidableEq

def bases : List B118.Base :=
  [.sapatra, .nispatra, .niskula, .sukha, .priya, .duhkha, .sula, .satya, .madra]

def laterBase? (ws : List String) : Option B118.Base :=
  bases.find? (fun b => [B118.spelling b] == ws)

theorem laterBase_iff (ws : List String) (b : B118.Base) :
    laterBase? ws = some b ↔ [B118.spelling b] = ws := by
  constructor
  · intro h
    exact beq_iff_eq.mp (List.find?_some (p := fun t => [B118.spelling t] == ws) h)
  · rintro rfl
    cases b <;> decide

def surface (ws : List String) : String := B117.dacForm (String.join ws) ++ "karoti"

theorem same_realization (b : B118.Base) : B118.inPresent b = surface [B118.spelling b] := by
  cases b <;> decide

/-- Retrieve candidates by the event, retaining satya only as a conditional
candidate on the standing assumption of a suitable satya use. -/
def byEvent : B118.Event → List B118.Base
  | .severeInjury => [.sapatra, .nispatra, .satya]
  | .emptyInterior => [.niskula, .satya]
  | .accommodate => [.sukha, .priya, .satya]
  | .oppose => [.duhkha, .satya]
  | .cook => [.sula, .satya]
  | .oath => []
  | .shave => [.madra, .satya]
  | .ordinary => [.satya]

theorem byEvent_iff (b : B118.Base) (e : B118.Event) :
    B118.eventFits b e = true ↔ b ∈ byEvent e := by
  cases b <;> cases e <;> decide

/-- Inputs are presegmented. In particular the numeral must be a separate member. -/
def licensed (ws : List String) : Use → Prop
  | .plough => match ws with
    | [s] => s ∈ ["dvitīya", "tṛtīya", "śamba", "bīja"]
    | [n, s] => n ∈ B117.numerals ∧ s = "guṇa"
    | _ => False
  | .delay => ws = ["samaya"]
  | .event e => ∃ b, [B118.spelling b] = ws ∧ b ∈ byEvent e

def derive? (ws : List String) (v : B016.Verb) : Use → Option String
  | .plough => (B117.lexicalDac ws .plough (earlier v)).map (· ++ "karoti")
  | .delay => (B117.lexicalDac ws .postpone (earlier v)).map (· ++ "karoti")
  | .event e => (laterBase? ws).bind fun b => B118.longDac? b (later v) e

-- coverage: 5.4.58 | derive_iff | The four single ploughing heads take ḍāc only with kṛ, realized with karoti.
-- coverage: 5.4.59 | derive_iff | The two segmented numeral plus guṇa inputs retain ploughing and kṛ.
-- coverage: 5.4.60 | derive_iff | Delay selects samaya with kṛ and shares the short-a substitution.
-- coverage: 5.4.61 | derive_iff | Sapatra and niṣpatra pass the severe-injury test in the kṛ series.
-- coverage: 5.4.62 | derive_iff | Niṣkula inherits the kṛ requirement and tests emptying.
-- coverage: 5.4.63 | derive_iff | Sukha and priya each require accommodation in the kṛ series.
-- coverage: 5.4.64 | derive_iff | Duḥkha uses the opposing event with kṛ.
-- coverage: 5.4.65 | derive_iff | Śūla requires cooking with kṛ in the present paradigm.
-- coverage: 5.4.66 | derive_iff | The shared kṛ analysis excludes the oath use of satya.
-- coverage: 5.4.67 | derive_iff | Madra takes ḍāc for shaving with kṛ in this inventory.
-- connects: Panini.Batch.B117 | Panini.Batch.B118 | derive_iff | The segmented and typed ḍāc selectors give one governor and one surface operation for their full lexical series.
theorem derive_iff (ws : List String) (v : B016.Verb) (u : Use) (out : String) :
    derive? ws v u = some out ↔ v = .kr ∧ licensed ws u ∧ surface ws = out := by
  cases u with
  | event e =>
    rw [derive?, Option.bind_eq_some]
    simp only [laterBase_iff, B118.present_iff, later_kr, licensed, same_realization, byEvent_iff]
    constructor
    · rintro ⟨b, rfl, hv, he, ho⟩
      exact ⟨hv, ⟨b, rfl, he⟩, ho⟩
    · rintro ⟨hv, ⟨b, rfl, he⟩, ho⟩
      exact ⟨b, rfl, hv, he, ho⟩
  | plough | delay =>
    match ws with
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ =>
      simp [derive?, B117.lexicalDac, B117.offer, licensed, surface, earlier_kr,
        apply_ite (Option.map _), and_assoc]

-- coverage: 1.4.61 | lexical_gati | A successful lexical ḍāc in this series has obligatory gati regardless of the preceding affix history.
-- connects: Panini.Batch.B016 | Panini.Batch.B117 | lexical_gati | The governor forced by the selected ḍāc licenses the actual outer affix for gati.
-- connects: Panini.Batch.B016 | Panini.Batch.B118 | lexical_gati | The later event-based derivatives retain the same obligatory gati.
theorem lexical_gati {ws : List String} {v : B016.Verb} {u : Use} {out : String}
    (h : derive? ws v u = some out) (history : List B016.Affix) :
    B016.paths (.derived (history ++ [.dac])) v = [true] := by
  rw [((derive_iff ..).mp h).1, (B016.becoming .kr history .dac).2.2]
  decide

/-! ## Inversion of the lexical series -/

def vocabulary : List (List String) :=
  [["dvitīya"], ["tṛtīya"], ["śamba"], ["bīja"], ["dvi", "guṇa"],
    ["tri", "guṇa"], ["samaya"]] ++ bases.map (fun b => [B118.spelling b])

theorem licensed_in {ws : List String} {u : Use} (h : licensed ws u) : ws ∈ vocabulary := by
  cases u with
  | event e =>
    obtain ⟨b, rfl, _⟩ := h
    exact List.mem_append_right _ (List.mem_map.mpr ⟨b, by cases b <;> decide, rfl⟩)
  | delay =>
    have hw : ws = ["samaya"] := h
    rw [hw]
    decide
  | plough =>
    apply List.mem_append_left
    match ws with
    | [] | _ :: _ :: _ :: _ => simp [licensed] at h
    | [s] =>
      simp [licensed] at h ⊢
      rcases h with h | h | h | h <;> simp [h]
    | [n, s] =>
      simp [licensed, B117.numerals] at h ⊢
      rcases h with ⟨h | h, h₂⟩ <;> simp [h, h₂]

/-- Candidate retrieval precedes the context test. The list keeps word boundaries. -/
def recover? (out : String) : Option (List String) :=
  vocabulary.find? (fun ws => surface ws == out)

theorem lookup_self : ∀ ws ∈ vocabulary, recover? (surface ws) = some ws := by decide

theorem recover_iff (out : String) (ws : List String) :
    recover? out = some ws ↔ ws ∈ vocabulary ∧ surface ws = out := by
  constructor
  · intro h
    exact ⟨List.mem_of_find?_eq_some h,
      beq_iff_eq.mp (List.find?_some (p := fun xs => surface xs == out) h)⟩
  · rintro ⟨hm, rfl⟩
    exact lookup_self ws hm

theorem recover_derived {ws : List String} {v : B016.Verb} {u : Use} {out : String}
    (h : derive? ws v u = some out) : recover? out = some ws := by
  obtain ⟨_, hu, ho⟩ := (derive_iff ..).mp h
  exact (recover_iff ..).mpr ⟨licensed_in hu, ho⟩

def contexts : List Use :=
  [.plough, .delay, .event .severeInjury, .event .emptyInterior,
   .event .accommodate, .event .oppose, .event .cook, .event .oath,
   .event .shave, .event .ordinary]

theorem contexts_all (u : Use) : u ∈ contexts := by
  cases u with
  | event e => cases e <;> decide
  | _ => decide

def readings (out : String) : List Use :=
  match recover? out with
  | none => []
  | some ws => contexts.filter fun u => (derive? ws .kr u).isSome

theorem readings_iff (out : String) (u : Use) :
    u ∈ readings out ↔ ∃ ws, derive? ws .kr u = some out := by
  constructor
  · unfold readings
    cases hw : recover? out with
    | none => simp
    | some ws =>
      intro h
      obtain ⟨_, hu⟩ := List.mem_filter.mp h
      obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.mp hu
      have eq := ((derive_iff ..).mp hw').2.2.symm.trans ((recover_iff ..).mp hw).2
      exact ⟨ws, hw'.trans (congrArg some eq)⟩
  · rintro ⟨ws, h⟩
    unfold readings
    rw [recover_derived h]
    exact List.mem_filter.mpr ⟨contexts_all u, Option.isSome_iff_exists.mpr ⟨out, h⟩⟩

theorem readings_nodup (out : String) : (readings out).Nodup := by
  unfold readings
  split
  · exact List.nodup_nil
  · exact List.Pairwise.filter _ (show contexts.Nodup by decide)

/-- Generate all candidates from a context, leaving lexical selection open. -/
def forms (u : Use) : List String := vocabulary.filterMap (fun ws => derive? ws .kr u)

theorem forms_iff (u : Use) (out : String) : out ∈ forms u ↔ u ∈ readings out := by
  rw [forms, List.mem_filterMap, readings_iff]
  constructor
  · rintro ⟨ws, _, h⟩
    exact ⟨ws, h⟩
  · rintro ⟨ws, h⟩
    exact ⟨ws, licensed_in ((derive_iff ..).mp h).2.1, h⟩

theorem ploughing_forms :
    forms .plough = ["dvitīyākaroti", "tṛtīyākaroti", "śambākaroti", "bījākaroti",
      "dviguṇākaroti", "triguṇākaroti"] ∧
    forms .delay = ["samayākaroti"] ∧ forms (.event .oath) = [] := by decide

theorem lexical_counts : ∀ ws ∈ vocabulary,
    (contexts.filter fun u => (derive? ws .kr u).isSome).length =
      if ws = ["satya"] then 7 else 1 := by decide

-- coverage: 5.4.66 | ambiguity_iff | The non-oath filter on satya gives the only multiply tagged output in this closed inventory.
theorem ambiguity_iff (out : String) : 1 < (readings out).length ↔ out = "satyākaroti" := by
  constructor
  · unfold readings
    cases hw : recover? out with
    | none => simp
    | some ws =>
      obtain ⟨hm, rfl⟩ := (recover_iff ..).mp hw
      rw [lexical_counts ws hm]
      split
      · next he => rw [he]; decide
      · simp
  · rintro rfl
    decide

theorem selected_forms :
    readings "dviguṇākaroti" = [.plough] ∧
    recover? "dviguṇākaroti" = some ["dvi", "guṇa"] ∧
    readings "samayākaroti" = [.delay] ∧
    readings "sukhākaroti" = [.event .accommodate] ∧
    readings "priyākaroti" = [.event .accommodate] ∧
    readings "duḥkhākaroti" = [.event .oppose] ∧
    .event .oath ∉ readings "satyākaroti" := by decide

theorem blocked_inputs :
    derive? ["dviguṇa"] .kr .plough = none ∧
    derive? ["samaya"] .kr .plough = none ∧
    derive? ["sukha"] .kr (.event .ordinary) = none ∧
    derive? ["satya"] .as (.event .ordinary) = none ∧
    readings "sukhakaroti" = [] ∧ readings "niṣkulābhavati" = [] := by decide

/-! ## Imitative ḍāc and the inter-copy boundary

The input names one half, as in B117. We assume an imitation whose only
vowel is short a. We use the 5.4.57 selector to gate B127's explicit
boundary operation. The case with iti instead has a different derivation.
See the Kāśikā at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.100.htm
-/

theorem shape_iff (w : String) :
    w.toList.reverse.take 2 = ['t', 'a'] ∧ 2 ≤ w.toList.count 'a' ↔
    ∃ core : List Char, 'a' ∈ core ∧ w.toList = core ++ ['a', 't'] := by
  constructor
  · rintro ⟨ht, hc⟩
    have tail : ∃ rev, w.toList.reverse = 't' :: 'a' :: rev := by
      match he : w.toList.reverse with
      | [] | [_] => rw [he] at ht; simp at ht
      | t :: a :: rest =>
        rw [he] at ht; simp at ht
        exact ⟨rest, by rw [ht.1, ht.2]⟩
    obtain ⟨rev, hr⟩ := tail
    have hw : w.toList = rev.reverse ++ ['a', 't'] := by
      simpa using congrArg List.reverse hr
    refine ⟨rev.reverse, List.count_pos_iff.mp ?_, hw⟩
    rw [hw, List.count_append] at hc
    change 2 ≤ rev.reverse.count 'a' + 1 at hc
    omega
  · rintro ⟨core, ha, hw⟩
    rw [hw, List.count_append]
    refine ⟨by simp, ?_⟩
    change 2 ≤ core.count 'a' + 1
    have := List.count_pos_iff.mpr ha
    omega

def doubled (core : List Char) : String := String.mk (core ++ ['a'] ++ core ++ ['ā'])

-- coverage: 6.1.100 | imitate_dac | Arbitrary -at halves containing earlier a produce exactly core-a-core-ā under reduplication with ḍāc.
theorem imitate_dac {w : String} {core : List Char} (ha : 'a' ∈ core)
    (hw : w.toList = core ++ ['a', 't']) :
    B127.imitate w .reduplicated .dac = [doubled core] := by
  have hv : core.reverse.any (fun c => "aāiīuūṛṝḷeo".toList.contains c) = true :=
    List.any_eq_true.mpr ⟨'a', List.mem_reverse.mpr ha, by decide⟩
  have hc : B127.coreBeforeAt w = some (String.mk core) := by
    simp only [B127.coreBeforeAt, hw, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.append_assoc, List.cons_append, hv, if_true, List.reverse_reverse]
  cases core with
  | nil => simp at ha
  | cons c cs =>
    simp [B127.imitate, hc, String.toList, B127.keepSecond, B127.Junction.surface, String.join,
      doubled, String.ext_iff]

def hasIti (xs : List String) : Bool := xs.head? == some "iti"

def imitate (w : String) (sound : Bool) (xs : List String) (v : B016.Verb) : List String :=
  if (B117.echo w sound (hasIti xs) (earlier v)).isSome then
    B127.imitate w .reduplicated .dac
  else []

theorem imitation_gati (xs : List String) (v : B016.Verb) :
    hasIti xs = false ↔ B016.paths (.imitation xs) v = [true] := by
  rw [B016.echoIti]
  cases xs <;> simp [hasIti]

theorem derived_gati (v : B016.Verb) (history : List B016.Affix) :
    (earlier v = .kr ∨ earlier v = .bhu ∨ earlier v = .asRoot) ↔
      B016.paths (.derived (history ++ [.dac])) v = [true] := by
  rw [(B016.becoming v history .dac).2.2]
  cases v <;> decide

theorem echo_licensed (w : String) (sound : Bool) (xs : List String) (v : B016.Verb)
    (history : List B016.Affix) :
    (B117.echo w sound (hasIti xs) (earlier v)).isSome = true ↔
    sound = true ∧ B016.paths (.imitation xs) v = [true] ∧
      B016.paths (.derived (history ++ [.dac])) v = [true] ∧
      ∃ core : List Char, 'a' ∈ core ∧ w.toList = core ++ ['a', 't'] := by
  rw [← shape_iff, ← derived_gati, ← imitation_gati, ← B117.echoCriterion]
  unfold B117.echo B117.offer
  split <;> simp

-- coverage: 1.4.62 | imitate_iff | Initial iti blocks the imitative ḍāc output for every continuation.
-- coverage: 5.4.57 | imitate_iff | On repeated imitations in the short-a model both gati tests, indistinctness and the two-vowel shape exactly characterize the ḍāc output.
-- connects: Panini.Batch.B117 | Panini.Batch.B127 | imitate_iff | The licensed half has enough vowels for the ḍāc boundary rewrite, with no failed or extra alternatives.
-- connects: Panini.Batch.B016 | Panini.Batch.B117 | imitate_iff | The iti and governor conditions coincide with two distinct gati judgments in this construction.
theorem imitate_iff (w : String) (sound : Bool) (xs : List String) (v : B016.Verb)
    (history : List B016.Affix) (out : String) :
    out ∈ imitate w sound xs v ↔
    sound = true ∧ B016.paths (.imitation xs) v = [true] ∧
      B016.paths (.derived (history ++ [.dac])) v = [true] ∧
      ∃ core : List Char, 'a' ∈ core ∧ w.toList = core ++ ['a', 't'] ∧ out = doubled core := by
  unfold imitate
  constructor
  · split
    · next h =>
      intro hm
      obtain ⟨hs, hi, hv, core, ha, hw⟩ := (echo_licensed w sound xs v history).mp h
      rw [imitate_dac ha hw] at hm
      exact ⟨hs, hi, hv, core, ha, hw, List.mem_singleton.mp hm⟩
    · simp
  · rintro ⟨hs, hi, hv, core, ha, hw, rfl⟩
    have h := (echo_licensed w sound xs v history).mpr ⟨hs, hi, hv, core, ha, hw⟩
    rw [if_pos h, imitate_dac ha hw]
    simp

theorem governor_and_iti_contrasts :
    imitate "paṭat" true [] .bhu = ["paṭapaṭā"] ∧
    derive? ["bīja"] .bhu .plough = none ∧
    imitate "kharaṭat" true ["as"] .as = ["kharaṭakharaṭā"] ∧
    imitate "paṭat" true ["iti", "karoti"] .kr = [] ∧
    B127.imitate "paṭat" .reduplicated .iti = ["paṭatpaṭaditi", "paṭatpaṭeti"] ∧
    imitate "paṭat" true [] .gam = [] ∧ imitate "śrat" true [] .kr = [] ∧
    imitate "damat" false [] .kr = [] := by decide

end Panini.Derivation.FinalAffix
