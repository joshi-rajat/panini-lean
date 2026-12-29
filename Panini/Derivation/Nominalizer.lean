import Panini.Batch.B008
import Panini.Batch.B050
import Panini.Batch.B051
import Panini.Batch.B052
import Panini.Batch.B053
import Panini.Batch.B170

/-!
# Grah with ap or ghañ

One lexical root and at most one preverb. We compare the ordinary
action reading with the special senses of 3.3.35–36, 45–47, 51–53 and
70. The Vedic h/bh forms, other suffixes, the pervasion construction
of 3.3.44, external sandhi, accent and inflection are outside this study.
The output is an unaccented IAST stem. For sam before g we keep B050's
homorganic spelling saṅ, with no alternative spelling in the analyzer.

Special readings are restricted to their illustrative environments.
We take a balance cord or rein as a conventionally named instrument,
the dice stake as a conventionally named object of taking, and the
others as actions. We follow the Kāśikā's derivation of glaha from
grah and leave its alternative analysis from glah open. Failure on an
unpaired reading, a mere ray of light, or an inapplicable description
of rain means that no lexical entry was requested successfully here.
We independently test what the affix rules alone would offer.

Readings and examples
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
  (especially 3.3.36 on the grip and 3.3.53 on the rein)
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.19.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.35.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.45.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.46.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.47.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.51.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.52.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.58.htm
* https://sanskritvidya.com/panini/3/3/70
* https://sanskritvidya.com/panini/1/3/8
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
-/

namespace Panini.Derivation.Nominalizer

open Batch

inductive Prefix where
  | bare | ud | sam | ava | ni | pra | pari
  deriving DecidableEq, Repr

def Prefix.early : Prefix → B050.Preverb
  | .bare => .bare
  | .ud => .ud
  | .sam => .sam
  | .ava => .ava
  | .ni => .ni
  | .pra => .pra
  | .pari => .pari

def Prefix.later : Prefix → B051.Preverb
  | .bare => .bare
  | .ud => .ud
  | .sam => .sam
  | .ava => .ava
  | .ni => .ni
  | .pra => .pra
  | .pari => .pari

inductive Reading where
  | ordinary | grip | gatherGrain | curse | desire | sacrifice
  | rain (due fell : Bool)
  | cord (use : B051.CordUse) (merchant : Bool)
  | lightRay | stake
  deriving DecidableEq, Repr

def Reading.early : Reading → B050.Sense
  | .grip => .fist
  | .gatherGrain => .grain
  | .sacrifice => .sacrifice
  | .stake => .dice
  | _ => .ordinary

def Reading.later : Reading → B051.Sense
  | .curse => .curse
  | .desire => .desireToObtain
  | .sacrifice => .sacrifice
  | .rain due fell => .rain due fell
  | .cord use m => .cord use m
  | .lightRay => .lightRay
  | _ => .ordinary

def Reading.role : Reading → B053.Role
  | .cord .. => .instrument
  | .stake => .patient
  | _ => .event

def paired (p : Prefix) : Reading → Bool
  | .ordinary => true
  | .grip | .gatherGrain => p == .sam
  | .curse => p == .ava || p == .ni
  | .desire => p == .pra
  | .sacrifice => p == .pari
  | .rain due fell => p == .ava && due && !fell
  | .cord use _ => p == .pra && use != .other
  | .lightRay => false
  | .stake => p == .bare

/-- An action without a pervasion assertion uses the empty survey. -/
def useOf (u : B053.Use) : B051.Use :=
  if u.role == .event then .action [] else .role (u.role == .agent) u.named

def prior (p : Prefix) (s : Reading) (u : B053.Use) : List B051.Affix :=
  B051.select .grah p.later s.later (useOf u)

-- coverage: 3.3.18 | meaning | Action proposals without pervasion are admitted independently of the naming flag.
-- coverage: 3.3.19 | meaning | In the shared role inventory only conventional non-agent names extend the action comparison.
-- connects: Panini.Batch.B051 | Panini.Batch.B053 | meaning | The two models give exactly the same semantic gate before lexical restrictions.
theorem meaning (p : Prefix) (s : Reading) (u : B053.Use) :
    prior p s u = if B053.eligible u then B051.choices .grah p.later s.later else [] := by
  cases u with
  | mk role named => cases role <;> cases named <;> rfl

def early (p : Prefix) (s : Reading) : Bool :=
  (B050.selectGhan p.early .grah s.early).isSome

-- coverage: 3.3.35 | early_iff | Ud takes ghañ independently of the special sense in ordinary speech.
-- coverage: 3.3.36 | early_iff | With sam the early ghañ prescription isolates the grip, excluding grain collection.
-- coverage: 3.3.58 | early_iff | Grah has lexical ap before any special preverb and sense exceptions.
-- connects: Panini.Batch.B050 | Panini.Batch.B051 | early_iff | The later batch already accounts for ud. Its preverb-only prior does not see the sam grip.
theorem early_iff (p : Prefix) (s : Reading) :
    B051.defaultOf .grah p.later = .ap ∧
    (B051.prior .grah p.later = .ghan ↔ p = .ud) ∧
    (early p s = true ↔ p = .ud ∨ (p = .sam ∧ s = .grip)) := by
  have h : s.early = .fist ↔ s = .grip := by cases s <;> simp [Reading.early]
  cases p <;> simp [early, B050.selectGhan, B050.allow, Prefix.early, Prefix.later,
    B051.prior, B051.defaultOf, h]

/-- Transfer the earlier strong-grade licence only after checking that
the semantic domain has supplied a proposal. -/
def combined (p : Prefix) (s : Reading) (u : B053.Use) : List B051.Affix :=
  let xs := prior p s u
  if early p s && !xs.isEmpty then [.ghan] else xs

-- connects: Panini.Batch.B050 | Panini.Batch.B051 | revision_iff | The earlier rule alters the later selector only in the eligible fist-grip reading.
theorem revision_iff (p : Prefix) (s : Reading) (u : B053.Use) :
    combined p s u ≠ prior p s u ↔
      B053.eligible u = true ∧ p = .sam ∧ s = .grip := by
  rw [combined, meaning]
  cases h : B053.eligible u with
  | false => simp
  | true =>
    by_cases he : early p s = true
    · rcases (early_iff p s).2.2.mp he with rfl | ⟨rfl, rfl⟩
      · have hx : B051.choices .grah Prefix.ud.later s.later = [.ghan] := by
          cases s <;> rfl
        simp [he, hx]
      · decide
    · simp [he]
      exact fun hp hs => he ((early_iff p s).2.2.mpr (.inr ⟨hp, hs⟩))

inductive Suffix where
  | ap | ghan
  deriving DecidableEq, Repr

def Suffix.affix : Suffix → B051.Affix
  | .ap => .ap
  | .ghan => .ghan

def decode? : B051.Affix → Option Suffix
  | .ap => some .ap
  | .ghan => some .ghan
  | _ => none

def choices (p : Prefix) (s : Reading) (u : B053.Use) : List Suffix :=
  if paired p s && u.role == s.role then (combined p s u).filterMap decode? else []

/-- Independent description of the affix competition before filtering
the preverb and sense for the lexical examples. -/
inductive Choice where
  | short | long | both
  deriving DecidableEq, Repr

def rule : Prefix → Reading → Choice
  | .ud, _ | .sam, .grip | .ava, .curse | .ni, .curse
  | .pra, .desire | .pari, .sacrifice => .long
  | .ava, .rain true false | .pra, .cord .suspendBalance _
  | .pra, .cord .controlHorses _ => .both
  | _, _ => .short

def Choice.affixes : Choice → List Suffix
  | .short => [.ap]
  | .long => [.ghan]
  | .both => [.ap, .ghan]

private theorem agree (p : Prefix) (s : Reading) :
    (if early p s then [B051.Affix.ghan] else B051.choices .grah p.later s.later) =
      (rule p s).affixes.map Suffix.affix := by
  cases s with
  | rain due fell => cases due <;> cases fell <;> cases p <;> rfl
  | cord use _ => cases use <;> cases p <;> rfl
  | _ => cases p <;> rfl

-- coverage: 3.3.45 | competition | Ava and ni with grah require ghañ for a curse.
-- coverage: 3.3.46 | competition | Only pra has the ghañ override specific to desire to obtain.
-- coverage: 3.3.47 | competition | The special sacrifice reading with pari displaces ordinary ap.
-- coverage: 3.3.51 | competition | The rain option on ava requires that rain was due and did not fall.
-- coverage: 3.3.52 | competition | Pra permits both affixes for a balance cord independently of its user's occupation.
-- coverage: 3.3.53 | competition | The same option extends to a rein and excludes other cords and a ray of light.
-- connects: Panini.Batch.B050 | Panini.Batch.B051 | competition | Exact classification of the strong, weak and optional outcomes including restored sam with a fist grip.
theorem competition (p : Prefix) (s : Reading) (u : B053.Use) :
    combined p s u =
      if B053.eligible u then (rule p s).affixes.map Suffix.affix else [] := by
  have hn := (B051.choices_sound .grah p.later s.later).1
  rw [combined, meaning, ← agree]
  cases h : B053.eligible u <;> simp [hn]

def licensed (p : Prefix) (s : Reading) (u : B053.Use) : Bool :=
  paired p s && u.role == s.role && B053.eligible u

theorem selection (p : Prefix) (s : Reading) (u : B053.Use) :
    choices p s u = if licensed p s u then (rule p s).affixes else [] := by
  have inv (k : Choice) : (k.affixes.map Suffix.affix).filterMap decode? = k.affixes := by
    cases k <;> rfl
  rw [choices, competition, licensed]
  cases (paired p s && u.role == s.role) <;> cases B053.eligible u <;> simp [inv]

theorem domain (p : Prefix) (s : Reading) (u : B053.Use) :
    choices p s u ≠ [] ↔ paired p s = true ∧ u.role = s.role ∧
      (u.role = .event ∨ (u.named = true ∧ u.role ≠ .agent)) := by
  rw [selection, ← B053.eligible_exact]
  cases rule p s <;> simp [licensed, Choice.affixes, and_assoc]

theorem optional_iff (p : Prefix) (s : Reading) (u : B053.Use) :
    choices p s u = [.ap, .ghan] ↔ licensed p s u = true ∧
      ((p = .ava ∧ s = .rain true false) ∨
       (p = .pra ∧ ∃ merchant, s = .cord .suspendBalance merchant ∨
         s = .cord .controlHorses merchant)) := by
  have opt : rule p s = .both ↔
      ((p = .ava ∧ s = .rain true false) ∨
       (p = .pra ∧ ∃ merchant, s = .cord .suspendBalance merchant ∨
         s = .cord .controlHorses merchant)) := by
    cases s with
    | rain due fell => cases due <;> cases fell <;> cases p <;> simp [rule]
    | cord use _ => cases use <;> cases p <;> simp [rule]
    | _ => cases p <;> simp [rule]
  rw [selection, ← opt]
  cases rule p s <;> cases licensed p s u <;> decide

/-! ## Reconstruct the spelling from the chosen suffix -/

def Suffix.phones : Suffix → List B008.Phone
  | .ap => [B008.oral .a, .c (.stop .labial .voiceless)]
  | .ghan => [.c (.stop .velar .voicedAsp), B008.oral .a, .c (.stop .palatal .nasal)]

def Suffix.markers (a : Suffix) :=
  (B008.analyse (.affix false false) a.phones).flatMap B008.Piece.lost

def Suffix.grade (a : Suffix) : B170.Marker :=
  if B008.Phone.c (.stop .palatal .nasal) ∈ a.markers then .nyit else .plain

def Suffix.visible (a : Suffix) : List Char :=
  (B008.surface (.affix false false) a.phones).filterMap
    (fun x => if x = B008.oral .a then some 'a' else none)

-- coverage: 1.3.3 | markers | Both final p of ap and final ñ of ghañ are markers.
-- coverage: 1.3.8 | markers | The initial velar aspirate of ghañ is also a marker.
-- coverage: 1.3.9 | markers | Exactly one oral a remains for either suffix.
-- connects: Panini.Batch.B008 | Panini.Batch.B170 | markers | The lost ñ separately supplies the trigger to the grade calculation.
theorem markers (a : Suffix) :
    a.markers = (if a = .ap then [.c (.stop .labial .voiceless)]
      else [.c (.stop .velar .voicedAsp), .c (.stop .palatal .nasal)]) ∧
    B008.surface (.affix false false) a.phones = [B008.oral .a] ∧
    a.visible = ['a'] ∧ (a.grade = .nyit ↔ a = .ghan) := by
  cases a <;> decide

-- coverage: 7.2.116 | length | The actual marker sets produce long ā only with ghañ on a penultimate a before a consonant.
theorem length (before : List Char) (last : Char) (hc : B170.vocalic last = false)
    (a : Suffix) :
    B170.strengthen (.ordinary a.grade) (before ++ ['a',last]) =
      before ++ [if a = .ghan then 'A' else 'a',last] := by
  cases a with
  | ap => rfl
  | ghan => exact B170.marked_penultimate before last .nyit (.inl rfl) hc

/-- The r/l operation is local to the lexical root. A preceding pari
is never modified by it. -/
def base (stake : Bool) : List Char :=
  (B050.spelling .grah).data.map fun c => if stake && c == 'r' then 'l' else c

def rootStem (stake : Bool) (a : Suffix) : String :=
  String.mk (B170.strengthen (.ordinary a.grade) (base stake) ++ a.visible)

/-- Only A and N need transliteration in the generated SLP1 words. -/
def iast (s : String) : String :=
  String.mk (s.data.map fun c => match c with | 'A' => 'ā' | 'N' => 'ṅ' | _ => c)

def spell (p : Prefix) (a : Suffix) (stake : Bool) : String :=
  iast (B050.join p.early (rootStem stake a))

def stem (p : Prefix) (s : Reading) (a : Suffix) := spell p a (s == .stake)

def derive (p : Prefix) (s : Reading) (u : B053.Use) : List String :=
  (choices p s u).map (stem p s)

-- connects: Panini.Batch.B050 | Panini.Batch.B170 | boundary | Both grades of grah joined to all seven preverbs agree with the earlier net realization.
-- connects: Panini.Batch.B051 | Panini.Batch.B170 | boundary | Independent IAST root parts agree with the marker-driven grade followed by the surviving exponent.
theorem boundary (p : Prefix) (a : Suffix) :
    B051.render .grah a.affix = some (iast (rootStem false a)) ∧
    spell p a false =
      iast (if a = .ghan then B050.realize p.early .grah .regular
        else B050.weak p.early .grah) := by
  cases p <;> cases a <;> decide

-- coverage: 3.3.70 | dice | The conventional stake in the unprefixed reading retains ap and selects l. Ordinary graha retains r.
-- connects: Panini.Batch.B051 | Panini.Batch.B052 | dice | Inherited ap followed by the local liquid alternation agrees with both lexical forms.
-- connects: Panini.Batch.B052 | Panini.Batch.B170 | dice | No long grade is introduced on either ap form.
theorem dice (stake : Bool) :
    let s := if stake then Reading.stake else .ordinary
    let u : B053.Use := if stake then ⟨.patient, true⟩ else B053.action
    choices .bare s u = [.ap] ∧ (B052.grah stake).affix = .ap ∧
    derive .bare s u = [(B052.grah stake).stem] ∧
    derive .bare s u = [if stake then "glaha" else "graha"] := by
  cases stake <;> decide

theorem stake_iff (p : Prefix) (u : B053.Use) (a : Suffix) :
    a ∈ choices p .stake u ↔
      p = .bare ∧ u.role = .patient ∧ u.named = true ∧ a = .ap := by
  rw [selection]
  cases p <;> simp [licensed, paired, B053.eligible, Reading.role, rule, Choice.affixes]
  cases u with
  | mk role n => cases role <;> cases n <;> cases a <;> decide

/-! ## Recovering an analysis, with the preverb and sense unknown -/

def prefixes : List Prefix := [.bare, .ud, .sam, .ava, .ni, .pra, .pari]

def lexicon : List (Prefix × Reading) :=
  prefixes.map (·, .ordinary) ++
  [(.sam, .grip), (.sam, .gatherGrain), (.ava, .curse), (.ni, .curse),
   (.pra, .desire), (.pari, .sacrifice), (.ava, .rain true false),
   (.pra, .cord .suspendBalance false), (.pra, .cord .suspendBalance true),
   (.pra, .cord .controlHorses false), (.pra, .cord .controlHorses true),
   (.bare, .stake)]

theorem lexicon_iff (p : Prefix) (s : Reading) :
    (p,s) ∈ lexicon ↔ paired p s = true := by
  cases s with
  | rain d f => cases d <;> cases f <;> cases p <;> decide +kernel
  | cord use m => cases use <;> cases m <;> cases p <;> decide +kernel
  | _ => cases p <;> decide +kernel

def candidates (u : B053.Use) : List (Prefix × Reading × Suffix) :=
  lexicon.flatMap fun (p,s) => (choices p s u).map (fun a => (p,s,a))

def analyze (u : B053.Use) (w : String) : List (Prefix × Reading × Suffix) :=
  (candidates u).filter fun (p,s,a) => stem p s a == w

/-- Merchant status is part of a lexical input here. Both values are
enumerated for each instrument, even though they give the same words. -/
theorem candidate_count (u : B053.Use) :
    (candidates u).Nodup ∧ (candidates u).length =
      match u.role with
      | .event => 15
      | .instrument => if u.named then 8 else 0
      | .patient => if u.named then 1 else 0
      | _ => 0 := by
  cases u with
  | mk role n => cases role <;> cases n <;> decide +kernel

theorem unique_entries (u : B053.Use) (w : String) : (analyze u w).Nodup :=
  List.Pairwise.filter _ (candidate_count u).1

theorem analyze_iff (p : Prefix) (s : Reading) (a : Suffix) (u : B053.Use) (w : String) :
    (p,s,a) ∈ analyze u w ↔ a ∈ choices p s u ∧ stem p s a = w := by
  simp only [analyze, List.mem_filter, beq_iff_eq, candidates, List.mem_flatMap]
  constructor
  · rintro ⟨⟨⟨p',s'⟩, _, hm⟩, hw⟩
    obtain ⟨a', h, e⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    exact ⟨h, hw⟩
  · rintro ⟨ha, rfl⟩
    have hl := ((domain p s u).mp (List.ne_nil_of_mem ha)).1
    exact ⟨⟨(p,s), (lexicon_iff p s).mpr hl, List.mem_map.mpr ⟨a, ha, rfl⟩⟩, rfl⟩

theorem inverse_iff (p : Prefix) (s : Reading) (u : B053.Use) (w : String) :
    w ∈ derive p s u ↔ ∃ a, (p,s,a) ∈ analyze u w := by
  simp only [derive, List.mem_map, analyze_iff]

/-- This finite superset of the licensed spelling inputs includes
both grades for every preverb, and only one input with the lateral. -/
private def shapes : List (Prefix × Suffix × Bool) :=
  (.bare,.ap,true) :: prefixes.flatMap (fun p => [(p,.ap,false), (p,.ghan,false)])

private def renderShape (x : Prefix × Suffix × Bool) := spell x.1 x.2.1 x.2.2

private theorem shape_injective :
    ∀ x ∈ shapes, ∀ y ∈ shapes, renderShape x = renderShape y → x = y := by
  decide +kernel

private theorem shape_mem {p : Prefix} {s : Reading} {a : Suffix} {u : B053.Use}
    (h : a ∈ choices p s u) : (p, a, s == .stake) ∈ shapes := by
  by_cases hs : s = .stake
  · subst s
    obtain ⟨rfl, _, _, rfl⟩ := (stake_iff ..).mp h
    exact List.mem_cons_self
  · have he : (s == .stake) = false := by simp [hs]
    rw [he]
    cases p <;> cases a <;> decide

/-- A stem recovers its preverb, suffix and stake status, generally
without determining its exact meaning. This holds even when the
supplied semantic roles differ. -/
-- connects: Panini.Batch.B050 | Panini.Batch.B051 | homographs | Jointly selected preverbs and suffixes are recoverable despite ambiguity among the lexical readings.
theorem homographs {p q : Prefix} {s t : Reading} {a b : Suffix} {u v : B053.Use}
    (ha : a ∈ choices p s u) (hb : b ∈ choices q t v) :
    stem p s a = stem q t b ↔ p = q ∧ a = b ∧ (s = .stake ↔ t = .stake) := by
  have he : ((s == .stake) = (t == .stake)) ↔ (s = .stake ↔ t = .stake) := by
    have hs : (s == .stake) = true ↔ s = .stake := beq_iff_eq
    have ht : (t == .stake) = true ↔ t = .stake := beq_iff_eq
    rw [← hs, ← ht]
    cases (s == .stake) <;> cases (t == .stake) <;> decide
  rw [← he]
  constructor
  · intro e
    have h := shape_injective _ (shape_mem ha) _ (shape_mem hb) e
    simpa only [Prod.mk.injEq] using h
  · rintro ⟨rfl, rfl, hn⟩
    simp only [stem, hn]

theorem readings_iff {p : Prefix} {s : Reading} {a : Suffix} {u : B053.Use}
    (ha : a ∈ choices p s u) (q : Prefix) (t : Reading) (b : Suffix) (v : B053.Use) :
    (q,t,b) ∈ analyze v (stem p s a) ↔ b ∈ choices q t v ∧
      q = p ∧ b = a ∧ (t = .stake ↔ s = .stake) := by
  rw [analyze_iff]
  by_cases hb : b ∈ choices q t v
  · rw [homographs hb ha]
  · simp [hb]

/-! ## Checked contrasts -/

def instrument : B053.Use := ⟨.instrument, true⟩
def patient : B053.Use := ⟨.patient, true⟩

theorem actions :
    derive .ud .ordinary B053.action = ["udgrāha"] ∧
    derive .sam .grip B053.action = ["saṅgrāha"] ∧
    derive .sam .gatherGrain B053.action = ["saṅgraha"] ∧
    derive .ni .curse B053.action = ["nigrāha"] ∧
    derive .ava (.rain true false) B053.action = ["avagraha", "avagrāha"] ∧
    derive .pari .sacrifice B053.action = ["parigrāha"] ∧
    derive .pra .desire B053.action = ["pragrāha"] := by decide +kernel

theorem exclusions :
    derive .pra .sacrifice B053.action = [] ∧
    derive .ud .ordinary ⟨.agent, true⟩ = [] ∧
    derive .pra (.cord .suspendBalance true) ⟨.instrument, false⟩ = [] ∧
    derive .pra (.cord .other true) instrument = [] ∧
    derive .pra .lightRay instrument = [] ∧
    derive .ava (.rain false false) B053.action = [] ∧
    derive .ava (.rain true true) B053.action = [] ∧
    derive .pari .stake patient = [] ∧
    derive .bare .stake instrument = [] ∧
    combined .pra .lightRay instrument = [.ap] ∧
    combined .ava (.rain true true) B053.action = [.ap] := by decide +kernel

theorem reverse_examples :
    analyze B053.action "avagrāha" =
      [(.ava,.curse,.ghan), (.ava,.rain true false,.ghan)] ∧
    analyze B053.action "avagraha" =
      [(.ava,.ordinary,.ap), (.ava,.rain true false,.ap)] ∧
    analyze B053.action "pragrāha" = [(.pra,.desire,.ghan)] ∧
    analyze instrument "pragrāha" =
      [(.pra,.cord .suspendBalance false,.ghan), (.pra,.cord .suspendBalance true,.ghan),
       (.pra,.cord .controlHorses false,.ghan), (.pra,.cord .controlHorses true,.ghan)] ∧
    analyze patient "glaha" = [(.bare,.stake,.ap)] ∧
    analyze patient "glāha" = [] := by
  repeat' first | apply And.intro | decide +kernel

end Panini.Derivation.Nominalizer
