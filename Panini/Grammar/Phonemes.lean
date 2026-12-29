import Panini.Integration.Nasal
import Panini.Integration.Strong
import Panini.Batch.B001
import Panini.Batch.B004
import Panini.Batch.B006
import Panini.Batch.B126
import Panini.Batch.B127

/-!
# Transliteration of the shared unaccented phone inventory

Use the 42 distinct Śivasūtra representatives plus ā, ī, ū and ṝ, exactly the
phones of B163. SLP1 uses one character per phone. IAST here means the exact
lowercase precomposed tokens of Nasal, with no separators. Unknown characters
are rejected. There are no codes here for anusvāra, visarga, pluta, accent,
long vocalic l, whitespace or indicatory marks. Empty input is a valid empty
sequence. Segmentation alone does not check lexical or grammatical validity.

The coding tables come from Strong, B165 and Nasal. For the underlying sound
list see https://learnsanskrit.org/panini/shivasutras/. For the local tests
of ṭi and quantity see https://sanskritdictionary.com/panini/1-1-64 and
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/02/
-/

namespace Panini.Grammar.Phonemes

open Batch Integration
open B163 (Phone Stem)

/-- Drop only the repeated final occurrence of h. -/
def phones : Stem := sounds.dropLast.map Phone.listed ++ [.aa, .ii, .uu, .rr]

-- connects: Panini.Table | Panini.Batch.B163 | inventory_exact | Every B163 phone occurs once among the 42 representatives and four long additions.
theorem inventory_exact : phones.length = 46 ∧ phones.Nodup ∧ ∀ p : Phone, p ∈ phones := by
  refine ⟨by decide, by decide, ?_⟩
  intro p
  cases p with
  | listed x => exact List.mem_append_left _ (List.mem_map_of_mem (mem_sounds_dropLast x))
  | _ => decide

def readChar? (c : Char) : Option Phone := phones.find? (fun p => Strong.slp p == c)

theorem readChar_iff (c : Char) (p : Phone) :
    readChar? c = some p ↔ Strong.slp p = c := by
  constructor
  · intro h
    exact beq_iff_eq.mp (List.find?_some (p := fun x => Strong.slp x == c) h)
  · rintro rfl
    cases p with
    | listed x => cases x <;> decide
    | _ => decide

/-- Only a listed sound has a representative with exactly this spelling.
Do not shorten an explicit long vowel to force a match. -/
def readSound? (c : Char) : Option Sound :=
  match readChar? c with
  | some (.listed x) => some x
  | _ => none

-- connects: Panini.Batch.B165 | Panini.Integration.Strong | readSound_iff | Recover precisely the listed representatives from the extended SLP1 alphabet.
theorem readSound_iff (c : Char) (x : Sound) :
    readSound? c = some x ↔ B165.letter x = c := by
  change _ ↔ Strong.slp (.listed x) = c
  rw [← readChar_iff, readSound?]
  cases readChar? c with
  | none => simp
  | some p => cases p <;> simp

def slp (xs : Stem) : String := String.mk (xs.map Strong.slp)

def readSLP? (s : String) : Option Stem := s.data.mapM readChar?

private theorem readChars_iff (cs : List Char) (xs : Stem) :
    cs.mapM readChar? = some xs ↔ xs.map Strong.slp = cs := by
  induction cs generalizing xs with
  | nil => cases xs <;> simp
  | cons c cs ih =>
    cases h : readChar? c with
    | none =>
      cases xs with
      | nil => simp [h]
      | cons p ps => simp [h, ← readChar_iff, ih]
    | some p =>
      cases xs with
      | nil => simp [h, Option.bind_eq_some]
      | cons q qs =>
        simp [h, Option.bind_eq_some, ← readChar_iff, ih]
        exact and_comm

/-- Exact in both directions, including a failure on any string outside the
image of the shared encoder. -/
theorem readSLP_iff (s : String) (xs : Stem) : readSLP? s = some xs ↔ slp xs = s := by
  cases s
  simp [readSLP?, slp, readChars_iff]

theorem slp_roundtrip (xs : Stem) : readSLP? (slp xs) = some xs :=
  (readSLP_iff _ _).mpr rfl

theorem slp_injective {xs ys : Stem} (h : slp xs = slp ys) : xs = ys := by
  have := congrArg readSLP? h
  simpa only [slp_roundtrip, Option.some.injEq] using this

theorem reject_unknown {s : String} {c : Char} (hm : c ∈ s.data)
    (hu : readChar? c = none) : readSLP? s = none := by
  cases h : readSLP? s with
  | none => rfl
  | some xs =>
    rw [← (readSLP_iff s xs).mp h] at hm
    obtain ⟨p, _, hp⟩ := List.mem_map.mp hm
    rw [(readChar_iff c p).mpr hp] at hu
    contradiction

-- connects: Panini.Table | Panini.Batch.B165 | representatives | The original B165 SLP1 spelling of every list of table sounds decodes to the same listed phones, including repeated occurrences of h.
theorem representatives (xs : List Sound) :
    readSLP? (String.mk (xs.map B165.letter)) = some (xs.map Phone.listed) := by
  rw [readSLP_iff, slp, List.map_map]
  rfl

-- connects: Panini.Batch.B151 | Panini.Integration.Strong | reverse_storage | B151 stores SLP1 in reverse order and recovers exactly the full B163 stem when decoded.
theorem reverse_storage (xs : Stem) :
    B151.spell (Strong.encode xs) = slp xs ∧
      readSLP? (B151.spell (Strong.encode xs)) = some xs := by
  have he : B151.spell (Strong.encode xs) = slp xs := by simp [B151.spell, Strong.encode, slp]
  exact ⟨he, by rw [he, slp_roundtrip]⟩

/-! ## IAST without assumed token boundaries

Search the exact one- and two-character spellings. Longer tokens are tried
first, but the short reading is retained. Enumerating every segmentation may
take exponential space on a long sequence of ambiguous digraphs.
-/

def token? (cs : List Char) : Option Phone :=
  phones.find? (fun p => (Nasal.iast p).data == cs)

theorem token_iff (cs : List Char) (p : Phone) :
    token? cs = some p ↔ (Nasal.iast p).data = cs := by
  constructor
  · intro h
    exact beq_iff_eq.mp (List.find?_some (p := fun x => (Nasal.iast x).data == cs) h)
  · rintro rfl
    cases p with
    | listed x => cases x <;> decide
    | _ => decide

private theorem token_width (p : Phone) :
    (∃ c, (Nasal.iast p).data = [c]) ∨ (∃ c d, (Nasal.iast p).data = [c, d]) := by
  cases p with
  | listed x => cases x <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, _, rfl⟩
  | _ => exact .inl ⟨_, rfl⟩

theorem spell_data (xs : Stem) :
    (Nasal.spell xs).data = xs.flatMap fun p => (Nasal.iast p).data := by
  have aux (ys : Stem) (s : String) :
      ((ys.map Nasal.iast).foldl (· ++ ·) s).data =
        s.data ++ ys.flatMap fun p => (Nasal.iast p).data := by
    induction ys generalizing s with
    | nil => simp
    | cons p ps ih => simp [ih]
  exact aux xs ""

/-- Delay recursion so a missing token never triggers a suffix search. -/
private def branch (head : Option Phone) (rest : Unit → List Stem) : List Stem :=
  match head with
  | none => []
  | some p => (rest ()).map (p :: ·)

private theorem cons_branch (p : Phone) (ps : Stem) (head : Option Phone)
    (rest : Unit → List Stem) :
    p :: ps ∈ branch head rest ↔ head = some p ∧ ps ∈ rest () := by
  cases head <;> simp [branch]
  exact and_comm

private theorem nil_branch (head : Option Phone) (rest : Unit → List Stem) :
    [] ∉ branch head rest := by cases head <;> simp [branch]

private def scan : List Char → List Stem
  | [] => [[]]
  | c :: cs =>
    let long := match cs with
      | [] => []
      | d :: ds => branch (token? [c, d]) (fun _ => scan ds)
    long ++ branch (token? [c]) (fun _ => scan cs)

private theorem mem_scan (cs : List Char) (xs : Stem) :
    xs ∈ scan cs ↔ xs.flatMap (fun p => (Nasal.iast p).data) = cs := by
  induction xs generalizing cs with
  | nil =>
    match cs with
    | [] => simp [scan]
    | [_] | _ :: _ :: _ => rw [scan]; simp [nil_branch]
  | cons p ps ih =>
    rw [List.flatMap_cons]
    match cs with
    | [] =>
      rw [scan]
      rcases token_width p with ⟨c, hc⟩ | ⟨c, d, hc⟩ <;> simp [hc]
    | [c] =>
      rw [scan]
      simp only [List.nil_append, cons_branch, token_iff, ih]
      rcases token_width p with ⟨a, ha⟩ | ⟨a, b, ha⟩ <;> simp [ha]
    | c :: d :: ds =>
      rw [scan]
      simp only [List.mem_append, cons_branch, token_iff, ih]
      rcases token_width p with ⟨a, ha⟩ | ⟨a, b, ha⟩ <;> simp [ha, and_assoc]

def readIAST (s : String) : List Stem := scan s.data

-- connects: Panini.Integration.Nasal | Panini.Batch.B163 | mem_readIAST | The IAST parser returns precisely the segmented B163 stems whose full Nasal spellings match the input.
theorem mem_readIAST (s : String) (xs : Stem) :
    xs ∈ readIAST s ↔ Nasal.spell xs = s := by
  rw [readIAST, mem_scan, ← spell_data]
  exact ⟨fun h => congrArg String.mk h, fun h => congrArg String.data h⟩

/-- Require all candidate readings to identify the same list of phones. -/
def uniqueIAST? (s : String) : Option Stem :=
  match readIAST s with
  | [] => none
  | ys :: rest => if rest.all (· == ys) then some ys else none

/-- Exact criterion against the encoding function, independent of the search
order. A word with several spellings of its boundaries is not silently guessed. -/
theorem unique_iff (s : String) (xs : Stem) :
    uniqueIAST? s = some xs ↔
      Nasal.spell xs = s ∧ ∀ ys, Nasal.spell ys = s → ys = xs := by
  simp only [← mem_readIAST]
  unfold uniqueIAST?
  cases readIAST s with
  | nil => simp
  | cons ys rest =>
    dsimp only
    constructor
    · split
      · rename_i h
        intro eq
        obtain rfl := Option.some.inj eq
        refine ⟨List.mem_cons_self, ?_⟩
        intro zs hz
        rcases List.mem_cons.mp hz with h' | h'
        · exact h'
        · exact beq_iff_eq.mp ((List.all_eq_true.mp h) zs h')
      · intro eq; contradiction
    · rintro ⟨_, h⟩
      have he := h ys List.mem_cons_self
      subst xs
      exact if_pos (List.all_eq_true.mpr fun zs hz =>
        beq_iff_eq.mpr (h zs (List.mem_cons_of_mem _ hz)))

def slpToIAST? (s : String) : Option String := (readSLP? s).map Nasal.spell

def iastToSLP (s : String) : List String := (readIAST s).map slp

-- connects: Panini.Integration.Nasal | Panini.Integration.Strong | conversions_agree | Full IAST to SLP1 search is the exact inverse relation of the partial SLP1 to IAST rendering.
theorem conversions_agree (i s : String) :
    s ∈ iastToSLP i ↔ slpToIAST? s = some i := by
  rw [iastToSLP, List.mem_map, slpToIAST?]
  constructor
  · rintro ⟨xs, hi, rfl⟩
    rw [slp_roundtrip]
    exact congrArg some ((mem_readIAST _ _).mp hi)
  · intro h
    cases hs : readSLP? s with
    | none => simp [hs] at h
    | some xs =>
      rw [hs] at h
      exact ⟨xs, (mem_readIAST _ _).mpr (Option.some.inj h), (readSLP_iff _ _).mp hs⟩

theorem ambiguous_controls :
    iastToSLP "ai" = ["E", "ai"] ∧ iastToSLP "kh" = ["K", "kh"] ∧
    iastToSLP "ṭhau" = ["WO", "Wau", "whO", "whau"] ∧
    uniqueIAST? "ai" = none ∧ uniqueIAST? "kh" = none ∧
    uniqueIAST? "kṛ" = some [.listed .k, .listed .«ṛ»] := by decide

/-- Even a single collision prevents any deterministic reader from being
a left inverse of the unsegmented spelling function on all stems. -/
theorem no_total_inverse :
    ¬ ∃ f : String → Stem, ∀ xs, f (Nasal.spell xs) = xs := by
  rintro ⟨f, h⟩
  have one : f "ai" = [.listed .ai] := h [.listed .ai]
  have two : f "ai" = [.listed .a, .listed .i] := h [.listed .a, .listed .i]
  rw [one] at two
  contradiction

theorem rejection_controls :
    readSLP? "ka?" = none ∧ readSLP? "gaM" = none ∧ readSLP? "X" = none ∧
    readIAST "aḥ" = [] ∧ readIAST "k a" = [] ∧
    readSLP? "" = some [] ∧ readIAST "" = [[]] := by decide

/-! ## Typed alphabets, quantity and grade

B126 distinguishes the same phones using different constructors. B004
recognizes an additional X outside the common alphabet. B006 takes a
quantity request separately, so the site test below concerns eligibility
for that request and does not read duration from an isolated character.
-/

def to126 : Phone → B126.Phone
  | .listed sound => .p sound
  | .aa => .aa | .ii => .ii | .uu => .uu | .rr => .rr

def from126 : B126.Phone → Phone
  | .p sound => .listed sound
  | .aa => .aa | .ii => .ii | .uu => .uu | .rr => .rr

-- connects: Panini.Batch.B126 | Panini.Batch.B163 | form_roundtrip | Both segmented alphabets retain the complete sound order and all four extra long vowels.
theorem form_roundtrip (xs : Stem) (ys : B126.Form) :
    (xs.map to126).map from126 = xs ∧ (ys.map from126).map to126 = ys := by
  have h : from126 ∘ to126 = id := by funext p; cases p <;> rfl
  have g : to126 ∘ from126 = id := by funext p; cases p <;> rfl
  simp [List.map_map, h, g]

-- connects: Panini.Batch.B126 | Panini.Batch.B163 | vowel_agreement | Both full phone alphabets yield the same radical and vowel classification.
-- connects: Panini.Batch.B004 | Panini.Integration.Strong | vowel_agreement | The SLP1 character classifier and phone-based vowel test agree on all encodable phones.
theorem vowel_agreement (p : Phone) :
    (to126 p).radical = p.base ∧ (to126 p).vowel = B163.vowel p ∧
      B004.vowel (Strong.slp p) = B163.vowel p := by
  cases p with
  | listed sound => cases sound <;> decide
  | _ => decide

-- coverage: 1.2.27 | quantity_site | A supplied count of mātrās receives the requested quantity exactly on the shared vowel sites and at its specified duration.
-- connects: Panini.Batch.B006 | Panini.Batch.B004 | quantity_site | Use the character-level SLP1 vowel test in the representative-based duration rule.
theorem quantity_site (p : Phone) (n : Nat) (q : B006.Quantity) :
    B006.quantityAt p.base n = some q ↔
      B004.vowel (Strong.slp p) = true ∧ n = B006.matras q := by
  rw [B006.quantityAt_iff, (vowel_agreement p).2.2]
  simp [B163.vowel]

-- coverage: 1.1.64 | final_ti | On a vowel plus one consonant the ṭi slice decodes to both phones, including single aspirate consonants.
-- coverage: 1.1.65 | final_ti | The penult of the same SLP1 word decodes to the supplied vowel regardless of IAST width.
-- connects: Panini.Batch.B004 | Panini.Batch.B163 | final_ti | Transfer penult and ṭi computations to decoded B163 phones through the verified SLP1 encoder.
theorem final_ti (front : Stem) (v c : Phone)
    (hv : B163.vowel v = true) (hc : B163.vowel c = false) :
    let word := (slp (front ++ [v, c])).data
    (B004.penult word).bind readChar? = some v ∧
      (B004.ti word).bind (fun chars => readSLP? (String.mk chars)) = some [v, c] := by
  have h := B004.penult_starts_ti (front.map Strong.slp) (Strong.slp v) (Strong.slp c)
    ((vowel_agreement v).2.2.trans hv) ((vowel_agreement c).2.2.trans hc)
  simp only [slp, List.map_append, List.map_cons, List.map_nil, h.1, h.2]
  exact ⟨(readChar_iff _ _).mpr rfl, slp_roundtrip [v, c]⟩

/-- Encode all thirteen unaccented B127 vowels with their actual quantity. -/
def ofVowel : B127.V → Phone
  | .a => .listed .a | .aa => .aa | .i => .listed .i | .ii => .ii
  | .u => .listed .u | .uu => .uu | .r => .listed .«ṛ» | .rr => .rr
  | .l => .listed .«ḷ» | .e => .listed .e | .o => .listed .o
  | .ai => .listed .ai | .au => .listed .au

def asVowel? : Phone → Option B127.V
  | .listed .a => some .a | .aa => some .aa | .listed .i => some .i | .ii => some .ii
  | .listed .u => some .u | .uu => some .uu | .listed .«ṛ» => some .r | .rr => some .rr
  | .listed .«ḷ» => some .l | .listed .e => some .e | .listed .o => some .o
  | .listed .ai => some .ai | .listed .au => some .au
  | _ => none

-- connects: Panini.Batch.B127 | Panini.Integration.Nasal | vowel_text | Every B127 vowel is represented by its own IAST token with an exact inverse.
theorem vowel_text (v : B127.V) :
    asVowel? (ofVowel v) = some v ∧ Nasal.iast (ofVowel v) = v.text := by
  cases v <;> exact ⟨rfl, rfl⟩

theorem asVowel_exact (p : Phone) :
    (asVowel? p).map ofVowel = if B163.vowel p then some p else none := by
  cases p with
  | listed sound => cases sound <;> decide
  | _ => decide

-- connects: Panini.Batch.B165 | Panini.Batch.B127 | grade_agreement | All thirteen SLP1 strengthenings agree with the IAST vṛddhi table, including both trailing liquids.
theorem grade_agreement (v : B127.V) :
    slpToIAST? (B165.grade (Strong.slp (ofVowel v))) = some v.vrddhi := by
  cases v <;> decide

def widen : B001.V → B127.V
  | .a => .a | .aa => .aa | .i => .i | .ii => .ii | .u => .u | .uu => .uu
  | .e => .e | .ai => .ai | .o => .o | .au => .au

-- coverage: 1.1.1 | grade_after_a | On the ten B001 vowels, agreement of the ordinary a-junction with the independently encoded strengthened vowel identifies exactly the vṛddhi outputs.
-- connects: Panini.Batch.B001 | Panini.Batch.B165 | grade_after_a | Distinguish the realized a-junctions that actually agree with SLP1 strengthening.
theorem grade_after_a (v : B001.V) :
    slpToIAST? (B165.grade (Strong.slp (ofVowel (widen v)))) =
        some (widen (B001.afterA v)).text ↔
      B001.gradeOf (B001.afterA v) = some .vrddhi := by
  rw [grade_agreement]
  cases v <;> decide

/-! ## Consequences of losing a boundary

B006 uses representatives, abstracting away length. Its optional k-it test
for likh is supplied an analysed root and the presence of iṭ. The second
segmentation below is a string-level control, with no claim that it is a root.
See https://sanskritdictionary.com/panini/1-2-26.
-/

def kitReadings (s : String) (affix : B006.Following) (it : Bool) :
    List (String × List Bool) :=
  (readIAST s).map fun xs => (slp xs, B006.kitChoices (xs.map Phone.base) affix it)

-- coverage: 1.2.26 | likh_readings | Only the reading with a single final aspirate triggers optional k-it in the likh test with ktvā and iṭ.
-- connects: Panini.Batch.B006 | Panini.Integration.Nasal | likh_readings | Two segmentations of the same IAST text have different penults and therefore different k-it results.
theorem likh_readings :
    kitReadings "likh" .ktva true = [("liK", [true, false]), ("likh", [])] ∧
    kitReadings "likh" .ktva false = [("liK", []), ("likh", [])] := by decide

/-! ## From insertion to the lengthened stem

The comparison inherits the ordinary neuter short-a nominative assumptions
of Nasal and Strong. The prefix stays fixed and the nasal stays dental.
The final i is the pronounced ending of the plural, outside the stem.
See https://sanskrit.uohyd.ac.in/Symposium/papers/scharf.pdf#page=5.
-/

-- coverage: 7.1.72 | decode_insertion | For the three nominative numbers the segmented stem from the insertion event agrees with the decoded SLP1 alternatives before lengthening.
-- connects: Panini.Integration.Nasal | Panini.Integration.Strong | decode_insertion | Translate the reversed SLP1 alternatives to the phone list selected by the actual insertion event.
theorem decode_insertion (front : Stem) (n : Fruit.Number) :
    (Strong.afterNum front n).map (fun w => readSLP? (B151.spell w)) =
      [some (Nasal.fruitChoice front n)] := by
  have h : Strong.afterNum front n = [Strong.encode (Nasal.fruitChoice front n)] := by
    simp only [Strong.num_result, Nasal.fruit_choice, (Strong.designation_agrees n).2.2.2.2]
    cases n <;> simp [Nasal.stem, Nasal.shortA, Nasal.dental, Strong.encode,
      Strong.slp, B165.letter]
  rw [h, List.map_singleton, (reverse_storage _).2]

theorem spell_append (xs ys : Stem) :
    Nasal.spell (xs ++ ys) = Nasal.spell xs ++ Nasal.spell ys := by
  suffices (Nasal.spell (xs ++ ys)).data = (Nasal.spell xs ++ Nasal.spell ys).data by
    exact congrArg String.mk this
  simp [spell_data]

-- coverage: 6.4.8 | render_plural | After short-a lengthening and restoring the final i, the complete SLP1 result spells the same ordinary neuter plural as the replayed IAST form.
-- connects: Panini.Integration.Strong | Panini.Integration.Nasal | render_plural | Decode the actual lengthening result and append the separate ending to recover the independent plural spelling.
theorem render_plural (front : Stem) :
    (Strong.afterLength front .plural).map (fun w => slpToIAST? (B151.spell w ++ "i")) =
      [Nasal.pluralForm front] := by
  have he : B151.spell ('n' :: 'A' :: Strong.encode front) ++ "i" =
      slp (front ++ [.aa, .listed .n, .listed .i]) := by
    simp [B151.spell, Strong.encode, slp, Strong.slp, B165.letter]
    change String.mk ((front.map Strong.slp ++ ['A', 'n']) ++ ['i']) = _
    rw [List.append_assoc]
    rfl
  rw [Strong.length_result, if_pos rfl, List.map_singleton, he,
    slpToIAST?, slp_roundtrip, (Nasal.plural_form front).2]
  change [some (Nasal.spell (front ++ [.aa, .listed .n, .listed .i]))] = _
  rw [spell_append]
  rfl

end Panini.Grammar.Phonemes
