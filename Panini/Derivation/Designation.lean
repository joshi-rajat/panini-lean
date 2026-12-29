import Panini.Batch.B102
import Panini.Batch.B103
import Panini.Batch.B126
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B197

/-!
# Khañ and its field-name exceptions

A single analyser for B102's crop sample, the former cow pen, the horse's
day journey and the five conventional expressions in B103. The input is
a segmented IAST paraphrase with a role and a reading. No role is supplied
for the svārtha reading of 5.2.18. The other roles are those of the source
expression. The caller has chosen to use a derivative. We produce an
unaccented stem before inflection. Inverting a spelling only recovers an
analysis within this closed inventory.

The conventional expressions have fixed lexical analyses. In particular,
second-member loss and hiyaṅgava substitution are local to the cited
readings. They do not license a productive operation on arbitrary compounds.
As in B102 we use the optional crop key bhaṅga and the Kaumudī's āṇavīna.
The electronic Kāśikā on 5.2.4 has a short initial vowel in the latter.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.4.htm
* https://www.premabase.com/siddhanta-kaumudi/p38/textbook/index.html
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.20.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.21.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.22.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.23.htm
-/

namespace Panini.Derivation.Designation

open Batch

inductive Reading where
  | field (site : B102.Site)
  | pen (past present : Bool)
  | journey (days : Nat)
  | conventional (sense : B103.KhaSense)
  deriving DecidableEq

structure Input where
  parts : List String
  role : Option B103.Role
  reading : Reading
  deriving DecidableEq

inductive Suffix where
  | khan | dhak | yat
  deriving Repr, DecidableEq

def Suffix.label : Suffix → B102.Affix
  | .khan => .khaNy
  | .dhak => .dhak
  | .yat => .yat

def Suffix.mark : Suffix → B170.Marker
  | .khan => .nyit
  | .dhak => .kit
  | .yat => .plain

/-- After removal of the final markers. Keep the technical initial
until expansion under 7.1.2. -/
def Suffix.sounds (a : Suffix) : List Char :=
  B159.expandInitial (match a with
    | .khan => ['K', 'a']
    | .dhak => ['Q', 'a']
    | .yat => ['y', 'a'])

/-! ## Independent renderer

The two spelling adapters convert only the letters and sequences occurring
here. No input base has an original diphthong. Grade may introduce one.
-/

private def slp : List Char → List Char
  | [] => []
  | 'b' :: 'h' :: xs => 'B' :: slp xs
  | 't' :: 'h' :: xs => 'T' :: slp xs
  | 'ṭ' :: 'h' :: xs => 'W' :: slp xs
  | c :: xs =>
    let x := match c with
      | 'ā' => 'A' | 'ī' => 'I' | 'ū' => 'U'
      | 'ś' => 'S' | 'ṣ' => 'z' | 'ṭ' => 'w' | 'ṅ' => 'N' | 'ṇ' => 'R'
      | _ => c
    x :: slp xs

private def iast (xs : List Char) : String :=
  String.mk (xs.flatMap fun c => match c with
    | 'E' => ['a','i'] | 'O' => ['a','u']
    | 'A' => ['ā'] | 'I' => ['ī'] | 'U' => ['ū']
    | 'B' => ['b','h'] | 'T' => ['t','h'] | 'W' => ['ṭ','h']
    | 'S' => ['ś'] | 'z' => ['ṣ'] | 'w' => ['ṭ'] | 'N' => ['ṅ'] | 'R' => ['ṇ']
    | _ => [c])

/-- The o from final u in aṇu meets either the y of yat or the vowel
of the expanded khañ. The two different tests agree on av here. -/
private def joinO (xs : List Char) (a : Suffix) : List Char :=
  if xs.getLast? = some 'o' then
    let expansion := if a.sounds.head? = some 'y'
      then B126.beforeY ⟨.internal, .nominal, some 0⟩ (.p .o)
      else B126.beforeVowel (.p .o)
    if expansion = [.p .a, .p .v] then xs.dropLast ++ ['a', 'v'] else xs
  else xs

private def ready (w : String) (a : Suffix) : List Char :=
  let next := B158.Next.tad (if a = .dhak then .dha else .other)
  let graded := B170.strengthen (.taddhita a.mark false) (slp w.toList)
  joinO (B158.aiEdit next (B158.uEdit next graded)) a

/-- Apply the single-pada test at the n of the expanded affix only.
In particular a preceding ṭh in goṣṭha blocks the ṣ trigger. -/
private def appendSuffix (pre : List Char) : List Char → List Char
  | 'I' :: 'n' :: rest => pre ++ 'I' :: B197.inPada (pre ++ ['I']) :: rest
  | xs => pre ++ xs

def render (w : String) (a : Suffix) : String :=
  iast (appendSuffix (ready w a) a.sounds)

def issue (w : String) (as : List Suffix) : B102.Results :=
  as.map fun a => (a.label, render w a)

/-- A rice exception blocks both field options. Otherwise yat is
added for two groups, but removes khañ for only the obligatory group. -/
def fieldRules (s : String) : List Suffix :=
  if s ∈ B102.rice then [.dhak]
  else
    (if s ∈ B102.obligatoryYat ∨ s ∈ B102.optionalYat then [.yat] else []) ++
    (if s ∈ B102.obligatoryYat then [] else [.khan])

-- coverage: 6.4.146 | both_contacts | In aṇu, final u supplies o as input to both av operations
-- coverage: 6.1.78 | both_contacts | The expanded ī-initial suffix licenses av after guṇa of final u
-- coverage: 6.1.79 | both_contacts | The y at the beginning of yat likewise licenses av on this nominal
-- connects: Panini.Batch.B158 | Panini.Batch.B126 | both_contacts | The same nominal guṇa gives av by two different junction rules
theorem both_contacts :
    B158.uEdit (.tad .other) (slp "aṇu".toList) = ['a','R','o'] ∧
    ready "aṇu" .yat = ['a','R','a','v'] ∧
    ready "aṇu" .khan = ['A','R','a','v'] ∧
    issue "aṇu" (fieldRules "aṇu") = [(.yat, "aṇavya"), (.khaNy, "āṇavīna")] := by
  decide

-- coverage: 6.4.148 | crop_edits | Deleting final a, ā or i before a taddhita agrees with the local field renderer over the whole crop sample
-- coverage: 7.1.2 | crop_edits | The two expanded initials kh and ḍh produce the predicted field exponents
-- coverage: 7.2.117 | crop_edits | Marking khañ for first-vowel vṛddhi contrasts with the unmarked yat alternatives
-- coverage: 7.2.118 | crop_edits | The k of ḍhak licenses first-vowel strengthening in the two rice names
-- connects: Panini.Batch.B102 | Panini.Batch.B170 | crop_edits | The three marker classes reproduce the independent field stems after the remaining edits
-- connects: Panini.Batch.B158 | Panini.Batch.B159 | crop_edits | The adjusted bha boundary joins each of the expanded affixes in the crop inventory
theorem crop_edits (s : String) (hs : s ∈ B102.crops) :
    issue s (fieldRules s) = B102.realize s (B102.fieldChoices s) := by
  have all : B102.crops.all (fun x =>
      decide (issue x (fieldRules x) = B102.realize x (B102.fieldChoices x))) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp all s hs)

/-! ## Licence and realization on the same input -/

/-- Lexical preparation before the common affix. The last field
is the base that actually reaches the grade and boundary operations. -/
def convention : B103.KhaSense → List String × B103.Role × String
  | .modest => (["śālā", "praveśana"], .acc, "śālā")
  | .improper => (["kūpa", "avatāra"], .acc, "kūpa")
  | .livelihood => (["vrāta"], .inst, "vrāta")
  | .friendship => (["sapta", "pada"], .inst, "sapta" ++ "pada")
  | .product _ _ => (["hyas", "godoha"], .gen, "hiyaṅgava")

def intended : B103.KhaSense → Bool
  | .product k m => k == .ghee && m == .designation
  | _ => true

def derive (x : Input) : B102.Results :=
  match x.reading with
  | .field site =>
    match x.parts with
    | [s] =>
      if x.role = some .gen ∧ site = .growingField ∧ s ∈ B102.crops
      then issue s (fieldRules s) else []
    | _ => []
  | .pen was now =>
    if x.parts = ["goṣṭha"] ∧ x.role = none ∧ was = true ∧ now = false
    then issue "goṣṭha" [.khan] else []
  | .journey days =>
    if x.role = some .gen ∧ x.parts = ["aśva"] ∧ days = 1
    then issue "aśva" [.khan] else []
  | .conventional k =>
    let (ps, role, w) := convention k
    if x.parts = ps ∧ x.role = some role ∧ intended k then issue w [.khan] else []

def sourceCase : Option B103.Role → B102.Case
  | some .gen => .gen
  | some .acc => .acc
  | some .inst => .inst
  | some .loc => .loc
  | _ => .other

private theorem genitive (c : Option B103.Role) :
    sourceCase c = .gen ↔ c = some .gen := by
  cases c with
  | none => decide
  | some r => cases r <;> decide

-- coverage: 5.2.1 | fields | Only the genitive growing-field reading of one listed crop enters the field rules
-- coverage: 5.2.2 | fields | Both rice names block khañ in favor of ḍhak
-- coverage: 5.2.3 | fields | Obligatory yat replaces the default in the three named cases
-- coverage: 5.2.4 | fields | Optional yat preserves the separate khañ derivation for the five other crops
theorem fields (s : String) (c : Option B103.Role) (t : B102.Site) :
    derive ⟨[s], c, .field t⟩ = B102.field s (sourceCase c) t := by
  simp only [derive, B102.field, genitive]
  split
  · rename_i h
    exact crop_edits s h.2.2
  · rfl

-- coverage: 5.2.18 | former | The former use of one site is required and present use blocks the derivative
-- connects: Panini.Batch.B102 | Panini.Batch.B197 | former | The internal ṣ of goṣṭha is blocked by ṭh before the expanded nasal
theorem former (s : String) (was now : Bool) :
    derive ⟨[s], none, .pen was now⟩ = B102.former s was now := by
  by_cases h : s = "goṣṭha"
  · subst s
    cases was <;> cases now <;> decide
  · simp [derive, B102.former, h]

-- coverage: 5.2.19 | journey | A one-day journey with aśva in the genitive produces āśvīna via the common renderer
theorem journey (s : String) (c : Option B103.Role) (d : Nat) :
    derive ⟨[s], c, .journey d⟩ = B102.roadMeasure (sourceCase c) s d := by
  simp only [derive, B102.roadMeasure, genitive, List.cons.injEq, and_true]
  split
  · rename_i h
    rw [h.2.1]
    decide
  · rfl

-- coverage: 5.2.20 | conventional | Only the two correct pairings reach the renderer after second-member loss
-- coverage: 5.2.21 | conventional | Instrumental vrāta with livelihood as the supplied meaning
-- coverage: 5.2.22 | conventional | Friendship retains the complete seven-step base before khañ
-- coverage: 5.2.23 | conventional | The conventional ghee name alone licenses the hiyaṅgava replacement in this product inventory
-- connects: Panini.Batch.B103 | Panini.Batch.B159 | conventional | Lexically prepared conventional bases followed by the expanded kh reproduce all local outputs
-- connects: Panini.Batch.B103 | Panini.Batch.B170 | conventional | The early taddhita grade operation agrees with the conventional stems, including haiyaṅgavīna
theorem conventional (ps : List String) (c : B103.Role) (k : B103.KhaSense) :
    derive ⟨ps, some c, .conventional k⟩ =
      (B103.kha ps c k).toList.map (fun w => (.khaNy, w)) := by
  cases k
  case' product d m => cases d <;> cases m
  all_goals simp [derive, convention, intended, B103.kha, B103.licenseKha]
  all_goals split <;> rfl

/-- When can the short renderer in B103 safely replace the common
renderer? Test it on every crop that actually admits khañ. -/
-- connects: Panini.Batch.B102 | Panini.Batch.B103 | short_renderer_iff | Exact limit of the final-a renderer when extended to the earlier crop inventory
theorem short_renderer_iff (s : String) (hs : s ∈ B102.crops)
    (hk : Suffix.khan ∈ fieldRules s) :
    B103.khaStem s = render s .khan ↔ s ∉ ["kodrava", "māṣa", "aṇu"] := by
  have all : B102.crops.all (fun w =>
      decide (Suffix.khan ∈ fieldRules w →
        (B103.khaStem w = render w .khan ↔ w ∉ ["kodrava", "māṣa", "aṇu"]))) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp all s hs) hk

/-! ## A complete inverse for this fragment -/

def crop (s : String) : Input :=
  ⟨[s], some .gen, .field .growingField⟩

def fixed : List Input :=
  [⟨["goṣṭha"], none, .pen true false⟩,
   ⟨["aśva"], some .gen, .journey 1⟩,
   ⟨["śālā", "praveśana"], some .acc, .conventional .modest⟩,
   ⟨["kūpa", "avatāra"], some .acc, .conventional .improper⟩,
   ⟨["vrāta"], some .inst, .conventional .livelihood⟩,
   ⟨["sapta", "pada"], some .inst, .conventional .friendship⟩,
   ⟨["hyas", "godoha"], some .gen, .conventional (.product .ghee .designation)⟩]

def inputs := B102.crops.map crop ++ fixed

/-- Completeness is a statement about arbitrary strings, segmentations,
cases and readings, including arbitrary natural day counts. -/
theorem complete (x : Input) (h : derive x ≠ []) : x ∈ inputs := by
  rcases x with ⟨ps, c, r⟩
  unfold inputs
  cases r with
  | field site =>
    cases ps with
    | nil => exact False.elim (h rfl)
    | cons s more =>
      cases more with
      | cons _ _ => exact False.elim (h rfl)
      | nil =>
        rw [fields] at h
        obtain ⟨hc, rfl, hs⟩ := (B102.field_domain s _ _).mp h
        rw [(genitive c).mp hc]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
  | pen was now =>
    simp only [derive] at h
    split at h
    · rename_i e
      rcases e with ⟨rfl, rfl, rfl, rfl⟩
      exact List.mem_append_right _ (by decide)
    · contradiction
  | journey d =>
    simp only [derive] at h
    split at h
    · rename_i e
      rcases e with ⟨rfl, rfl, rfl⟩
      exact List.mem_append_right _ (by decide)
    · contradiction
  | conventional k =>
    simp only [derive] at h
    split at h
    · rename_i e
      rcases e with ⟨rfl, rfl, hk⟩
      apply List.mem_append_right
      cases k
      case' product d m => cases d <;> cases m
      all_goals first | decide | contradiction
    · contradiction

theorem supported_iff (x : Input) : derive x ≠ [] ↔ x ∈ inputs := by
  have h : inputs.all (fun y => !(derive y).isEmpty) = true := by decide
  exact ⟨complete x, fun hx => by simpa using List.all_eq_true.mp h x hx⟩

abbrev Analysis := Input × B102.Affix

def index : List (String × Analysis) :=
  inputs.flatMap fun x => (derive x).map fun p => (p.2, x, p.1)

theorem distinct_spellings : index.length = 25 ∧ (index.map Prod.fst).Nodup := by
  decide

def identify (s : String) : Option Analysis := index.lookup s

private theorem lookup_unique (items : List (String × Analysis))
    (h : (items.map Prod.fst).Nodup) (s : String) (a : Analysis) :
    items.lookup s = some a ↔ (s, a) ∈ items := by
  induction items with
  | nil => simp
  | cons head tail ih =>
    rcases head with ⟨t, b⟩
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases e : s = t
    · subst s
      have ht : (t, a) ∉ tail := fun hm => h.1 (List.mem_map.mpr ⟨_, hm, rfl⟩)
      simp [List.lookup_cons, ht, eq_comm]
    · have hn : (s == t) = false := by simp [e]
      simp [List.lookup_cons, hn, e, ih h.2]

/-- Sound and complete with the actual technical affix. The optional
field paths have different outputs and recover the same input. -/
theorem identify_iff (s : String) (x : Input) (a : B102.Affix) :
    identify s = some (x, a) ↔ (a, s) ∈ derive x := by
  rw [identify, lookup_unique index distinct_spellings.2, index, List.mem_flatMap]
  constructor
  · rintro ⟨y, _, hy⟩
    obtain ⟨⟨b, t⟩, hb, e⟩ := List.mem_map.mp hy
    simp only [Prod.mk.injEq] at e
    rcases e with ⟨rfl, rfl, rfl⟩
    exact hb
  · intro hm
    exact ⟨x, complete x (List.ne_nil_of_mem hm), List.mem_map.mpr ⟨(a, s), hm, rfl⟩⟩

theorem unambiguous (s : String) (x y : Input) (a b : B102.Affix)
    (hx : (a, s) ∈ derive x) (hy : (b, s) ∈ derive y) :
    x = y ∧ a = b := by
  have e := ((identify_iff s x a).mpr hx).symm.trans ((identify_iff s y b).mpr hy)
  exact Prod.mk.inj (Option.some.inj e)

/-- Unlike the nearby conventional words, exactly two field spellings
require the retroflex nasal. Māṣa also has a separate yat branch. -/
-- coverage: 8.4.2 | retroflex_iff | The full in-pada scan gives īṇa only in khañ after kodrava and māṣa over the twenty accepted inputs
-- connects: Panini.Batch.B159 | Panini.Batch.B197 | retroflex_iff | The n introduced by kh expansion undergoes the same-pada test on the actual joined stem
theorem retroflex_iff (s : String) (x : Input) (a : B102.Affix)
    (h : (a, s) ∈ derive x) :
    s.toList.reverse.take 3 = ['a','ṇ','ī'] ↔
      a = .khaNy ∧ (x = crop "kodrava" ∨ x = crop "māṣa") := by
  have all : index.all (fun p => decide (p.1.toList.reverse.take 3 = ['a','ṇ','ī'] ↔
      p.2.2 = .khaNy ∧ (p.2.1 = crop "kodrava" ∨ p.2.1 = crop "māṣa"))) = true := by
    decide
  have hm := (lookup_unique index distinct_spellings.2 s (x, a)).mp
    ((identify_iff s x a).mpr h)
  exact of_decide_eq_true (List.all_eq_true.mp all _ hm)

example :
    identify "tilya" = some (crop "tila", .yat) ∧
    identify "tailīna" = some (crop "tila", .khaNy) ∧
    identify "māṣīna" = none ∧ identify "māṣīṇa" = some (crop "māṣa", .khaNy) := by
  decide

example :
    derive ⟨["hyas", "godoha"], some .gen, .conventional (.product .ghee .description)⟩ = [] ∧
    derive ⟨["hyas", "godoha"], some .gen, .conventional (.product .udasvit .designation)⟩ = [] ∧
    derive ⟨["śālā", "praveśana"], some .acc, .conventional .improper⟩ = [] ∧
    derive ⟨["aśva"], some .gen, .field .growingField⟩ = [] ∧
    derive ⟨["aśva"], some .gen, .journey 1⟩ = [(.khaNy, "āśvīna")] := by decide

end Panini.Derivation.Designation
