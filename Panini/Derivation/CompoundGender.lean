import Panini.Derivation.Feminine
import Panini.Derivation.Agreement
import Panini.Derivation.CompoundReadings
import Panini.Grammar.Compound
import Panini.Batch.B018
import Panini.Batch.B023
import Panini.Batch.B031
import Panini.Batch.B120
import Panini.Batch.B134
import Panini.Batch.B140
import Panini.Batch.B199

/-!
# Agreement, word shape and accent of selected compounds

Inputs are licensed binary compounds. The caller supplies their
interpretations. The visible evidence is a nominative or accusative
form in isolation and, separately, a primary accent indexed on the
members BEFORE junction and external inflection. No transfer of that
index to a coalesced vowel or recitational pitch is intended.

For ordinary substantives use the final member's regular endings,
following Agreement and Feminine. This extends their simple-stem
computations to the chosen compounds. A surviving feminine ā has the
ordinary āp inflection. Neuter assignment can shorten it to a.
Gender agreement with an outside adjective or referent is excluded.
In particular the unmarked comparison for upajñā is the lexical noun,
not the attributive chariot example in the Kāśikā.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.47.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.19.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.20.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.21.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.22.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.25.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.26.htm
-/

namespace Panini.Derivation.CompoundGender

open Batch Grammar

/-! ### Joining the selected members

For chāyā the short end of the first member requires tuk. Convert
the resulting dental in contact with ch to the corresponding palatal.
We retain only this two-stop window from the general place operation.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.73.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.40.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.87.htm
-/

inductive Source where
  | locust | cane | wall
  deriving DecidableEq, Repr

def Source.word : Source → String
  | .locust => "śalabha"
  | .cane => "ikṣu"
  | .wall => "kuḍya"

def Source.last : Source → B126.Phone
  | .cane => .p .u
  | _ => .p .a

def palatalize : B126.Form → Option String
  | [_, .p .t, .p .ch] =>
    match B199.contact .word .dental (.stop .first) .palatal (.stop .second) with
    | (.c, .ch) => some "cch"
    | _ => none
  | [_, .p .ch] => some "ch"
  | _ => none

def shadeBody (s : Source) : List String :=
  let window := B126.junction true ⟨.wordEnd, .nominal, none⟩ [] s.last (.p .ch) []
  (window.filterMap palatalize).map fun onset => s.word ++ onset ++ "āy"

-- coverage: 6.1.73 | shade_body | Short a or u at the first member's edge supplies tuk before chāyā.
-- coverage: 8.4.40 | shade_body | The inserted t becomes c in contact with the initial ch, before restoring the remaining stem.
-- connects: Panini.Batch.B126 | Panini.Batch.B199 | shade_body | The surviving stop pair is the input to dental-palatal assimilation.
theorem shade_body (s : Source) : shadeBody s = [s.word ++ "cchāy"] := by
  cases s <;> decide

inductive Entry where
  | town (first : String)
  | discovery
  | beginning
  | shade (source : Source)
  deriving DecidableEq, Repr

def Entry.head : Entry → B028.Head
  | .town _ => .kantha
  | .discovery => .upajna
  | .beginning => .upakrama
  | .shade _ => .chaya

def Entry.left : Entry → String
  | .town first => first
  | .discovery => "pāṇini"
  | .beginning => "nanda"
  | .shade s => s.word

def Entry.right : Entry → String
  | .town _ => "kanthā"
  | .discovery => "upajñā"
  | .beginning => "upakrama"
  | .shade _ => "chāyā"

def Entry.body : Entry → List String
  | .town first => [first ++ "kanth"]
  | .discovery => VowelJunction.surfaces "pāṇin" .internal false .i .u "pajñ"
  | .beginning => VowelJunction.surfaces "nand" .internal false .a .u "pakram"
  | .shade s => shadeBody s

-- coverage: 6.1.77 | origin_contacts | Pāṇini before upajñā gives y before u in the uninflected body.
-- coverage: 6.1.87 | origin_contacts | Nanda before upakrama contracts a and u to o in the uninflected body.
theorem origin_contacts :
    Entry.discovery.body = ["pāṇinyupajñ"] ∧
    Entry.beginning.body = ["nandopakram"] := by decide

/-! ### One gender decision, two consequences

We inspect the restriction to ordinary tatpuruṣas before realizing
the selected genitive compounds. The nañ and karmadhāraya controls
test only gender. They are not supplied as genitive compounds to
the accent rules.
-/

def Entry.genders (e : Entry) (k : B028.TatKind) (c : B028.Context) :=
  B028.genders (.tat k {c with first := e.left}) e.head

def Entry.finalMember (e : Entry) (body : String) : B007.FinalMember :=
  if e = .beginning then .bare body .a else .femA body

def vowel (e : Entry) (body : String) (g : B028.Gender) :=
  let gender := match g with
    | .masc => B007.Gender.masculine
    | .neuter => .neuter
    | .fem => .feminine
  B007.resolveFinal (.compound .simple .simple) gender false .none (e.finalMember body)

-- coverage: 2.4.19 | excluded | Nañ and karmadhāraya retain the final member's lexical gender even with a semantic trigger.
theorem excluded (k : B028.TatKind) (c : B028.Context) (e : Entry)
    (h : k ≠ .ordinary) : e.genders k c = [e.head.lexicalGender] := by
  cases k <;> first | contradiction | rfl

-- coverage: 1.2.47 | final_iff | On every admitted branch, a remaining long ā is equivalent to feminine gender. A neuter takes short a even with a lexical ā ending.
-- connects: Panini.Batch.B028 | Panini.Batch.B007 | final_iff | Compound agreement controls shortening of the last member, with no upasarjana shortening of the head.
theorem final_iff (e : Entry) (b : String) (k : B028.TatKind) (c : B028.Context)
    (g : B028.Gender) (h : g ∈ e.genders k c) :
    vowel e b g = if g = .fem then .longA else .a := by
  have member : g = .neuter ∨ g = e.head.lexicalGender := by
    cases k <;> simp [Entry.genders, B028.genders] at h
    · split at h
      · exact Or.inl (List.mem_singleton.mp h)
      · split at h <;> simp at h <;> simp [h]
    · exact Or.inr h
    · exact Or.inr h
  rcases member with rfl | rfl <;> cases e <;> rfl

/-- Feed each resolved stem to the corresponding direct paradigm.
No unsupported vowel and gender combination silently changes class. -/
def cells (body : String) (v : B007.Vowel) (g : B028.Gender)
    (d : B160.Direct) (n : B160.Count) : List String :=
  match v, g with
  | .longA, .fem => Feminine.inflect body .tap d n
  | .a, .neuter => Paradigm.forms body .neuter (Feminine.row d) (Feminine.column n)
  | .a, .masc => Paradigm.forms body .masc (Feminine.row d) (Feminine.column n)
  | _, _ => []

theorem one_cell (e : Entry) (b : String) (c : B028.Context)
    (g : B028.Gender) (h : g ∈ e.genders .ordinary c) (d : B160.Direct) (n : B160.Count) :
    (cells b (vowel e b g) g d n).length = 1 := by
  rw [final_iff _ _ _ _ _ h]
  cases g with
  | fem => simp [cells, Feminine.inflect_eq]
  | neuter | masc =>
    simp [cells, Paradigm.forms]
    cases d <;> cases n <;> cases (Integration.Retroflex.nasalAfter b == 'R') <;> decide

/-! ### Accent and output

For kanthā report only the two special targets. None there means
neither accent operation applied. Convert B140's zero-based index
to B134's one-based convention. Elsewhere we use the 6.2.14 window
with ordinary genitive first member and no competing trigger. The
first member's lexical accent, if any, is given independently.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.124.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.125.htm
-/

def pitchGender : B028.Gender → B134.Gender
  | .masc => .masculine
  | .fem => .feminine
  | .neuter => .neuter

def pitch (e : Entry) (g : B028.Gender) (lex : Option B134.Accent) :
    Option B134.Accent :=
  match e with
  | .town l =>
    (B140.accent (.tat {relation := .genitive, neuterCompound := decide (g = .neuter)})
       l e.right).map fun i => B134.acute (i + 1)
  | _ => some (B134.assign {gender := pitchGender g} e.left e.right lex)

structure Form where
  gender : B028.Gender
  stem : String
  word : String
  accent : Option B134.Accent
  deriving DecidableEq, Repr

def produce (e : Entry) (b : String) (d : B160.Direct) (n : B160.Count)
    (lex : Option B134.Accent) (g : B028.Gender) : List Form :=
  let v := vowel e b g
  (cells b v g d n).map fun w => ⟨g, b ++ v.text, w, pitch e g lex⟩

def forms (e : Entry) (c : B028.Context) (d : B160.Direct) (n : B160.Count)
    (lex : Option B134.Accent := none) : List Form :=
  e.body.flatMap fun b => (e.genders .ordinary c).flatMap (produce e b d n lex)

theorem forms_iff (e : Entry) (c : B028.Context) (d : B160.Direct) (n : B160.Count)
    (lex : Option B134.Accent) (x : Form) :
    x ∈ forms e c d n lex ↔
      x.gender ∈ e.genders .ordinary c ∧ x.accent = pitch e x.gender lex ∧
      ∃ b ∈ e.body, x.stem = b ++ (vowel e b x.gender).text ∧
        x.word ∈ cells b (vowel e b x.gender) x.gender d n := by
  rw [forms]
  simp only [List.mem_flatMap, produce, List.mem_map]
  constructor
  · rintro ⟨b, hb, g, hg, w, hw, rfl⟩
    exact ⟨hg, rfl, b, hb, rfl, hw⟩
  · rintro ⟨hg, hp, b, hb, hv, hw⟩
    exact ⟨b, hb, x.gender, hg, x.word, hw, by rw [← hv, ← hp]⟩

/-- Projection of the entire list recovers the input gender alternatives
in order, including both copies when the spellings coincide. -/
theorem no_branch_lost (e : Entry) (c : B028.Context) (d : B160.Direct) (n : B160.Count)
    (lex : Option B134.Accent) :
    (forms e c d n lex).map Form.gender = e.genders .ordinary c := by
  have hb : ∃ b, e.body = [b] := by
    cases e with
    | town l => exact ⟨l ++ "kanth", rfl⟩
    | discovery => exact ⟨_, origin_contacts.1⟩
    | beginning => exact ⟨_, origin_contacts.2⟩
    | shade s => exact ⟨_, shade_body s⟩
  obtain ⟨b, hb⟩ := hb
  rw [forms, hb, List.flatMap_singleton]
  suffices ∀ gs : List B028.Gender, (∀ g ∈ gs, g ∈ e.genders .ordinary c) →
      (gs.flatMap (produce e b d n lex)).map Form.gender = gs from
    this _ (fun _ h => h)
  intro gs
  induction gs with
  | nil => intro; rfl
  | cons g gs ih =>
    intro h
    have hc := one_cell _ b _ _ (h g (by simp)) d n
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hc
    rw [List.flatMap_cons, List.map_append, ih (fun z hz => h z (by simp [hz]))]
    simp [produce, hw]

-- coverage: 2.4.20 | town_accent | The special kanthā accent requires both proper-name status and a location in Uśīnara.
-- coverage: 6.2.124 | town_accent | Outside the selected cihaṇādi entries, target the initial of the second member on the neuter reading.
-- coverage: 6.2.125 | town_accent | Cihaṇādi instead shifts the neuter target to the initial vowel of the first member.
-- connects: Panini.Batch.B028 | Panini.Batch.B140 | town_accent | Feed the gender selected from the name and location to both competing kanthā targets.
theorem town_accent (l : String) (c : B028.Context) (d : B160.Direct) (n : B160.Count)
    (lex : Option B134.Accent) (x : Form) (h : x ∈ forms (.town l) c d n lex) :
    x.accent = if c.properName ∧ c.inUsinara then
      some (B134.acute (if l ∈ B140.cihanadi then 1 else B140.syllables l + 1))
      else none := by
  obtain ⟨hg, hp, _⟩ := (forms_iff ..).mp h
  rw [hp]
  have hg' : x.gender = if c.properName ∧ c.inUsinara then .neuter else .fem := by
    cases cp : c.properName <;> cases ci : c.inUsinara <;>
      simpa [Entry.genders, Entry.head, B028.genders, B028.mandatory, B028.admitsOption,
        B028.Head.lexicalGender, cp, ci] using hg
  rw [hg']
  by_cases h : c.properName ∧ c.inUsinara
  · rw [if_pos h, if_pos h]
    by_cases hl : l ∈ B140.cihanadi
    · simp [pitch, Entry.right, hl, (B140.cihanaOverride {relation := .genitive} l hl).1]
    · simp [pitch, Entry.right, hl, (B140.kanthaNeuter {relation := .genitive} l hl).1]
  · rw [if_neg h, if_neg h]
    rfl

def lexicalWindow : Entry → Bool
  | .town _ => false
  | _ => true

-- coverage: 6.2.14 | retention_iff | With a genuine first-member accent, exact retention on upajñā, upakrama or chāyā recovers the neuter branch.
theorem retention_iff (e : Entry) (g : B028.Gender) (a : B134.Accent)
    (he : lexicalWindow e) (ha : a.pos ≤ B134.width e.left) :
    pitch e g (some a) = some a ↔ g = .neuter := by
  let f : B134.Frame := {gender := pitchGender g}
  have href : pitch e g (some a) = some (B134.assign f e.left e.right (some a)) := by
    cases e <;> first | rfl | contradiction
  have hk : B134.keeps f e.left e.right = true ↔ g = .neuter := by
    cases e <;> first | contradiction | (cases g <;> (try cases ‹Source›) <;> decide)
  have hr : 0 < B134.width e.right := by cases e <;> simp only [Entry.right] <;> decide
  rw [href, Option.some.injEq, ← hk]
  constructor
  · intro h
    exact (B134.location_iff _ _ _ _ ha hr).mp (by rw [h]; exact ha)
  · intro h
    simp [B134.assign, h]

-- coverage: 2.4.21 | origin_iff | In the two ordinary genitive examples the intent to convey origination is equivalent to actual retention of the supplied accent.
-- connects: Panini.Batch.B028 | Panini.Batch.B134 | origin_iff | The originally feminine and masculine heads converge on one accent behavior through neuter assignment.
theorem origin_iff (e : Entry) (c : B028.Context) (d : B160.Direct) (n : B160.Count)
    (a : B134.Accent) (x : Form) (he : e = .discovery ∨ e = .beginning)
    (ha : a.pos ≤ B134.width e.left) (h : x ∈ forms e c d n (some a)) :
    x.accent = some a ↔ c.intendsOrigin := by
  obtain ⟨hg, hp, _⟩ := (forms_iff ..).mp h
  rw [hp, retention_iff e _ a (by rcases he with rfl | rfl <;> rfl) ha]
  rcases he with rfl | rfl <;> cases hi : c.intendsOrigin <;>
    simp [Entry.genders, Entry.head, B028.genders, B028.mandatory, B028.admitsOption,
      B028.Head.lexicalGender, hi] at hg <;> simp [hg]

-- coverage: 2.4.22 | shade_readings | Abundance belongs to the first member. It removes the feminine branch in every direct cell, independent of the number of shades.
-- coverage: 2.4.25 | shade_readings | With no abundance reading the ordinary genitive in chāyā admits neuter and feminine, in that order.
theorem shade_readings (s : Source) (c : B028.Context) (d : B160.Direct) (n : B160.Count)
    (a : Option B134.Accent) :
    (forms (.shade s) c d n a).map Form.gender =
      if c.manySources then [.neuter] else [.neuter, .fem] := by
  rw [no_branch_lost]
  cases h : c.manySources <;>
    simp [Entry.genders, Entry.head, B028.genders, B028.mandatory, B028.admitsOption,
      B028.Head.lexicalGender, h]

/-- Every comparison retains the whole first member and varies only
the direct ending. No change of case between the two observations. -/
theorem shade_syncretism (b : String) (d : B160.Direct) (n : B160.Count) :
    cells b .longA .fem d n = cells b .a .neuter d n ↔ n = .du := by
  simp only [cells, Feminine.inflect_eq, Paradigm.forms]
  have cancel (ts : List String) (u : String) :
      [b ++ u] = ts.map (b ++ ·) ↔ [u] = ts := by
    have inj : ∀ x y : String, b ++ x = b ++ y ↔ x = y := by
      intro x y
      constructor
      · intro he
        have hd := congrArg String.data he
        simp only [String.data_append] at hd
        exact congrArg String.mk (List.append_inj_right hd rfl)
      · rintro rfl
        rfl
    rcases ts with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp [inj]
  rw [cancel]
  cases d <;> cases n <;> cases (Integration.Retroflex.nasalAfter b == 'R') <;> decide

-- connects: Panini.Derivation.Feminine | Panini.Grammar.Paradigm | dual_ambiguity | Two different stem vowels feed two paradigms with the same dual, preserving both full histories.
-- connects: Panini.Batch.B134 | Panini.Batch.B028 | dual_ambiguity | Only the neuter analysis of the ambiguous dual carries the supplied first-member accent.
theorem dual_ambiguity (s : Source) (c : B028.Context) (d : B160.Direct)
    (a : B134.Accent) (ha : a.pos ≤ B134.width s.word) (hc : c.manySources = false) :
    ∃ x y, forms (.shade s) c d .du (some a) = [x, y] ∧
      x.gender = .neuter ∧ y.gender = .fem ∧ x.word = y.word ∧
      x.accent = some a ∧ y.accent ≠ some a := by
  have hp := shade_readings s c d .du (some a)
  rw [if_neg (by simp [hc])] at hp
  generalize hf : forms (.shade s) c d .du (some a) = xs at hp
  rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, rest⟩⟩⟩ <;> simp at hp
  obtain ⟨hx, hy⟩ := hp
  have mx : x ∈ forms (.shade s) c d .du (some a) := by simp [hf]
  have my : y ∈ forms (.shade s) c d .du (some a) := by simp [hf]
  obtain ⟨_, px, b, hb, _, wx⟩ := (forms_iff ..).mp mx
  obtain ⟨_, py, b', hb', _, wy⟩ := (forms_iff ..).mp my
  refine ⟨x, y, rfl, hx, hy, ?_, ?_, ?_⟩
  · simp only [Entry.body, shade_body] at hb hb'
    have he : b' = b := (List.mem_singleton.mp hb').trans (List.mem_singleton.mp hb).symm
    subst b'
    rw [hx] at wx
    rw [hy] at wy
    change x.word ∈ cells b .a .neuter d .du at wx
    rw [← (shade_syncretism b d .du).mpr rfl] at wx
    change y.word ∈ cells b .longA .fem d .du at wy
    simp [cells, Feminine.inflect_eq] at wx wy
    exact wx.trans wy.symm
  · rw [px, retention_iff _ _ _ rfl ha]
    exact hx
  · rw [py, Ne, retention_iff _ _ _ rfl ha, hy]
    decide

theorem towns :
    (forms (.town "sauśami") {properName := true, inUsinara := true} .nom .sg) =
      [⟨.neuter, "sauśamikantha", "sauśamikantham", some (B134.acute 4)⟩] ∧
    (forms (.town "cihaṇa") {properName := true, inUsinara := true} .nom .sg) =
      [⟨.neuter, "cihaṇakantha", "cihaṇakantham", some (B134.acute 1)⟩] ∧
    (forms (.town "dākṣi") {properName := true} .nom .sg) =
      [⟨.fem, "dākṣikanthā", "dākṣikanthā", none⟩] ∧
    (forms (.town "vīraṇa") {inUsinara := true} .nom .sg).map Form.word = ["vīraṇakanthā"] := by
  decide

theorem examples :
    (forms .discovery {intendsOrigin := true} .nom .sg).map Form.word =
      ["pāṇinyupajñam"] ∧
    (forms .beginning {intendsOrigin := true} .nom .pl).map Form.word =
      ["nandopakramāṇi"] ∧
    (forms (.shade .cane) {manySources := true} .nom .sg).map Form.word = ["ikṣucchāyam"] ∧
    (forms (.shade .wall) {} .nom .sg).map Form.word = ["kuḍyacchāyam", "kuḍyacchāyā"] ∧
    forms (.shade .wall) {} .nom .du (some (B134.acute 1)) =
      [⟨.neuter, "kuḍyacchāya", "kuḍyacchāye", some (B134.acute 1)⟩,
       ⟨.fem, "kuḍyacchāyā", "kuḍyacchāye", some (B134.acute 4)⟩] := by
  decide

/-! ### How the count is expressed

Follow the Nyāsa on 2.4.16. Near ten means nine or eleven in this
test. An approximate numeral describes either proximity to ten or
the objects counted. Only the latter follows the plural dvandva.
We use the commentary's ṭac derivation of the former, without the
optional bare branch of lexical neuter -an nouns. The parameter g
tests that the neuter designation of the whole is independent of
an input gender. The regular masculine plural estimate with ḍac
comes from CompoundReadings.

Nominative forms are printed in isolation, before external sandhi
between modifier and noun. This is the danta + oṣṭha example of
Agreement. As in that module the joined noun body is supplied.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.16.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.17.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.25.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.73.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/5/5.4.108.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.144.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.83.htm
-/

def ten : B018.Word := ⟨1, "daśan", .sup (B018.selectSup 5 .bahu)⟩

def nearTen (graph : B018.Dependencies) : Option (List String) := do
  let c ← B018.form graph .upa 0 0 ten .proximity
  Compound.prepare c

/-- Convert only the one non-ASCII segment of daśan into SLP1. -/
def tacBase (left right : String) : List String :=
  let src := String.mk (right.toList.map fun c => if c = 'ś' then 'S' else c)
  (B120.avyaya src false).alternatives.filterMap fun
    | (r, some .wac) =>
      let x := B158.nEdit (.tad .tac) r.toList
      some (left ++ String.mk (x.map fun c => if c = 'S' then 'ś' else c))
    | _ => none

def adverb (graph : B018.Dependencies) (g : B028.Gender) : List String :=
  match nearTen graph with
  | some [l, r] =>
    (tacBase l r).flatMap fun b =>
      (B028.genders .avyayibhava (.other g)).flatMap fun gender =>
        if gender = .neuter then
          (B031.external (.avyayibhava (b ++ "a") .proximity) (.sup .nom .sg)).flatMap fun act =>
            if act = .replaceAm then (Paradigm.neuterDirect (.replace "am")).map (b ++ ·)
            else []
        else []
  | _ => []

-- coverage: 5.4.108 | ten_contact | On the selected -an numeral ṭac supplies a after final syllable loss in the adverbial analysis.
-- coverage: 6.4.144 | ten_contact | The n-final daśan member loses an before the taddhita ṭac, leaving the same body as before ḍac.
-- connects: Panini.Batch.B120 | Panini.Batch.B158 | ten_contact | Convert the ṭac offer on the right member into the n-final editing context.
theorem ten_contact :
    tacBase "upa" "daśan" = ["upadaś"] ∧
    CompoundReadings.withDac .ten = ["daśa"] := by decide

-- coverage: 2.4.18 | adverb_exact | The proximity compound is neuter regardless of a putative member gender.
-- coverage: 2.4.83 | adverb_exact | After ṭac the short-a adverb has am in the nominative.
-- connects: Panini.Grammar.Compound | Panini.Batch.B120 | adverb_exact | A related proximity pair supplies the daśan stem to the ṭac branch after internal case loss.
-- connects: Panini.Batch.B028 | Panini.Batch.B031 | adverb_exact | The completed neuter adverbial compound is subjected to the external ending rule.
theorem adverb_exact (graph : B018.Dependencies) (g : B028.Gender) :
    adverb graph g = if (0,1) ∈ graph ∨ (1,0) ∈ graph then ["upadaśam"] else [] := by
  have h : nearTen graph =
      if (0,1) ∈ graph ∨ (1,0) ∈ graph then some ["upa", "daśan"] else none := by
    change (B018.underHeadings graph (B018.particleWord .upa 0 0) ten 6).bind
      Compound.prepare = _
    by_cases he : (0,1) ∈ graph ∨ (1,0) ∈ graph <;>
      simp [B018.underHeadings, B018.linked, B018.particleWord, ten, he,
        B018.nominalRow] <;> rfl
  rw [adverb, h]
  by_cases he : (0,1) ∈ graph ∨ (1,0) ∈ graph <;> simp only [he, ↓reduceIte] <;> rfl

def modifier (approx : Bool) (f : Agreement.Features) : List String :=
  if approx then
    if f = Agreement.collective then adverb [(0,1)] .masc
    else CompoundReadings.estimates .upa .ten true
  else ["daśa"]

local instance (approx : Bool) (k : Nat) :
    Decidable ((Agreement.Dvandva.teeth approx).Fits k) := by
  cases approx <;> simp only [Agreement.Dvandva.Fits] <;> infer_instance

def counted (approx : Bool) (k : Nat) : List (String × String) :=
  let t := Agreement.Dvandva.teeth approx
  if t.Fits k then
    t.choices.flatMap fun f =>
      (modifier approx f).flatMap fun left =>
        (Agreement.inflect t.base .nom f).words.map fun right => (left, right)
  else []

-- coverage: 2.4.15 | count_exact | Exact ten gives daśa and the masculine plural teeth-lips compound only.
-- coverage: 2.4.16 | count_exact | Nine or eleven under the approximate-ten analysis admit exactly two pairings, adverb with collective and bahuvrīhi with plural.
-- coverage: 2.4.17 | count_exact | The collective in the approximate reading is realized as neuter singular with the proximity adverb.
-- connects: Panini.Derivation.Agreement | Panini.Derivation.CompoundReadings | count_exact | The very same number choice selects both the modifier construction and the dvandva column.
theorem count_exact (approx : Bool) (k : Nat) :
    counted approx k = if (Agreement.Dvandva.teeth approx).Fits k then
      if approx then [("upadaśam", "dantoṣṭham"), ("upadaśāḥ", "dantoṣṭhāḥ")]
      else [("daśa", "dantoṣṭhāḥ")]
      else [] := by
  cases approx
  · by_cases h : k = 10 <;> simp [counted, Agreement.Dvandva.Fits, h]
    rfl
  · by_cases h : k = 9 ∨ k = 11 <;> simp [counted, Agreement.Dvandva.Fits, h]
    rfl

theorem count_inverse (approx : Bool) (k : Nat) (x y : String) :
    (x,y) ∈ counted approx k ↔
      (approx = false ∧ k = 10 ∧ x = "daśa" ∧ y = "dantoṣṭhāḥ") ∨
      (approx = true ∧ (k = 9 ∨ k = 11) ∧
        ((x = "upadaśam" ∧ y = "dantoṣṭham") ∨
         (x = "upadaśāḥ" ∧ y = "dantoṣṭhāḥ"))) := by
  cases approx <;> rw [count_exact] <;> split <;>
    simp [Agreement.Dvandva.Fits] at * <;> simp_all

/-! ### Optional collectives and the exception for milk

For tree and grain populations the coordinate column is plural. For
two individual foods or qualities it is dual. The concrete bearer
control produces no result from the opposition rule. An independently
licensed coordinate expression for two physical things lies outside
that query. We assume standard lexical genders and established order
of the cited pairs. Only the neuter dual is needed on -payas.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.12.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.4.13.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.19.htm
-/

inductive Pair where
  | trees (groups : Bool)
  | grain (groups : Bool)
  | temperature (abstractUse : Bool)
  | curd (withMilk : Bool)
  deriving DecidableEq, Repr

def Pair.plans : Pair → List B028.Agreement
  | .trees many => (Agreement.Dvandva.trees many).plans
  | .grain many =>
    B028.dvandva ⟨"vrīhi", .grain, .masc⟩ ⟨"yava", .grain, .masc⟩
      (if many then .groups else .oneEach)
  | .temperature abstractUse =>
    let k := if abstractUse then B028.Domain.abstractQuality else .concreteThing
    B028.dvandva ⟨"śīta", k, .neuter⟩ ⟨"uṣṇa", k, .neuter⟩ .oneEach
  | .curd milk =>
    B028.dvandva ⟨"dadhi", .condiment, .neuter⟩
      ⟨if milk then "payas" else "ghṛta", .condiment, .neuter⟩ .oneEach

def directCount : B028.Number → B160.Count
  | .singular => .sg | .dual => .du | .plural => .pl

def payas (d : B160.Direct) (a : B028.Agreement) : List String :=
  let stem := "dadhi" ++ "payas"
  let b : B160.Nominal := ⟨stem.toList, .common, decide (a.gender = .neuter)⟩
  (B160.rewriteSup .ordinary b (.direct d (directCount a.number))).filterMap fun
    | .replace "śī" => if B128.Sup.shi.letters = ['I'] then some (stem ++ "ī") else none
    | _ => none

def Pair.bodies : Pair → List String
  | .trees many => [(Agreement.Dvandva.trees many).base]
  | .grain _ => ["vrīhi" ++ "yav"]
  | .temperature _ => VowelJunction.surfaces "śīt" .internal false .a .u "ṣṇ"
  | .curd false => ["dadhi" ++ "ghṛt"]
  | .curd true => []

def Pair.words (p : Pair) (d : B160.Direct) : List String :=
  p.plans.flatMap fun a =>
    if p = .curd true then payas d a else
    p.bodies.flatMap fun b => cells b .a a.gender d (directCount a.number)

-- coverage: 2.4.12 | population | The two grain and tree pairs distinguish dual individuals from neuter singular or masculine plural populations.
-- connects: Panini.Batch.B028 | Panini.Grammar.Paradigm | population | Apply the dvandva number and final gender choice to all available direct forms for both pairs.
theorem population (d : B160.Direct) (many : Bool) :
    (Pair.grain many).words d = (if many then
      ["vrīhiyavam", if d = .nom then "vrīhiyavāḥ" else "vrīhiyavān"] else ["vrīhiyavau"]) ∧
    (Pair.trees many).words d = (Agreement.Dvandva.trees many).words (Feminine.row d) := by
  cases d <;> cases many <;> exact ⟨rfl, rfl⟩

-- coverage: 2.4.13 | thermal | Opposed abstractions allow śītoṣṇam and śītoṣṇe. The concrete reading has no license from this rule.
-- connects: Panini.Batch.B028 | Panini.Grammar.VowelJunction | thermal | The opposition reading feeds both agreement branches of the same a plus u contact.
theorem thermal (d : B160.Direct) (abstractUse : Bool) :
    (Pair.temperature abstractUse).words d =
      if abstractUse then ["śītoṣṇam", "śītoṣṇe"] else [] := by
  cases d <;> cases abstractUse <;> rfl

-- coverage: 2.4.14 | milk_choice | Dadhi plus payas has only the coordinate dual, while ghṛta permits a collective too.
-- coverage: 7.1.19 | milk_choice | Both direct dual citations on the neuter s-final compound yield śī, leaving overt ī.
-- connects: Panini.Batch.B028 | Panini.Batch.B160 | milk_choice | The prohibited collective leaves a single input to the neuter dual operation.
theorem milk_choice (d : B160.Direct) :
    (Pair.curd true).plans = [⟨.dual, .neuter⟩] ∧
    (Pair.curd true).words d = ["dadhipayasī"] ∧
    (Pair.curd false).words d = ["dadhighṛtam", "dadhighṛte"] := by
  cases d <;> exact ⟨rfl, rfl, rfl⟩

theorem branches (p : Pair) (d : B160.Direct) :
    (p.words d).length = p.plans.length ∧
      ((p.words d).length = 2 ↔ p = .trees true ∨ p = .grain true ∨
        p = .temperature true ∨ p = .curd false) := by
  cases p <;> cases ‹Bool› <;> cases d <;> decide

end Panini.Derivation.CompoundGender
