import Panini.Batch.B008
import Panini.Batch.B047
import Panini.Batch.B165
import Panini.Batch.B173
import Panini.Batch.B175
import Panini.Batch.B180
import Panini.Batch.B181
import Panini.Batch.B192
import Panini.Batch.B200
import Panini.Grammar.Paradigm

/-!
# Characteristic adjectives, from the taught affix to an inflected word

The slice consists of the three groups 3.2.160–162 and the short-a stems
of 3.2.165–167 apart from the adverbial ajasram. These nineteen analyses
include the knowledge sense of vid and the karmakartṛ construal of bhañj,
bhid and chid. The special vārttika for vyadh is outside the query.
The remaining groups 3.2.157–159 have in- or u-stems. For kvarap and the
exceptional gatvara see the separate AgentNoun development.

The input supplies the lexical reading and, in three entries, an
intensive already licensed for the selected meaning. We calculate the
copy and the audible stem after loss of ya, taking the reduced daś
as in the sūtra. We assume ordinary masculine or neuter agreement,
unaccented IAST at pause, with Paradigm's seven-case domain. We do
not infer semantic fitness of a head noun, resolve competition with
other primary derivatives, or treat the adjective as a proper name.

Sources include Kāśikāvṛtti on 3.2.134 and 160–167, especially the role
and sense restrictions in 161–162, and on 1.3.3, 8–9, 7.2.8, 7.3.52,
84–86, 7.4.83, 86, 8.3.24 and 8.4.58.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
-/

namespace Panini.Derivation.CharacterNouns
open Batch Grammar Integration

inductive Family where
  | kmarac | ghurac | kurac | uka | ra
  deriving DecidableEq, Repr

def Family.krt : Family → B047.Krt
  | .kmarac => .kmarac
  | .ghurac => .ghurac
  | .kurac => .kurac
  | .uka => .longUka
  | .ra => .ra

def k : B008.Phone := .c (.stop .velar .voiceless)
def gh : B008.Phone := .c (.stop .velar .voicedAsp)
def cFinal : B008.Phone := .c (.stop .palatal .voiceless)

def taught : Family → List B008.Phone
  | .kmarac => [k, .c (.stop .labial .nasal), B008.oral .a, .c .r, B008.oral .a, cFinal]
  | .ghurac => [gh, B008.oral .u, .c .r, B008.oral .a, cFinal]
  | .kurac => [k, B008.oral .u, .c .r, B008.oral .a, cFinal]
  | .uka => [B008.oral .uu, k, B008.oral .a]
  | .ra => [.c .r, B008.oral .a]

def marks (a : Family) : List B008.Phone :=
  (B008.analyse (.affix false false) (taught a)).flatMap B008.Piece.lost

def letter : B008.Phone → Option Char
  | .c (.stop .velar .voiceless) => some 'k'
  | .c (.stop .labial .nasal) => some 'm'
  | .c .r => some 'r'
  | .v .a _ false => some 'a'
  | .v .u _ false => some 'u'
  | .v .uu _ false => some 'U'
  | _ => none

def audible (a : Family) := B008.surface (.affix false false) (taught a)
def body (a : Family) := (audible a).filterMap letter

/-- SLP1 to IAST restricted to the symbols encountered here. -/
def spell (w : List Char) : String := String.join (w.map fun
  | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'f' => "ṛ"
  | 'B' => "bh" | 'C' => "ch" | 'G' => "gh" | 'S' => "ś"
  | 'M' => "ṃ" | 'N' => "ṅ" | 'Y' => "ñ"
  | x => String.singleton x)

-- coverage: 1.3.3 | parse | The final c of kmarac, ghurac and kurac is lost in all three analyses.
-- coverage: 1.3.8 | parse | Initial k and gh mark these non-taddhita suffixes, unlike the internal k of ūka.
-- coverage: 1.3.9 | parse | The two different marker lists of ghurac and kurac leave the same overt residue.
-- connects: Panini.Batch.B008 | Panini.Batch.B047 | parse | Elision and complete phone conversion recover each of the five agent-affix residues.
theorem parse (a : Family) :
    marks a = (match a with
      | .kmarac | .kurac => [k,cFinal]
      | .ghurac => [gh,cFinal]
      | _ => []) ∧
    (audible a).mapM letter = some (body a) ∧ body a ≠ [] ∧
    spell (body a) = B047.residue a.krt := by
  cases a <;> decide

def affix (a : Family) : B175.Affix :=
  {kind := .ardha, first := (body a).head (parse a).2.2.1, rest := (body a).tail,
   mark := if k ∈ marks a then .kit else .free}

-- coverage: 7.2.8 | onset | After marker removal the m and r residues start in vaŚ and the three vowel-initial residues do not.
-- connects: Panini.Batch.B008 | Panini.Batch.B165 | onset | The vaŚ check sees the onset of the surviving kṛt, including m after deletion of k.
theorem onset (a : Family) (r : B165.Root) :
    (affix a).text = body a ∧
    (B165.startsIn (decode .v 10) (String.mk (body a)) = true ↔
      a = .kmarac ∨ a = .ra) ∧
    (a = .ra → B165.slot r .ra = [String.mk (body a)]) := by
  refine ⟨?_, ?_, ?_⟩
  · cases a <;> rfl
  · cases a <;> decide
  · rintro rfl
    exact (B165.vash_krt r).2.1

/-- Test the shared grade position with any onset. The consonantal d
rules out the separate jāgṛ license in the k-marked branch. -/
-- coverage: 1.1.5 | id_grade | Initial k suppresses the light-penultimate operation in kurac. The gh of ghurac is distinct from g.
-- coverage: 7.3.86 | id_grade | Any simple base in -id would yield -ed before ghurac at this step.
-- connects: Panini.Batch.B008 | Panini.Batch.B175 | id_grade | Identical surviving ura with two different markers has opposite consequences for guṇa.
theorem id_grade (xs : List Char) :
    body .ghurac = body .kurac ∧
    B175.regular (xs ++ ['i','d']) .simple (affix .ghurac) = xs ++ ['e','d'] ∧
    B175.regular (xs ++ ['i','d']) .simple (affix .kurac) = xs ++ ['i','d'] := by
  have hn : xs ++ ['i','d'] ≠ "jAgf".toList := by
    intro h
    have := congrArg List.getLast? h
    simp at this
  have h₁ : (affix .ghurac).openGrade = true := rfl
  have h₂ : (affix .kurac).openGrade = false := rfl
  refine ⟨rfl, ?_, ?_⟩
  · simp only [B175.regular, h₁, Bool.true_or, if_true, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    simp [B175.consonants, B175.internalSite, B175.shortIk, B175.History.abhyasta, B175.guna]
  · simp only [B175.regular, h₂, B175.jagrLicense, beq_eq_false_iff_ne.mpr hn,
      Bool.false_and, Bool.false_or, Bool.false_eq_true, if_false]


/-! ## Compute the two sides of the contact -/

inductive Intensive where
  | yaj | jap | dash
  deriving DecidableEq, Repr

def Intensive.first : Intensive → String
  | .yaj => "y" | .jap => "j" | .dash => "d"

def Intensive.last : Intensive → Char
  | .yaj => 'j' | .jap => 'p' | .dash => 'S'

def Intensive.root (i : Intensive) := i.first.data ++ ['a', i.last]

def additions (i : Intensive) :=
  B181.additions .yang ⟨i.first,.a⟩ ⟨[i.first],.a,[spell [i.last]]⟩

def augment (i : Intensive) : B180.Addition :=
  if "n" ∈ additions i then .nuk else .none

def abhyasa (i : Intensive) : List Char :=
  let x := B180.intensiveCopy .yang (augment i) ⟨i.first,.a⟩
  (x.text ++ (augment i).text).data.map fun c => if c = 'ā' then 'A' else c

-- coverage: 7.4.83 | copy_grade | The reduplicative a lengthens only in yaj among the three yaṅ sources for ūka.
-- coverage: 7.4.86 | copy_grade | Jap and the reduced daś supply nuk and thus prevent that lengthening.
-- connects: Panini.Batch.B181 | Panini.Batch.B180 | copy_grade | Select the augment from the actual following root and apply its effect to the open copy.
theorem copy_grade (i : Intensive) :
    additions i = [(augment i).text] ∧
    abhyasa i = i.first.data ++ (if i = .yaj then ['A'] else ['a','n']) := by
  cases i <;> decide

/-- Here g, j and d are the only possible stops after internal n. -/
def nextStop : Char → Option (B192.Place × Sound)
  | 'g' => some (.velar,.g)
  | 'j' => some (.palatal,.j)
  | 'd' => some (.dental,.d)
  | _ => none

def link (ch : Char) : List Char :=
  (nextStop ch).toList.flatMap fun (row,stop) =>
  (B192.nasals .internal [] .dental (.stop row .voiced) []).flatMap fun middle =>
  if middle ≠ .anusvara then [] else
  (B200.parasavarna .anusvara stop false).filterMap fun
    | .bare x => some (B175.code x)
    | _ => none

def assimilate : List Char → List Char
  | 'n' :: ch :: xs =>
    match link ch with
    | [v] => v :: ch :: assimilate xs
    | _ => 'n' :: ch :: assimilate xs
  | x :: xs => x :: assimilate xs
  | [] => []

/-- B173 designates the ghit class by ghañ. Only its ordinary j rule is
needed here. The lexical exceptions in B173 affect none of these bases. -/
def velarize (a : Family) (cs : List Char) : List Char :=
  match cs.reverse with
  | 'j' :: ys =>
    let f : B173.Affix := if gh ∈ marks a then .ghan else .other
    ys.reverse ++ [B173.finalSound ⟨String.mk ys.reverse, 'j', f, "", .ordinary⟩]
  | _ => cs

-- coverage: 7.3.52 | velar_nasal | The gh marker of ghurac alone in this pair turns final j into g at bhañj.
-- coverage: 8.3.24 | velar_nasal | In the supplied underlying Banj pattern of bhañj, n precedes a voiced stop in either trial.
-- coverage: 8.4.58 | velar_nasal | The nasal is velar after the j to g operation and palatal without that operation.
-- connects: Panini.Batch.B173 | Panini.Batch.B192 | velar_nasal | Process the actual stop after the ghit edit at the internal nasal contact.
-- connects: Panini.Batch.B192 | Panini.Batch.B200 | velar_nasal | The internal anusvāra inherits the new stop's row. Reversing the steps would leave the wrong nasal.
theorem velar_nasal :
    link 'j' = ['Y'] ∧ link 'g' = ['N'] ∧ link 'd' = ['n'] ∧
    velarize .ghurac "Banj".data = "Bang".data ∧
    spell (assimilate (velarize .ghurac "Banj".data)) = "bhaṅg" ∧
    spell (assimilate (velarize .kurac "Banj".data)) = "bhañj" ∧
    spell (velarize .ghurac (assimilate "Banj".data)) ≠ "bhaṅg" := by decide

inductive Entry where
  | sr | ghas | ad | bhanj | bhas | mid | vid | bhid | chid
  | jagr | intensive (i : Intensive)
  | nam | kamp | smi | kam | hims | dip
  deriving DecidableEq, Repr

def Entry.family : Entry → Family
  | .sr | .ghas | .ad => .kmarac
  | .bhanj | .bhas | .mid => .ghurac
  | .vid | .bhid | .chid => .kurac
  | .jagr | .intensive _ => .uka
  | _ => .ra

def Entry.role : Entry → B047.Role
  | .bhanj | .bhid | .chid => .objectAsAgent
  | _ => .agent

/-- SLP1 before the nasal contact, including the already supplied
anusvāra of hiṃs. The yaṅ entries use the reduced base. -/
def Entry.raw : Entry → List Char
  | .sr => "sf".data | .ghas => "Gas".data | .ad => "ad".data
  | .bhanj => "Banj".data | .bhas => "BAs".data | .mid => "mid".data
  | .vid => "vid".data | .bhid => "Bid".data | .chid => "Cid".data
  | .jagr => "jAgf".data | .intensive i => i.root
  | .nam => "nam".data | .kamp => "kamp".data | .smi => "smi".data
  | .kam => "kam".data | .hims => "hiMs".data | .dip => "dIp".data

def Entry.key (e : Entry) : B047.Base :=
  let root := spell (assimilate e.raw)
  match e with
  | .vid => B047.readAs root .know
  | .intensive .dash => B047.secondary .yang "daṃś"
  | .intensive _ => B047.secondary .yang root
  | _ => B047.simple root

def prepare (e : Entry) : List Char :=
  match e with
  | .intensive i => abhyasa i ++ i.root
  | _ => e.raw

def graded (e : Entry) :=
  let history := match e with
    | .intensive _ => B175.History.repeated
    | _ => .simple
  B175.regular (prepare e) history (affix e.family)

def leftSide (e : Entry) := assimilate (velarize e.family (graded e))

def stem (e : Entry) := spell (leftSide e ++ body e.family)

-- coverage: 3.2.160 | kmarac_grade | None of sṛ, ghas or ad changes grade before the m of marker-stripped kmarac.
-- coverage: 3.2.165 | kmarac_grade | Jāgṛ takes the unmarked long ūka giving jāgarūka with ar in place of ṛ.
-- coverage: 7.3.84 | kmarac_grade | Compare the final ṛ bases before their two different affix markers.
-- connects: Panini.Batch.B008 | Panini.Batch.B175 | kmarac_grade | Parsed marker flags distinguish the two final-ṛ outcomes despite both being verbal suffixes.
theorem kmarac_grade :
    (∀ e ∈ [Entry.sr,.ghas,.ad], graded e = e.raw) ∧
    stem .sr = "sṛmara" ∧ stem .ghas = "ghasmara" ∧ stem .ad = "admara" ∧
    graded .jagr = "jAgar".data ∧ stem .jagr = "jāgarūka" ∧
    B175.regular Entry.sr.raw .simple (affix .uka) = "sar".data := by decide

-- coverage: 3.2.166 | intensive_stems | Build all three ūka forms and check that deleting yaṅ from the lexical input removes this derivation.
-- connects: Panini.Batch.B180 | Panini.Batch.B047 | intensive_stems | Length and nasal augmentation of the copy recover the separately listed agent stems.
-- connects: Panini.Batch.B181 | Panini.Batch.B200 | intensive_stems | Nuk gives ñ in jañjapūka and n in dandaśūka according to the following root onset.
theorem intensive_stems (i : Intensive) :
    let e := Entry.intensive i
    stem e = (match i with
      | .yaj => "yāyajūka" | .jap => "jañjapūka" | .dash => "dandaśūka") ∧
    B047.derive B047.usual e.key .longUka = some (stem e) ∧
    B047.derive B047.usual (B047.simple e.key.text) .longUka = none := by
  cases i <;> decide +kernel


/-! ## Compare the derivation with the independent lexical rules -/

def families : List Family := [.kmarac,.ghurac,.kurac,.uka,.ra]

def applies (ctx : B047.Context) (e : Entry) : Bool :=
  ctx.present && ctx.reading != .episode && ctx.role == e.role

private theorem normalize (ctx : B047.Context) (b : B047.Base) (a : Family) :
    B047.derive ctx b a.krt =
      if ctx.present && ctx.reading != .episode then
        B047.derive {role := ctx.role} b a.krt else none := by
  obtain ⟨p,r,s,v⟩ := ctx
  cases p <;> cases r <;> cases s <;> cases a <;> rfl

set_option maxHeartbeats 600000 in
private theorem classified (e : Entry) (r : B047.Role) :
    ∀ a ∈ families, B047.derive {role := r} e.key a.krt =
      if r = e.role ∧ a = e.family then some (stem e) else none := by
  cases e <;> (try rename_i i; cases i) <;> cases r <;> decide +kernel

-- coverage: 3.2.160 | selection | The sṛ group selects kmarac precisely on qualifying ordinary-agent readings in this five-affix domain.
-- coverage: 3.2.161 | selection | For ghurac the karmakartṛ condition switches on only at bhañj. Mid and bhās require ordinary agency.
-- coverage: 3.2.162 | selection | Among the selected kurac bases, bhid and chid require the karmakartṛ reading and knowing vid the agent reading.
-- coverage: 3.2.165 | selection | The simple jāgṛ entry and all three yaṅ entries agree on ūka under the same inherited conditions.
-- coverage: 3.2.166 | selection | Recover the independent copy and augmentation results under every context for the three yaṅ entries.
-- coverage: 3.2.167 | selection | For the six unprefixed ra entries the grade calculation and unaugmented residue agree with the ordinary agent branch.
-- connects: Panini.Batch.B047 | Panini.Batch.B175 | selection | All five lexical branches agree with the grade calculation and the independent role split, including wrong-affix queries.
-- connects: Panini.Batch.B047 | Panini.Batch.B173 | selection | The special bhañj branch agrees with the ghit final edit followed by nasal assimilation.
theorem selection (ctx : B047.Context) (e : Entry) (a : Family) :
    B047.derive ctx e.key a.krt =
      if applies ctx e && a == e.family then some (stem e) else none := by
  rw [normalize, classified e ctx.role a (by cases a <;> decide)]
  by_cases active : (ctx.present && ctx.reading != .episode) = true
  · rw [if_pos active]
    simp [applies, active, and_assoc]
  · rw [if_neg active]
    unfold applies
    rw [Bool.eq_false_iff.mpr active]
    simp

/-- Acquisition and knowing have the same spelling at input. A generic
patient reading never licenses the spontaneous reading by itself. -/
-- coverage: 3.2.162 | sense_filter | The supplied vid sense is checked independently of role and temporal scope.
theorem sense_filter (ctx : B047.Context) (s : B047.Sense) :
    B047.derive ctx (B047.readAs "vid" s) .kurac =
      if applies ctx .vid && s == .know then some "vidura" else none := by
  change B047.derive ctx _ Family.kurac.krt = _
  rw [normalize]
  unfold applies
  cases h : (ctx.present && ctx.reading != .episode) <;> cases h' : ctx.role <;>
    cases s <;> rfl

theorem controls :
    stem .mid = "medura" ∧ stem .vid = "vidura" ∧ stem .bhid = "bhidura" ∧
    stem .chid = "chidura" ∧ stem .smi = "smera" ∧
    B047.derive B047.usual Entry.bhanj.key .ghurac = none ∧
    B047.derive B047.spontaneous Entry.mid.key .ghurac = none ∧
    B047.derive {role := .patient} Entry.chid.key .kurac = none ∧
    B047.derive {reading := .episode} Entry.smi.key .ra = none ∧
    B047.screen Entry.dip.key.text [.yuc,.ra] = [.ra] ∧ stem .dip = "dīpra" := by
  decide +kernel


/-! ## Recovery without a supplied stem, role or technical affix -/

def base (e : Entry) : String := String.mk (stem e).data.dropLast

theorem stem_valid (e : Entry) :
    Retroflex.base? (stem e) = some (base e) ∧ stem e = base e ++ "a" := by
  cases e <;> (try rename_i i; cases i) <;> decide +kernel

/-- A short initial segment determines the *candidate* throughout this
inventory. It has no authority to license a word. Full paradigm matching
below supplies the acceptance test, including the rest of the stem. -/
def candidate (word : String) : Option Entry :=
  match word.data with
  | 's' :: 'ṛ' :: _ => some .sr
  | 'g' :: 'h' :: _ => some .ghas
  | 'a' :: 'd' :: _ => some .ad
  | 'b' :: 'h' :: 'a' :: _ => some .bhanj
  | 'b' :: 'h' :: 'ā' :: _ => some .bhas
  | 'b' :: 'h' :: 'i' :: _ => some .bhid
  | 'm' :: 'e' :: _ => some .mid
  | 'v' :: 'i' :: _ => some .vid
  | 'c' :: 'h' :: _ => some .chid
  | 'j' :: 'ā' :: _ => some .jagr
  | 'y' :: 'ā' :: _ => some (.intensive .yaj)
  | 'j' :: 'a' :: _ => some (.intensive .jap)
  | 'd' :: 'a' :: _ => some (.intensive .dash)
  | 'n' :: 'a' :: _ => some .nam
  | 'k' :: 'a' :: 'm' :: 'p' :: _ => some .kamp
  | 'k' :: 'a' :: 'm' :: 'r' :: _ => some .kam
  | 's' :: 'm' :: _ => some .smi
  | 'h' :: 'i' :: _ => some .hims
  | 'd' :: 'ī' :: _ => some .dip
  | _ => none

set_option maxRecDepth 3000 in
theorem recognize (e : Entry) (ending : String) :
    candidate (base e ++ ending) = some e := by
  unfold candidate
  rw [String.data_append]
  cases e <;> (try rename_i i; cases i) <;> rfl

open B063 (Case Count)
open Paradigm (Cell Gender)

def generate (ctx : B047.Context) (e : Entry) (a : Family)
    (g : Gender) (cs : Case) (n : Count) : List String :=
  ((B047.derive ctx e.key a.krt).bind Retroflex.base?).toList.flatMap fun b =>
    Paradigm.forms b g cs n

def recover (g : Gender) (word : String) : List (Entry × Cell) :=
  (candidate word).toList.flatMap fun e =>
    (Paradigm.analyze (stem e) g word).map (e,·)

-- connects: Panini.Batch.B047 | Panini.Grammar.Paradigm | generate_eq | A grammatical stem enters the full short-a paradigm exactly in the licensed role, reading and suffix context.
theorem generate_eq (ctx : B047.Context) (e : Entry) (a : Family)
    (g : Gender) (cs : Case) (n : Count) :
    generate ctx e a g cs n =
      if applies ctx e && a == e.family then Paradigm.forms (base e) g cs n else [] := by
  unfold generate
  rw [selection]
  split <;> simp [(stem_valid e).1]

private theorem seen {e : Entry} {g : Gender} {cs : Case} {n : Count} {w : String}
    (hw : w ∈ Paradigm.forms (base e) g cs n) : candidate w = some e := by
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hw
  exact recognize _ _

theorem recover_iff (e : Entry) (g : Gender) (cs : Case) (n : Count) (w : String) :
    (e,cs,n) ∈ recover g w ↔ w ∈ Paradigm.forms (base e) g cs n := by
  simp only [recover, List.mem_flatMap, Option.mem_toList, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, x, hx, rfl, rfl⟩
    simpa [Paradigm.analyze, (stem_valid _).1, Paradigm.mem_search_iff] using hx
  · intro h
    exact ⟨e, seen h, (cs,n), by
      simpa [Paradigm.analyze, (stem_valid e).1, Paradigm.mem_search_iff] using h,
      rfl, rfl⟩

/-- The analyzer need not choose a unique characteristic reading or
register. Retesting the recovered entry against the proposed context
and technical suffix is necessary and sufficient for generation. -/
-- connects: Panini.Batch.B047 | Panini.Grammar.Paradigm | inverse | The context-sensitive generator and the word-driven analysis agree for arbitrary words and all seven case rows.
theorem inverse (ctx : B047.Context) (e : Entry) (a : Family)
    (g : Gender) (cs : Case) (n : Count) (w : String) :
    w ∈ generate ctx e a g cs n ↔
      applies ctx e = true ∧ a = e.family ∧ (e,cs,n) ∈ recover g w := by
  rw [generate_eq, recover_iff]
  split <;> simp_all [and_assoc]

/-- Given any successful generation, the full list of inverse analyses
consists of that one entry paired with the entire syncretic class. -/
theorem recovered {ctx : B047.Context} {e : Entry} {a : Family}
    {g : Gender} {cs : Case} {n : Count} {w : String}
    (h : w ∈ generate ctx e a g cs n) :
    recover g w = (Paradigm.readings g cs n).map (e,·) := by
  have hw := (recover_iff e g cs n w).mp ((inverse ctx e a g cs n w).mp h).2.2
  simp [recover, seen hw, Paradigm.analyze_exact (stem_valid e).1 hw]


private theorem source {ctx : B047.Context} {e : Entry} {a : Family}
    {g : Gender} {cs : Case} {n : Count} {w : String}
    (h : w ∈ generate ctx e a g cs n) :
    candidate w = some e ∧ a = e.family ∧ ctx.role = e.role := by
  obtain ⟨u, v, t⟩ := (inverse _ _ _ _ _ _ _).mp h
  exact ⟨seen ((recover_iff _ _ _ _ _).mp t), v,
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp u).2⟩

/-- Even allowing a change of gender, case, number, reading and
register, overlap in this inventory preserves the entire lexical
analysis, the technical affix and the agent construal. -/
theorem unique_history {ctx ctx' : B047.Context} {e e' : Entry} {a a' : Family}
    {g g' : Gender} {cs cs' : Case} {n n' : Count} {w : String}
    (h : w ∈ generate ctx e a g cs n) (h' : w ∈ generate ctx' e' a' g' cs' n') :
    e = e' ∧ a = a' ∧ ctx.role = ctx'.role := by
  obtain ⟨p,q,r⟩ := source h
  obtain ⟨p',q',r'⟩ := source h'
  have ee := Option.some.inj (p.symm.trans p')
  subst e'
  exact ⟨rfl, q.trans q'.symm, r.trans r'.symm⟩

theorem samples :
    generate B047.spontaneous .bhanj .ghurac .neuter .nom .sg = ["bhaṅguram"] ∧
    generate B047.spontaneous .bhid .kurac .neuter .nom .pl = ["bhidurāṇi"] ∧
    generate B047.usual .vid .kurac .masc .instr .sg = ["vidureṇa"] ∧
    generate B047.usual .mid .ghurac .masc .nom .sg = ["meduraḥ"] ∧
    generate B047.usual .jagr .uka .masc .nom .sg = ["jāgarūkaḥ"] ∧
    generate B047.usual .dip .ra .neuter .nom .sg = ["dīpram"] := by
  decide +kernel

theorem ambiguities :
    recover .neuter "bhidure" =
      [(.bhid,.nom,.du),(.bhid,.acc,.du),(.bhid,.loc,.sg)] ∧
    recover .masc "bhidure" = [(.bhid,.loc,.sg)] ∧
    recover .neuter "kamrāṇi" = [(.kam,.nom,.pl),(.kam,.acc,.pl)] ∧
    recover .neuter "kamprāṇi" = [(.kamp,.nom,.pl),(.kamp,.acc,.pl)] := by
  refine ⟨?_,?_,?_,?_⟩
  · exact recovered (ctx := B047.spontaneous) (e := .bhid) (a := .kurac)
      (cs := .loc) (n := .sg) (by decide +kernel)
  · exact recovered (ctx := B047.spontaneous) (e := .bhid) (a := .kurac)
      (cs := .loc) (n := .sg) (by decide +kernel)
  · exact recovered (ctx := B047.usual) (e := .kam) (a := .ra)
      (cs := .nom) (n := .pl) (by decide +kernel)
  · exact recovered (ctx := B047.usual) (e := .kamp) (a := .ra)
      (cs := .nom) (n := .pl) (by decide +kernel)

theorem malformed :
    candidate "bhañguram" = some .bhanj ∧ recover .neuter "bhañguram" = [] ∧
    candidate "vidurena" = some .vid ∧ recover .masc "vidurena" = [] ∧
    recover .masc "veduraḥ" = [] ∧ recover .neuter "bhidurāni" = [] := by
  decide +kernel

end Panini.Derivation.CharacterNouns
