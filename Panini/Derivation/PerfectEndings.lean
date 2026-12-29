import Panini.Grammar.Personal
import Panini.Grammar.Perfect
import Panini.Grammar.Paradigm
import Panini.Batch.B155
import Panini.Batch.B157
import Panini.Batch.B159
import Panini.Batch.B164
import Panini.Batch.B165
import Panini.Batch.B168
import Panini.Batch.B187
import Panini.Batch.B194

/-!
# Borrowed endings versus genuine liṭ

We restrict the input to adjacent adādi vid 'know' and brū 'speak'
in laṭ parasmaipada, the synthetic parasmaipada perfect of vid, and
both perfect series of pac. The intended root, lakāra and pada are
inputs. No selection of tense, lexical sense or pada is inferred here.
For vid exclude the periphrastic perfect and the intervening vikaraṇas
of its homonyms. These are ordinary unprefixed words at pause with no
Vedic or accent options. We take the dental pecidhve and the augmented
viveditha of the cited paradigms. Order within alternatives is incidental.

Kāśikā on 3.4.77–84 and Bālamanoramā at 3.4.83 for the true perfect
of vid, and Puṣpā Dīkṣita's worked perfect of pac:
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.79.htm
* https://www.learnsanskrit.org/vyakarana/tinanta/tin-siddhi/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.83.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.84.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/dhAtu-prakriyA/articles/dIxita-puShpA/2_ArdhadhAtuka-prakaraNa/09_liT/
-/

namespace Panini.Derivation.PerfectEndings
open Panini.Batch Panini.Grammar
open B061 (Slot)

inductive Series where
  | knows | says | knew | cooked | middle
  deriving DecidableEq, Repr

def Series.base : Series → B061.Base
  | .knows | .knew => .vidKnow
  | .says => .bru
  | .cooked | .middle => .ordinary "pac"

def Series.pada : Series → B061.Pada
  | .middle => .atmane
  | _ => .parasmai

def Series.origin : Series → B061.Lakara
  | .knows | .says => .lat
  | _ => .lit

/-- The source p test cannot be reconstructed from the replacement
citation alone. Keep it separately, as in Grammar.Perfect. -/
structure Step where
  original : B061.Ending
  root : String
  ending : B061.Ending
  deriving DecidableEq, Repr

def start (f : Series) (s : Slot) := B061.assign f.pada s (.la f.origin)

def choose (f : Series) (s : Slot) : List Step :=
  (start f s).affix.toList.flatMap fun original =>
    (B061.refineToken f.base (start f s)).map fun e => ⟨original, e.1, e.2⟩

-- coverage: 3.4.77 | history | Assign only the tagged lakāra and retain its origin into refinement in the five selected series.
-- coverage: 3.4.78 | history | All person and number cells keep the marked citation of their original tiṅ, including after optional replacement.
-- connects: Panini.Grammar.Personal | Panini.Batch.B061 | history | The same agreement slot supplies the initial citation under both laṭ and liṭ.
theorem history (f : Series) (a : Personal.Agreement) :
    let s := Personal.slot a
    start f s = .ting f.origin f.pada s ∧
    ∀ x ∈ choose f s, x.original = B061.basic f.pada s ∧
      (x.root, x.ending) ∈ B061.forms f.base f.origin f.pada s := by
  dsimp only
  refine ⟨rfl, ?_⟩
  simp [choose, start, B061.assign, B061.Token.affix, B061.forms]
  rintro x left right h rfl
  exact ⟨rfl,h⟩

/-- Recover the ordered pair without allowing either cross-product
of the brū branches. -/
theorem choose_eq (f : Series) (s : Slot) :
    choose f s = (B061.forms f.base f.origin f.pada s).map
      (fun e => ⟨B061.basic f.pada s, e.1, e.2⟩) := by
  cases f <;> cases s <;> rfl

/-- Transcribe precisely the digraphs of this ending inventory. -/
def sounds : List Char → List Char
  | 't' :: 'h' :: xs => 'T' :: sounds xs
  | 'j' :: 'h' :: xs => 'J' :: sounds xs
  | 'd' :: 'h' :: xs => 'D' :: sounds xs
  | 'ā' :: xs => 'A' :: sounds xs
  | 'ū' :: xs => 'U' :: sounds xs
  | c :: xs => c :: sounds xs
  | [] => []

def roman (x : List Char) : String :=
  String.join (x.map fun c => match c with
    | 'T' => "th" | 'D' => "dh" | 'J' => "jh" | 'A' => "ā"
    | 'U' => "ū" | 'I' => "ī" | 'z' => "ṣ" | _ => String.singleton c)

theorem transcribe (p : B061.Pada) (s : Slot) :
    roman (sounds (B061.basic p s).text.data) = (B061.basic p s).text ∧
    roman (sounds (B061.middle .lit s).text.data) = (B061.middle .lit s).text ∧
    roman (sounds (B061.perfectActive s).text.data) = (B061.perfectActive s).text := by
  cases p <;> cases s <;> decide +kernel

/-!
## Local sound operations

Use B187's root-final step before the unvoiced-stop step. This ordering
is significant for āh + tha. B194 tests an affixal s after the i-series
vowel irrespective of its length here. The remaining final s goes to
visarga only at pause.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.35.htm
* https://sanskritvidya.com/panini/8/3/59
* https://sanskritvidya.com/panini/8/4/55
-/

def weakStop (c y : Char) : Char :=
  let next : Option Sound := match y with
    | 't' => some .t | 'T' => some .th | 's' => some .s | _ => none
  match c, next with
  | 'd', some x => B175.code (B200.before .dental true false x)
  | 'T', some x => B175.code (B200.before .dental false true x)
  | _, _ => c

def sibilant (c : Char) (xs : List Char) : List Char :=
  match xs with
  | 's' :: y :: ys =>
    let x : Option Sound := match c with
      | 'i' | 'I' => some .i | 'd' => some .d | _ => none
    match x with
    | some trig =>
      if B194.internal .affix [.sound trig] [.sound (if y = 'e' then .e else .i)] = .replace then 'z' :: y :: ys else xs
    | none => xs
  | _ => xs

def joint (root : String) (host suffix : List Char) : List Char :=
  match host.reverse, suffix with
  | c :: rev, y :: _ =>
    let out := B187.finals (B187.verb root) ⟨rev.reverse, c, suffix⟩
    rev.reverse ++ [weakStop (out.headD c) y] ++ sibilant c suffix
  | _, _ => host ++ suffix

-- connects: Panini.Batch.B187 | Panini.Batch.B200 | dental_steps | Āh before tha reaches aspirated th, then devoicing removes the first aspiration. The unaugmented pac ending velarizes c instead.
theorem dental_steps :
    B187.finals (B187.verb "Ah") ⟨['A'],'h',"Ta".toList⟩ = ['T'] ∧
    joint "Ah" "Ah".toList "Ta".toList = "AtTa".toList ∧
    joint "Ah" "Ah".toList "atus".toList = "Ahatus".toList ∧
    joint "vid" "ved".toList "Ta".toList = "vetTa".toList ∧
    joint "pac" "papac".toList "Ta".toList = "papakTa".toList := by decide


/-! ## laṭ with real and substituted present endings

Carry the source p test into the grade decision for the nine present
slots of vid. Even an ending with the citation of a liṭ substitute keeps
its present origin here. In particular no perfect reduplication or iṭ
of thal is introduced. For brū the optional āh is chosen together with
the new ending. Only a surviving brū can receive īṭ.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.93.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.77.htm
* https://sanskritvidya.com/panini/7/3/86
-/

def presentInput (x : Step) : B175.Affix :=
  let host := sounds x.root.data
  let body := B159.jhEdit (.simple host) (sounds x.ending.text.data)
  {kind := .sarvaTin, first := body.headD 'a', rest := body.drop 1, pit := x.original.pit}

/-- The three boundaries in the present of brū are o + ī after grade
and augment, ū before a vowel after jh replacement, and unchanged ū
before an unaugmented consonant. -/
def presentContact (root : String) (host : List Char) (a : B175.Affix) : List (List Char) :=
  if host = "brU".toList then
    (B155.rootStem .ordinary .verbal [] ['b','r'] .uu .sarvadhatuka a.text).map
      (fun q => joint root q a.text)
  else if a.first = 'I' ∧ host.getLast? = some 'o' then
    [joint root (B175.joinO host {a with rest := []}) a.rest]
  else [joint root host a.text]

def presentRaw (x : Step) : List (List Char) :=
  let r := sounds x.root.data
  (B175.endings r .vikLuk .ordinary .usual (presentInput x)).flatMap fun a =>
    (B175.grade r .vikLuk a).flatMap fun q => presentContact (String.mk r) q a

def finish (xs : List (List Char)) := xs.flatMap (fun w => Paradigm.pause (roman w))

def presentWords (f : Series) (s : Slot) :=
  if f.origin = .lat then (choose f s).flatMap (fun x => finish (presentRaw x)) else []

def firstFive (s : Slot) := decide (s ∈ B061.slots.take 5)

-- coverage: 3.4.83 | borrowed | Vid 'know' permits the entire second series with the same original p test for each slot. Homonymous vid does not.
-- connects: Panini.Batch.B061 | Panini.Batch.B175 | borrowed | Both alternatives enter the grade engine as sārvadhātuka, preserving the source marker rather than reading it on ṇal.
theorem borrowed (s : Slot) :
    (choose .knows s).map Step.ending = [B061.basic .parasmai s, B061.perfectActive s] ∧
    (choose .knows s).map (fun x => (presentInput x).openGrade) =
      List.replicate 2 (B061.basic .parasmai s).pit ∧
    B061.forms (.ordinary "vid") .lat .parasmai s = [("vid", B061.basic .parasmai s)] := by
  cases s <;> decide +kernel

-- coverage: 3.4.84 | linked | Āh and the liṭ-series substitute go together exactly in the first five slots. Neither half can be independently selected.
theorem linked (s : Slot) :
    let a := B061.basic .parasmai s
    let b := B061.perfectActive s
    (⟨a, "āh", b⟩ ∈ choose .says s ↔ firstFive s) ∧
    ⟨a, "brū", b⟩ ∉ choose .says s ∧ ⟨a, "āh", a⟩ ∉ choose .says s ∧
    (presentWords .says s).length = if firstFive s then 2 else 1 := by
  cases s <;> decide +kernel

def vidTable : List (List String) :=
  [["vetti","veda"], ["vittaḥ","vidatuḥ"], ["vidanti","viduḥ"],
   ["vetsi","vettha"], ["vitthaḥ","vidathuḥ"], ["vittha","vida"],
   ["vedmi","veda"], ["vidvaḥ","vidva"], ["vidmaḥ","vidma"]]

def bruTable : List (List String) :=
  [["bravīti","āha"], ["brūtaḥ","āhatuḥ"], ["bruvanti","āhuḥ"],
   ["bravīṣi","āttha"], ["brūthaḥ","āhathuḥ"], ["brūtha"],
   ["bravīmi"], ["brūvaḥ"], ["brūmaḥ"]]

-- connects: Panini.Batch.B159 | Panini.Batch.B155 | present_tables | In bruvanti, jhi feeds a vowel-initial ending into the root-final ū operation.
-- connects: Panini.Batch.B175 | Panini.Batch.B194 | present_tables | The ī augment of brū feeds affixal s retroflexion in bravīṣi, unlike vetsi.
theorem present_tables :
    B061.slots.map (presentWords .knows) = vidTable ∧
    B061.slots.map (presentWords .says) = bruTable := by decide +kernel


/-!
## Synthetic perfect

The copy algorithm consumes the same root as the kit decision. We keep
the inherited p status and the substitution's own ṇ, l, ś and c in
different fields. For perfect middle consonant onsets here take iṭ.
For active va and ma consult the perfect-specific iṭ table, and for
thal the root-specific alternatives. The short-a contraction is limited
to these two roots, neither belonging to the exceptional lists.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.120.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.121.htm
* https://sanskritvidya.com/panini/7/2/13
-/

def segment : String → Option B123.Block
  | "pac" => some ⟨[.p], .a, [.c]⟩
  | "vid" => some ⟨[.v], .i, [.d]⟩
  | _ => none

def translate : B123.Block → Option B005.Root
  | ⟨[.p], .a, [.c]⟩ => some ⟨[.p], .a, [.c]⟩
  | ⟨[.v], .i, [.d]⟩ => some ⟨[.v], .i, [.d]⟩
  | _ => none

def prepare (b : B123.Block) (k : Bool) : Option B157.Root := do
  let copied := B123.perfect k b
  let first ← translate copied.first
  let second ← translate copied.second
  let reduced := Perfect.lower first
  let nucleus ← match reduced.v with
    | .a => some 'a' | .i => some 'i' | _ => none
  let copy := reduced.onset.map B175.code ++ [nucleus] ++ reduced.coda.map B175.code
  return ⟨String.mk (second.onset.map B175.code), Perfect.vocal second.vowel,
    String.mk (second.coda.map B175.code), String.mk copy⟩

def vid : B157.Root := ⟨"v",'i',"d","vi"⟩

-- connects: Panini.Batch.B123 | Panini.Grammar.Perfect | copies | Finite perfect copying and abhyāsa reduction produce vi and pa with the original second root intact.
theorem copies (k : Bool) :
    (segment "vid").bind (prepare · k) = some vid ∧
    (segment "pac").bind (prepare · k) = some B157.pac := by
  cases k <;> exact ⟨rfl, rfl⟩

/-- Factor out the two Boolean tests so that slots not named in B157
can use its stem operation without impersonating another ending. -/
def shorten (r : B157.Root) (kit augmentedThal : Bool) :=
  (kit || augmentedThal) && B157.regular r && !B157.excluded r

def simpleStem (r : B157.Root) (kit augmentedThal : Bool) : String :=
  if shorten r kit augmentedThal then B157.contracted r else B157.copied r

theorem shared_stem (e : B157.Ending) :
    B157.perfectStems B157.pac e false = [simpleStem B157.pac e.kit (e == .thal true)] ∧
    B157.perfectStems vid e false = [simpleStem vid e.kit (e == .thal true)] := by
  cases e with
  | thal b => cases b <;> decide
  | _ => decide

/-- Pac takes the regular invariably unaugmented tās setting for this
test. The value of this parameter has no effect for vid. For the
middle we take the consonant-initial iṭ pattern from the cited tables. -/
def litBodies (p : B061.Pada) (x : Step) : List (List Char) :=
  let body := sounds x.ending.text.data
  let last := fun e => (B165.slot (B165.root x.root) (.lit e false)).map String.toList
  if p = .atmane then
    [if B175.consonants.contains (body.headD 'a') then 'i' :: body else body]
  else match x.ending.citation with
    | "thal" => (B168.thal x.root true).map fun it => if it then 'i' :: body else body
    | "va" => last .va
    | "ma" => last .ma
    | _ => [body]

theorem thal_difference (tasAnit : Bool) :
    B168.thal "vid" tasAnit = [true] ∧
    B168.thal "pac" true = [false, true] ∧
    litBodies .parasmai ⟨B061.basic .parasmai .madSg, "pac", B061.perfectActive .madSg⟩ =
      ["Ta".toList, "iTa".toList] := by
  cases tasAnit <;> decide

def graded (r : B157.Root) (base : B005.Root) (k : Bool) (x : Step)
    (body : List Char) : List Char :=
  let withIt := x.ending.citation == "thal" && body.head? == some 'i'
  if shorten r k withIt then (B157.contracted r).toList
  else
    let right : B175.Affix := { kind := .ardha, pit := x.original.pit, mark := if k then .kit else .free, first := body.headD 'a', rest := body.drop 1 }
    r.copy.toList ++ B175.regular (Perfect.slp base) .repeated right

def litRaw (p : B061.Pada) (s : Slot) (x : Step) : List (List Char) :=
  (segment x.root).toList.flatMap fun b =>
    (translate b).toList.flatMap fun base =>
      (B005.lit base x.original.pit).paths.flatMap fun k =>
        (prepare b k).toList.flatMap fun r =>
          (litBodies p x).flatMap fun body =>
            let host := graded r base k x body
            if x.root = "pac" ∧ x.ending.citation = "ṇal" then
              B164.nalForms (if s = .uttSg then .speaker else .third) host
            else if body.head? = some 'i' ∧ x.ending.text = "se" then
              [joint x.root (host ++ ['i']) (body.drop 1)]
            else [joint x.root host body]

def words (f : Series) (s : Slot) : List String :=
  if f.origin = .lit then (choose f s).flatMap fun x => finish (litRaw f.pada s x)
  else presentWords f s

def perfectVid : List (List String) :=
  [["viveda"], ["vividatuḥ"], ["vividuḥ"], ["viveditha"], ["vividathuḥ"],
   ["vivida"], ["viveda"], ["vividiva"], ["vividima"]]

def activePac : List (List String) :=
  [["papāca"], ["pecatuḥ"], ["pecuḥ"], ["papaktha", "pecitha"], ["pecathuḥ"],
   ["peca"], ["papaca", "papāca"], ["peciva"], ["pecima"]]

def middlePac : List (List String) :=
  [["pece"], ["pecāte"], ["pecire"], ["peciṣe"], ["pecāthe"], ["pecidhve"],
   ["pece"], ["pecivahe"], ["pecimahe"]]

-- coverage: 3.4.82 | active_tables | The nine liṭ substitutions reach complete synthetic vid and pac forms including two pac thal options and two speaker singulars.
-- connects: Panini.Batch.B061 | Panini.Batch.B164 | active_tables | Two ṇal slots separate when optional speaker shortening is allowed for pac.
-- connects: Panini.Batch.B157 | Panini.Batch.B168 | active_tables | For pac only the augmented thal choice contracts the reduplicated stem.
-- connects: Panini.Batch.B165 | Panini.Batch.B061 | active_tables | Liṭ va and ma have iṭ on both roots in contrast to their laṭ lookalikes.
theorem active_tables :
    B061.slots.map (words .knew) = perfectVid ∧
    B061.slots.map (words .cooked) = activePac := by decide +kernel

-- coverage: 3.4.81 | middle_table | With pac, eś and irec give pece and pecire, with first person pece arising separately.
-- connects: Panini.Batch.B061 | Panini.Batch.B157 | middle_table | The middle substitutions join the contracted kit stem throughout the nine slots.
theorem middle_table : B061.slots.map (words .middle) = middlePac := by decide +kernel


-- coverage: 3.4.79 | middle_rules | Apart from ta and jha, the perfect middle agrees in sound with the independent present e series.
-- coverage: 3.4.80 | middle_rules | The thās slot alone gives se and leads to peciṣe with the affixal s change after iṭ.
-- connects: Panini.Grammar.Personal | Panini.Batch.B061 | middle_rules | Only two perfect slots diverge from the present middle under identical agreement.
theorem middle_rules (a : Personal.Agreement) :
    let s := Personal.slot a
    ((B061.middle .lit s).text =
      Personal.spell (B062.middleE (Personal.person62 a.person) (Personal.number62 a.number)) ↔
        s ≠ .praSg ∧ s ≠ .praPl) ∧
    ((B061.middle .lit s).text = "se" ↔ s = .madSg) ∧
    (s = .madSg → words .middle s = ["peciṣe"]) := by
  obtain ⟨p, n⟩ := a
  cases p <;> cases n <;> decide

/-- The three slots with overt a need the original slot information.
In particular replacing the source p test by the *new* ending's marker
would incorrectly erase the strong grade of ved-a. -/
theorem marker_contrast :
    let nal := B061.perfectActive .praSg
    let inherited : Step := ⟨B061.basic .parasmai .praSg, "vid", nal⟩
    let erased : Step := {inherited with original := nal}
    let plain : Step := ⟨B061.basic .parasmai .madPl, "vid", B061.perfectActive .madPl⟩
    nal.text = plain.ending.text ∧
    finish (presentRaw inherited) = ["veda"] ∧
    finish (presentRaw erased) = ["vida"] ∧
    finish (presentRaw plain) = ["vida"] ∧
    finish (litRaw .parasmai .praSg inherited) = ["viveda"] := by decide

/-- Every perfect-style choice after vid in laṭ has the same marked
ending as the actual perfect in the corresponding slot. -/
-- connects: Panini.Batch.B061 | Panini.Batch.B165 | different_origins | The shared va and ma citations trigger iṭ only in the genuine perfect. No laṭ alternative is a complete liṭ word.
theorem different_origins (s : Slot) :
    (choose .knows s).drop 1 = choose .knew s ∧
    ∀ w ∈ words .knows s, w ∉ words .knew s := by
  cases s <;> decide +kernel

/-! ## Recovery from pause forms

Recover the series and slot. Keep both analyses of a form shared by
the first and third singular, even when the marked endings differ.
The inventory is computed from the derivations. The explicit tables
serve as smaller certificates for the exhaustive comparison.
-/

def series : List Series := [.knows, .says, .knew, .cooked, .middle]

def table : Series → List (List String)
  | .knows => vidTable | .says => bruTable | .knew => perfectVid
  | .cooked => activePac | .middle => middlePac

theorem table_eq (f : Series) : B061.slots.map (words f) = table f := by
  cases f
  · exact present_tables.1
  · exact present_tables.2
  · exact active_tables.1
  · exact active_tables.2
  · exact middle_table

abbrev Key := Series × Slot
abbrev Row := String × Key

def rows (f : Series) : List Row :=
  B061.slots.flatMap fun s => (words f s).map (fun w => (w, f, s))

def expand (f : Series) (t : List (List String)) : List Row :=
  (B061.slots.zip t).flatMap fun p => p.2.map (fun w => (w, f, p.1))

theorem rows_eq (f : Series) : rows f = expand f (table f) := by
  rw [← table_eq]
  rfl

def inventory : List Row := series.flatMap rows
def ranked : List Row := series.flatMap (fun f => expand f (table f))

theorem inventory_eq : inventory = ranked := by
  unfold inventory ranked
  rw [funext rows_eq]

def lookup (entries : List Row) (w : String) : List Key :=
  (entries.filter fun row => row.1 == w).map Prod.snd

def read (w : String) := lookup inventory w

theorem lookup_iff (entries : List Row) (w : String) (key : Key) :
    key ∈ lookup entries w ↔ (w, key) ∈ entries := by
  simp [lookup]

theorem read_iff (f : Series) (s : Slot) (w : String) :
    (f,s) ∈ read w ↔ w ∈ words f s := by
  have hf : f ∈ series := by cases f <;> decide
  have hs : s ∈ B061.slots := by cases s <;> decide +kernel
  rw [read, lookup_iff]
  simp [inventory, rows, and_assoc]
  constructor
  · rintro ⟨f', _, s', _, _, h, rfl, rfl, rfl⟩
    exact h
  · intro h
    exact ⟨f, hf, s, hs, w, h, rfl, rfl, rfl⟩

def ambiguous (entries : List Row) : List String :=
  ((entries.map Prod.fst).eraseDups).filter fun w => 1 < (lookup entries w).length

theorem counts :
    inventory.length = 61 ∧ (inventory.map Prod.fst).eraseDups.length = 57 ∧
    inventory.Nodup := by
  rw [inventory_eq]
  decide +kernel

theorem ambiguous_words :
    ambiguous inventory = ["veda", "viveda", "papāca", "pece"] := by
  rw [inventory_eq]
  decide +kernel


theorem exact_ambiguity (w : String) :
    1 < (read w).length ↔ w ∈ ["veda", "viveda", "papāca", "pece"] := by
  rw [← ambiguous_words, ambiguous, List.mem_filter, decide_eq_true_eq]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  have nonempty : read w ≠ [] := by
    intro e
    simp [e] at h
  obtain ⟨key,hk⟩ := List.exists_mem_of_ne_nil (read w) nonempty
  have hr := (lookup_iff inventory w key).mp hk
  have all : ∀ x ∈ inventory, x.1 ∈ (inventory.map Prod.fst).eraseDups := by
    rw [inventory_eq]
    decide +kernel
  exact all (w,key) hr

theorem recovered :
    read "veda" = [(.knows,.praSg), (.knows,.uttSg)] ∧
    read "viveda" = [(.knew,.praSg), (.knew,.uttSg)] ∧
    read "papāca" = [(.cooked,.praSg), (.cooked,.uttSg)] ∧
    read "pece" = [(.middle,.praSg), (.middle,.uttSg)] ∧
    read "papaca" = [(.cooked,.uttSg)] ∧
    read "āttha" = [(.says,.madSg)] ∧
    read "vettha" = [(.knows,.madSg)] ∧
    read "viveditha" = [(.knew,.madSg)] ∧
    read "āhva" = [] ∧ read "brūthaḥ" = [(.says,.madDu)] := by
  simp only [read, inventory_eq]
  decide +kernel

def agree (f : Series) (x : Personal.Party) (a : Option B018.Associate) : List String :=
  (Personal.controller x a).toList.flatMap (fun c => words f (Personal.slot c))

-- connects: Panini.Grammar.Personal | Panini.Batch.B061 | agreement_iff | Resolve a surface form against a counted controller and any matching overt or understood pronoun.
theorem agreement_iff (f : Series) (x : Personal.Party) (a : Option B018.Associate) (w : String) :
    w ∈ agree f x a ↔
      ∃ n, Personal.CountFits x.count n ∧
        (f, Personal.slot ⟨B018.agree x.id a, n⟩) ∈ read w := by
  simp only [agree, List.mem_flatMap, Option.mem_toList, read_iff]
  constructor
  · rintro ⟨⟨p,n⟩, h, hw⟩
    obtain ⟨rfl, fit⟩ := (Personal.controller_iff ..).mp h
    exact ⟨n, fit, hw⟩
  · rintro ⟨n, hn, hw⟩
    exact ⟨_, (Personal.controller_iff ..).mpr ⟨rfl, hn⟩, hw⟩

theorem agreement_controls :
    agree .knows ⟨3,1⟩ none = ["vetti","veda"] ∧
    agree .knows ⟨3,1⟩ (some ⟨.asmad,3,.understood⟩) = ["vedmi","veda"] ∧
    agree .knows ⟨3,1⟩ (some ⟨.asmad,5,.spoken⟩) = ["vetti","veda"] ∧
    agree .says ⟨3,2⟩ (some ⟨.yusmad,3,.spoken⟩) = ["brūthaḥ","āhathuḥ"] ∧
    agree .says ⟨3,4⟩ (some ⟨.yusmad,3,.spoken⟩) = ["brūtha"] ∧
    agree .middle ⟨3,0⟩ none = [] := by decide +kernel

end Panini.Derivation.PerfectEndings

