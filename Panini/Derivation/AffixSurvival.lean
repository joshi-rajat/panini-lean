import Panini.Grammar.HiddenAffix
import Panini.Batch.B029
import Panini.Batch.B034
import Panini.Batch.B062
import Panini.Batch.B154
import Panini.Batch.B175
import Panini.Batch.B180
import Panini.Batch.B199
import Panini.Batch.B200

/-!
# Silent and surviving verbal affixes before the same third-person ending

A verbal restriction of 2.4.72–78. All words are third singular,
parasmaipada, kartari, without a preverb. The input fixes the lexeme,
tense and, for the exceptional presents, the particular Vedic reading.
No claim that every reading is available in a given passage. The outputs
are normalized teaching spellings in IAST with final t, without accents,
external sandhi or optional pause voicing. Internally we use SLP1.

For the ordinary present, śap has already been selected. The intensive
input requests the finite yaṅ-luk examples of 2.4.74. Failure there does
not exclude other intensives. The aorist request supplies the sic analysis
of the listed examples, except that dheṭ first goes through the competing
cli replacements of 3.1.49. We take the ā grade of these roots and the
reduced second member dh of the dheṭ caṅ branch as lexical stage inputs.
We use the augment in luṅ, excluding māṅ and Vedic deviations in luṅ.
We do not treat nominal affixes under 2.4.70–71 here.

Kāśikāvṛtti on 2.4.45, 72–78 and 3.1.49. The latter explicitly combines
caṅ with both sic branches for dheṭ.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
On the two distinct īṭ tests and on direct bhū before tiṅ see 7.3.88,
94 and 96 in the same edition
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
Only the listed Vedic present witnesses change the śap history. The
ending selector is shared with the ordinary register, with equality
checked on those inputs in present_register.
For the unaugmented intensive alternatives compare
https://sanskrit.uohyd.ac.in/cgi-bin/SKT/sktconjug?c=1&lex=MW&q=vad
https://www.transliteral.org/dictionary/लप्/word
-/

namespace Panini.Derivation.AffixSurvival

open Panini.Batch Panini.Grammar

/-- The present sample includes one ordinary thematic control. -/
inductive Present where
  | ad | han | da | dha | hu | pac
  deriving DecidableEq, Repr

def Present.root : Present → B031.Root
  | .ad => .ad
  | .han => .han
  | .da => .da
  | .dha => .dha
  | .hu => .hu
  | .pac => .pac

def Present.block : Present → B123.Block
  | .ad => ⟨[], .a, [.d]⟩
  | .han => ⟨[.h], .a, [.n]⟩
  | .da => ⟨[.d], .aa, []⟩
  | .dha => ⟨[.dh], .aa, []⟩
  | .hu => ⟨[.h], .u, []⟩
  | .pac => ⟨[.p], .a, [.c]⟩

def Present.base : Present → String
  | .ad => "ad"
  | .han => "han"
  | .da => "dA"
  | .dha => "DA"
  | .hu => "hu"
  | .pac => "pac"

inductive Request where
  | present (r : Present) (vedicWitness : Bool)
  | intensive (r : B031.IntensiveRoot)
  | aorist (r : B031.SicRoot)
  deriving DecidableEq, Repr

/-- The first three routes record overt śap, luk and ślu respectively.
The last three give sic, sic-luk and the independent caṅ branch. -/
inductive Route where
  | thematic | bare | copied | intensive | sigmatic | rootPast | cang
  deriving DecidableEq, Repr

structure Stage where
  route : Route
  base : String
  deriving DecidableEq, Repr

def Route.past : Route → Bool
  | .sigmatic | .rootPast | .cang => true
  | _ => false

def Route.history : Route → B175.History
  | .bare => .vikLuk
  | .copied | .cang => .repeated
  | .intensive => .yanLuk
  | .sigmatic => .sic
  | .rootPast | .thematic => .simple

def Route.marker : Route → String
  | .thematic | .cang => "a"
  | .sigmatic => "s"
  | _ => ""

/-- Third singular t(i). The secondary ending has lost i before we
consult the test for a single consonant. -/
def ending (past : Bool) : B175.Affix :=
  let xs := if past then B062.secondary .para .prathama .sg else B062.raw .para .prathama .sg
  { B175.ti with rest := if xs = [.t] then [] else ['i'] }

def Stage.endings (s : Stage) : List B175.Affix :=
  B175.endings (s.base ++ s.route.marker).toList s.route.history .ordinary .usual
    (ending s.route.past)

/-- The direct guṇa test is needed on juhu and bhū. All other vowel
and root alternants have already been supplied at the indicated stage. -/
def Stage.left (s : Stage) : List (List Char) :=
  match s.route with
  | .copied | .rootPast => B175.grade s.base.toList s.route.history (ending s.route.past)
  | _ => [(s.base ++ s.route.marker).toList]

/-- In this inventory the dental d of ad or vāvad either meets t
immediately or stays voiced before ī. -/
def join (xs : List Char) (e : B175.Affix) : List Char :=
  let before := match xs.reverse with
    | 'd' :: rest =>
      let next : Panini.Sound := if e.first = 't' then .t else .i
      rest.reverse ++ [B175.code (B200.before .dental true false next)]
    | _ => xs
  before ++ e.text

/-- At the onset of chā the short augment triggers tuk, then ścutva.
Other augmented roots in this inventory have no such contact. -/
def initial : List Char → List Char
  | 'a' :: 'C' :: rest =>
    if B126.beforeCh .internal (.p .a) = [[.p .a, .p .t]] then
      let p := B199.contact .internal .dental (.stop .first) .palatal (.stop .second)
      'a' :: B175.code p.1 :: B175.code p.2 :: rest
    else 'a' :: 'C' :: rest
  | xs => xs

def augment (past : Bool) : List Char → List Char
  | [] => []
  | c :: cs =>
    if past then initial (B154.augment .ordinary false .lun c cs).1 else c :: cs

def iast (xs : List Char) : String :=
  String.join <| xs.map fun
    | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'D' => "dh"
    | 'B' => "bh" | 'G' => "gh" | 'C' => "ch" | 'S' => "ś" | 'T' => "th"
    | c => String.singleton c

structure Result where
  route : Route
  longI : Bool
  word : String
  deriving DecidableEq, Repr

/-- The Boolean records long īṭ on the personal ending. -/
def finish (s : Stage) : List Result :=
  s.endings.flatMap fun e => s.left.map fun xs =>
    ⟨s.route, e.first == 'I', iast (augment s.route.past (join xs e))⟩

-- coverage: 3.4.100 | ending_test | The ordinary third singular secondary t has one sound, primary ti two.
-- coverage: 7.3.94 | ending_test | The finite yaṅ-luk route admits both īṭ and the original pit ti.
-- coverage: 7.3.96 | ending_test | Among these histories only overt sic requires īṭ on secondary t, outside the separate as rule.
-- connects: Panini.Batch.B062 | Panini.Batch.B175 | ending_test | The ending left by i deletion and the independent affix history jointly select the īṭ choices.
theorem ending_test (s : Stage) (hne : (s.base ++ s.route.marker) ≠ "as")
    (hbru : (s.base ++ s.route.marker) ≠ "brU")
    (hopt : (s.base ++ s.route.marker).toList ∉ ["tu".toList, "ru".toList, "stu".toList])
    (hweak : s.route.past = true →
      (s.base ++ s.route.marker).toList ∉ "ad".toList :: B175.rudadi) :
    s.endings = match s.route with
      | .intensive => [B175.ti.prepend 'I', B175.ti]
      | .sigmatic => [B175.tEnd.prepend 'I']
      | r => [ending r.past] := by
  have h1 : (s.base ++ s.route.marker).toList ≠ "as".toList :=
    fun h => hne (congrArg String.mk h)
  have h2 : (s.base ++ s.route.marker).toList ≠ "brU".toList :=
    fun h => hbru (congrArg String.mk h)
  unfold Stage.endings
  have ep : ending false = B175.ti := rfl
  have es : ending true = B175.tEnd := rfl
  generalize (s.base ++ s.route.marker).toList = xs at *
  cases hr : s.route <;>
    simp [hr, B175.endings, B175.optionalRoots, Route.history, Route.past, h1, h2,
      ep, es, B175.Affix.hal, B175.ti, B175.consonants, B175.tEnd, hopt] at hweak ⊢
  all_goals simp_all [B175.Affix.prepend, B175.Affix.text]


/-! ## Constructing the inputs to the shared ending test -/

/-- The two dental roots supply their original onset to deaspiration.
For hu, take the standard palatal j of the reduplicant as given. -/
def dentalCopy (aspirated : Bool) : String :=
  let c := B175.code (B200.onset true .dental true aspirated)
  (B180.reduced (String.singleton c) .aa).text

def copyText (b : B123.Block) : Option String :=
  match b.onset, b.vowel with
  | [.d], .aa => some (dentalCopy false)
  | [.dh], .aa => some (dentalCopy true)
  | [.h], .u => some (B180.reduced "j" .u).text
  | _, _ => none

def presentStage (r : Present) (witness : Bool) : Option Stage := do
  let x ← if witness then HiddenAffix.witness r.root else HiddenAffix.ordinary r.root
  match HiddenAffix.copying x (.root 0 (.one r.block)) with
  | .copied pair => return ⟨.copied, (← copyText pair.first) ++ r.base⟩
  | .root .. => return ⟨if x.surface.isEmpty then .bare else .thematic, r.base⟩
  | .nonverbal _ => none

/-- Vowel length in the copy and the following optional ī on ti are
separate operations. The aṇ control in B031 never licenses this route. -/
def intensiveStage (r : B031.IntensiveRoot) : Option Stage := do
  guard (B031.yangLuk r .finite == some .luk)
  let (start, v, rest) := match r with
    | .lap => ("l", B180.Vowel.a, "ap")
    | .vad => ("v", B180.Vowel.a, "ad")
    | .lu => ("l", B180.Vowel.uu, "U")
    | .pu => ("p", B180.Vowel.uu, "U")
  let copy := B180.intensiveCopy .yangLuk .none (B180.reduced start v)
  let left := String.mk (copy.text.toList.map (fun c => if c = 'ā' then 'A' else c))
  return ⟨.intensive, left ++ start ++ rest⟩

/-- Only the roots of 77–78 and the two homonym controls. The motion
root gets its actual luṅ substitute before the deletion decision. -/
def pastBase : B031.SicRoot → List String
  | .gaFromI =>
    (B029.bases B029.prose (.inRoot .motion) (.lun .parasmai)).map
      (fun x => String.mk (x.toList.map (fun c => if c = 'ā' then 'A' else c)))
  | .gaSing => ["gA"]
  | .stha => ["sTA"]
  | .da => ["dA"]
  | .dha | .dhet => ["DA"]
  | .paDrink | .paProtect => ["pA"]
  | .bhu => ["BU"]
  | .ghra => ["GrA"]
  | .sha => ["SA"]
  | .cha => ["CA"]
  | .sa => ["sA"]
  | _ => []

def substitutes (r : B031.SicRoot) : List B034.Substitute :=
  if r = .dhet then
    (B034.derive .dhet .ordinary .lung .tip).map B034.Frame.infixSlot
  else [.sic]

def applyChoice (r : B031.SicRoot) (base : String) : B034.Substitute → List Stage
  | .sic =>
    (B031.sic r ⟨.parasmai, .third, .sg⟩).filterMap fun
      | .keep => some ⟨.sigmatic, base⟩
      | .luk => some ⟨.rootPast, base⟩
      | _ => none
  | .cang =>
    if r = .dhet then [⟨.cang, dentalCopy true ++ "D"⟩] else []
  | _ => []

def stages : Request → List Stage
  | .present r v => (presentStage r v).toList
  | .intensive r => (intensiveStage r).toList
  | .aorist r => (pastBase r).flatMap fun b =>
      (substitutes r).flatMap (applyChoice r b)

def derive (q : Request) : List Result := (stages q).flatMap finish

def forms (q : Request) : List String := (derive q).map Result.word

/-- Only prescribed routes can contribute, and the two possible sources
of a long ī on the ending remain distinguishable. -/
theorem trace_iff (q : Request) (r : Route) (i : Bool) (word : String) :
    ⟨r, i, word⟩ ∈ derive q ↔
      ∃ s ∈ stages q, s.route = r ∧ ∃ e ∈ s.endings, (e.first == 'I') = i ∧
        ∃ xs ∈ s.left, iast (augment r.past (join xs e)) = word := by
  simp only [derive, finish, List.mem_flatMap, List.mem_map, Result.mk.injEq]
  constructor
  · rintro ⟨s, hs, e, he, xs, hx, rfl, rfl, rfl⟩
    exact ⟨s, hs, rfl, e, he, rfl, xs, hx, rfl⟩
  · rintro ⟨s, hs, rfl, e, he, rfl, xs, hx, rfl⟩
    exact ⟨s, hs, e, he, xs, hx, rfl, rfl, rfl⟩


/-! ## Exhaustiveness of the ending test on the selected domain -/

private def Eligible (s : Stage) : Prop :=
  let p := s.base ++ s.route.marker
  p ≠ "as" ∧ p ≠ "brU" ∧ p.toList ∉ ["tu".toList, "ru".toList, "stu".toList] ∧
    (s.route.past = true → p.toList ∉ "ad".toList :: B175.rudadi)

private instance (s : Stage) : Decidable (Eligible s) := by unfold Eligible; infer_instance

private theorem eligible (q : Request) : ∀ s ∈ stages q, Eligible s := by
  cases q with
  | present r v => cases r <;> cases v <;> decide +kernel
  | intensive r => cases r <;> decide +kernel
  | aorist r => cases r <;> decide +kernel

def Route.choices : Route → List Bool
  | .intensive => [true, false]
  | .sigmatic => [true]
  | _ => [false]

def Result.key (x : Result) : Route × Bool := (x.route, x.longI)

def Route.keys (r : Route) : List (Route × Bool) := r.choices.map (r, ·)

private theorem unique_left (q : Request) : ∀ s ∈ stages q, s.left.length = 1 := by
  cases q with
  | present r v => cases r <;> cases v <;> decide +kernel
  | intensive r => cases r <;> decide +kernel
  | aorist r => cases r <;> decide +kernel

-- connects: Panini.Batch.B175 | Panini.Grammar.HiddenAffix | stage_keys | The generated present stages and the two other constructions meet the exclusions of the shared īṭ test.
theorem stage_keys (q : Request) (s : Stage) (hs : s ∈ stages q) :
    (finish s).map Result.key = s.route.keys := by
  obtain ⟨ha, hb, hc, hd⟩ := eligible q s hs
  obtain ⟨xs, hx⟩ := List.length_eq_one_iff.mp (unique_left q s hs)
  rw [finish, ending_test s ha hb hc hd, hx]
  cases s.route <;> rfl

/-- The order used by the upstream selectors. The five optional roots
include one special case which offers another cli substitute first. -/
def predicted : Request → List Route
  | .present r false =>
    match r with
    | .ad | .han => [.bare]
    | .hu | .da | .dha => [.copied]
    | .pac => [.thematic]
  | .present r true =>
    match r with
    | .han => [.thematic]
    | .da | .dha => [.bare]
    | _ => []
  | .intensive .lap | .intensive .vad => [.intensive]
  | .intensive _ => []
  | .aorist r =>
    match r with
    | .gaFromI | .stha | .da | .dha | .paDrink | .bhu => [.rootPast]
    | .gaSing | .paProtect => [.sigmatic]
    | .dhet => [.cang, .sigmatic, .rootPast]
    | .ghra | .sha | .cha | .sa => [.sigmatic, .rootPast]
    | _ => []

-- coverage: 2.4.72 | selection | Ad and han lose śap in the ordinary third singular present.
-- coverage: 2.4.73 | selection | Han restores śap in the cited Vedic reading.
-- coverage: 2.4.74 | selection | The finite yaṅ-luk sample admits lap and vad only.
-- coverage: 2.4.75 | selection | Dā, dhā and hu lose śap by ślu and actually enter the copying route.
-- coverage: 2.4.76 | selection | Dā and dhā instead have a silent noncopying marker in the two Vedic readings.
-- coverage: 2.4.77 | selection | Six selected roots have obligatory sic-luk, keeping singing and protecting distinct from going and drinking.
-- coverage: 2.4.78 | selection | Five roots retain and delete sic in alternative branches, including the exception dheṭ.
-- connects: Panini.Batch.B031 | Panini.Batch.B034 | selection | Combine the caṅ and sic decision with the separate loss test for just the sic route.
theorem selection (q : Request) : (stages q).map Stage.route = predicted q := by
  cases q with
  | present r v => cases r <;> cases v <;> rfl
  | intensive r => cases r <;> rfl
  | aorist r => cases r <;> rfl

-- connects: Panini.Batch.B031 | Panini.Batch.B175 | branch_order | Each selected marker outcome produces exactly the indicated ending alternatives and no spurious combinations.
theorem branch_order (q : Request) :
    (derive q).map Result.key = (predicted q).flatMap Route.keys := by
  rw [← selection, derive, List.map_flatMap, List.flatMap_map]
  have h := stage_keys q
  generalize stages q = xs at *
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.flatMap_cons, Function.comp_apply, h y List.mem_cons_self]
    exact congrArg (_ ++ ·) (ih (fun s hs => h s (List.mem_cons_of_mem _ hs)))

def Realized (q : Request) (r : Route) (i : Bool) : Prop := ∃ w, ⟨r, i, w⟩ ∈ derive q

theorem realized_iff (q : Request) (r : Route) (i : Bool) :
    Realized q r i ↔ r ∈ predicted q ∧ i ∈ r.choices := by
  have h : Realized q r i ↔ (r, i) ∈ (derive q).map Result.key := by
    rw [List.mem_map]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨⟨r, i, w⟩, hw, rfl⟩
    · rintro ⟨⟨s, j, w⟩, hw, eq⟩
      cases eq
      exact ⟨w, hw⟩
  rw [h, branch_order]
  simp [Route.keys]

-- coverage: 7.3.94 | same_route_option | Exactly the two finite intensives can vary īṭ while keeping the affix history fixed.
-- connects: Panini.Batch.B031 | Panini.Batch.B175 | same_route_option | Separate optional īṭ in yaṅ-luk from the dependency of īṭ on optional sic deletion.
theorem same_route_option (q : Request) (r : Route) :
    Realized q r true ∧ Realized q r false ↔
      r = .intensive ∧ (q = .intensive .lap ∨ q = .intensive .vad) := by
  rw [realized_iff, realized_iff]
  cases r <;> simp [Route.choices]
  cases q with
  | present r v => cases r <;> cases v <;> decide
  | intensive r => cases r <;> decide
  | aorist r => cases r <;> decide

-- coverage: 2.4.78 | sic_option | The two sic histories generate opposite īṭ values exactly for the five optional roots.
theorem sic_option (r : B031.SicRoot) :
    Realized (.aorist r) .sigmatic true ∧ Realized (.aorist r) .rootPast false ↔
      r = .ghra ∨ r = .dhet ∨ r = .sha ∨ r = .cha ∨ r = .sa := by
  rw [realized_iff, realized_iff]
  cases r <;> decide


/-! ## Checking spellings and recovering an input -/

/-- Independent test data. The generator never consults this list. -/
def expected : Request → List String
  | .present .ad false => ["atti"]
  | .present .han false => ["hanti"]
  | .present .han true => ["hanati"]
  | .present .da false => ["dadāti"]
  | .present .da true => ["dāti"]
  | .present .dha false => ["dadhāti"]
  | .present .dha true => ["dhāti"]
  | .present .hu false => ["juhoti"]
  | .present .pac false => ["pacati"]
  | .intensive .lap => ["lālapīti", "lālapti"]
  | .intensive .vad => ["vāvadīti", "vāvatti"]
  | .aorist .gaFromI => ["agāt"]
  | .aorist .gaSing => ["agāsīt"]
  | .aorist .stha => ["asthāt"]
  | .aorist .da => ["adāt"]
  | .aorist .dha => ["adhāt"]
  | .aorist .dhet => ["adadhat", "adhāsīt", "adhāt"]
  | .aorist .paDrink => ["apāt"]
  | .aorist .paProtect => ["apāsīt"]
  | .aorist .bhu => ["abhūt"]
  | .aorist .ghra => ["aghrāsīt", "aghrāt"]
  | .aorist .sha => ["aśāsīt", "aśāt"]
  | .aorist .cha => ["acchāsīt", "acchāt"]
  | .aorist .sa => ["asāsīt", "asāt"]
  | _ => []

-- coverage: 2.4.45 | spellings | Luṅ of iṇ produces agāt, distinguished from the singing root agāsīt despite identical gā at the sic decision.
-- coverage: 6.1.10 | spellings | Ślu triggers an actual reduplicant in dadāti, dadhāti and juhoti, with bare Vedic controls dāti and dhāti.
-- coverage: 6.1.73 | spellings | The short augment before chā requires tuk on both sic branches.
-- coverage: 6.4.71 | spellings | All modeled ordinary aorists use the short initial augment on a consonant-initial body.
-- coverage: 7.3.88 | spellings | Abhūt retains long ū when t directly follows bhū after sic-luk.
-- coverage: 7.4.83 | spellings | The unaugmented a nucleus in the intensive copy lengthens in both lap and vad.
-- coverage: 8.4.40 | spellings | Dental t from tuk assimilates to the following palatal in acchāt and acchāsīt.
-- coverage: 8.4.54 | spellings | The copy of dhā has initial d in dadhāti.
-- coverage: 8.4.55 | spellings | The final d of ad and vāvad devoices before t, while vāvad keeps d before ī.
-- connects: Panini.Batch.B029 | Panini.Batch.B031 | spellings | The gā substitute of iṇ has its own sic history and word despite the homophonous singing root.
-- connects: Panini.Batch.B123 | Panini.Batch.B200 | spellings | The copied member of dhā supplies the aspirated dental whose deaspiration yields the first d of dadhāti.
-- connects: Panini.Batch.B126 | Panini.Batch.B199 | spellings | A dental inserted before ch changes its place of articulation in both words from chā.
-- connects: Panini.Batch.B175 | Panini.Batch.B200 | spellings | In the finite yaṅ-luk of vad, īṭ blocks contact of d with t on exactly one branch.
-- connects: Panini.Batch.B180 | Panini.Batch.B175 | spellings | Both intensive variants preserve the lengthened copy while only one has īṭ.
theorem spellings (q : Request) : forms q = expected q := by
  cases q with
  | present r v => cases r <;> cases v <;> decide +kernel
  | intensive r => cases r <;> decide +kernel
  | aorist r => cases r <;> decide +kernel

-- coverage: 3.1.49 | three_dhet | The independent caṅ alternative of dheṭ contributes adadhat alongside both sic outcomes.
-- coverage: 2.4.78 | three_dhet | The dheṭ overlap with 77 produces both adhāsīt and adhāt without a fourth caṅ combination.
-- connects: Panini.Batch.B034 | Panini.Batch.B031 | three_dhet | Only one of the two cli replacements is subject to the two-way luk decision.
theorem three_dhet :
    B031.rule77 .dhet = true ∧ B031.rule78 .dhet = true ∧
    substitutes .dhet = [.cang, .sic] ∧
    derive (.aorist .dhet) =
      [⟨.cang, false, "adadhat"⟩, ⟨.sigmatic, true, "adhāsīt"⟩, ⟨.rootPast, false, "adhāt"⟩] := by
  decide +kernel

theorem no_duplicates (q : Request) : (forms q).Nodup := by
  rw [spellings]
  cases q with
  | present r v => cases r <;> cases v <;> decide
  | intensive r => cases r <;> decide
  | aorist r => cases r <;> decide

def inventory : List Request :=
  ([Present.ad, .han, .da, .dha, .hu, .pac].flatMap fun r =>
    [Request.present r false, .present r true]) ++
  [B031.IntensiveRoot.lu, .pu, .lap, .vad].map Request.intensive ++
  [B031.SicRoot.gaFromI, .gaSing, .stha, .da, .dha, .dhet, .paDrink, .paProtect, .bhu,
    .ghra, .sha, .cha, .sa, .tan, .san, .pac].map Request.aorist

theorem complete (q : Request) : q ∈ inventory := by
  cases q with
  | present r v => cases r <;> cases v <;> decide
  | intensive r => cases r <;> decide
  | aorist r => cases r <;> decide

def analyze (w : String) : List Request :=
  inventory.filter fun q => (forms q).contains w

theorem analyze_iff (q : Request) (w : String) : q ∈ analyze w ↔ w ∈ forms q := by
  simp [analyze, complete]

private theorem collisions :
    ∀ q ∈ inventory, ∀ w ∈ expected q,
      (inventory.filter fun p => (expected p).contains w) =
        if w = "adhāt" then [.aorist .dha, .aorist .dhet] else [q] := by
  decide +kernel

/-- Exact inversion with no prior information about construction or
lexeme. Distinct roots can converge under deleting sic, even though
their alternative sets are unequal. -/
theorem inverse (q : Request) {w : String} (hw : w ∈ forms q) :
    analyze w = if w = "adhāt" then [.aorist .dha, .aorist .dhet] else [q] := by
  simp only [analyze, spellings] at hw ⊢
  exact collisions q (complete q) w hw


/-- The Vedic present witnesses change the presence of the thematic
vowel or the copy. Their ti presents no extra Vedic īṭ alternative. -/
-- connects: Panini.Batch.B031 | Panini.Batch.B175 | present_register | Each Vedic marker decision leads to the same ti under either register's ending selector.
theorem present_register (r : Present) :
    ∀ s ∈ stages (.present r true),
      s.endings = B175.endings (s.base ++ s.route.marker).toList s.route.history .vedic .usual
        B175.ti ∧ s.endings = [B175.ti] := by
  cases r <;> decide +kernel

/-- Even when the intermediate root is given and all other features
are fixed, replacing lexical identity by this root spelling fails. -/
theorem homonyms :
    pastBase .gaFromI = pastBase .gaSing ∧
    pastBase .paDrink = pastBase .paProtect ∧
    (∀ w ∈ forms (.aorist .gaFromI), w ∉ forms (.aorist .gaSing)) ∧
    (∀ w ∈ forms (.aorist .paDrink), w ∉ forms (.aorist .paProtect)) ∧
    ¬ ∃ f : List String → List String, ∀ r, f (pastBase r) = forms (.aorist r) := by
  refine ⟨rfl, rfl, by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨f, hf⟩
  have impossible : forms (.aorist .gaFromI) = forms (.aorist .gaSing) :=
    (hf .gaFromI).symm.trans (hf .gaSing)
  rw [spellings, spellings] at impossible
  exact (by decide : expected (.aorist .gaFromI) ≠ expected (.aorist .gaSing)) impossible

theorem common_word {p q : Request} (h : p ≠ q) (w : String) :
    (w ∈ forms p ∧ w ∈ forms q) ↔
      w = "adhāt" ∧
        ((p = .aorist .dha ∧ q = .aorist .dhet) ∨
         (p = .aorist .dhet ∧ q = .aorist .dha)) := by
  constructor
  · rintro ⟨hp, hq⟩
    rw [← analyze_iff, inverse p hp] at hq
    split at hq
    · rename_i hw
      refine ⟨hw, ?_⟩
      have hh := (analyze_iff p w).mpr hp
      rw [inverse p hp, if_pos hw] at hh
      simp at hh hq
      rcases hh with rfl | rfl <;> rcases hq with rfl | rfl <;> first | contradiction | simp
    · exact False.elim (h (List.mem_singleton.mp hq).symm)
  · rintro ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> rw [spellings, spellings] <;> decide

end Panini.Derivation.AffixSurvival
