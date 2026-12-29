import Panini.Batch.B034
import Panini.Batch.B044
import Panini.Batch.B045
import Panini.Batch.B055
import Panini.Batch.B056
import Panini.Batch.B057
import Panini.Batch.B061
import Panini.Batch.B062
import Panini.Batch.B063
import Panini.Grammar.Perfect

/-!
# Which third-person forms of bhid does the context license?

We fix ordinary, unprefixed agentive parasmaipada bhid 'split' and accept
the three grammatical numbers. A complete discourse analysis is external.
Narration uses a closed uncertainty interval, directness of knowledge
and one of B045's particle or question patterns. The other constructions
are separate readings, not additional modifiers of a narrative. For an
immediate reply and a same-day near past the caller supplies the temporal
judgment. For a request the word list starts at the candidate prohibitive
particle. Words are already disambiguated. The blessing input represents
a clause with one identified goal. No Vedic uses or future constructions.

Every result identifies its stage. Liṭ produces the isolated word computed
by Grammar.Perfect. Laṭ and laṅ produce B061 ending records. Loṭ and liṅ
retain B062's intermediate layers. The liṅ record also gives the result
of the later jhi test. In luṅ we report the replacement of cli and the
decision whether to replace jhi by jus. An original slot means only that
this specific replacement did not occur. The aṅ branch has neither sic
nor an abhyasta or vid condition. We assume overt sic on the sic branch.
No final conjugated words are asserted outside the perfect.

Sources for the intersections of the imported rules
* Kāśikā on 3.2.110–122 and 3.3.131, 161–166, 173, 175–176
  https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/द्वितीयः_पादः
  https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/तृतीयः_पादः
* Kāśikā and Nyāsa on the two bhid aorists and jhi following sic
  https://ashtadhyayi.com/sutraani/3.1.57
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.109.htm
* Bālamanoramā on the competing moods and the prohibitive
  https://ashtadhyayi.com/balamanorama/64
* The perfect paradigm is documented in Panini.Grammar.Perfect.
-/

namespace Panini.Derivation.Tense

open Panini.Batch
open Panini.Grammar
open Panini.Batch.B063 (Count)

inductive Selection where
  | lung | lang | lit | lat | lot
  | ling (sense : B062.Sense)
  deriving DecidableEq, Repr

inductive Context where
  | story (t : B044.Window) (indirect : Bool) (style : B045.Narrative)
  | reply (question answers : Bool) (particle : B045.Particle)
  | recent (close : Bool)
  | request (words : List B057.Word)
  | blessing (wanted attained : List Nat) (goal : Nat)

/-- Awareness refines the earlier-past decision only. The two-tense
baseline cannot itself return liṭ. -/
def past (t : B044.Window) (indirect : Bool) : Option B045.Past :=
  match B044.ordinary t with
  | some .lung => some .general
  | some .lang => some (if indirect then .indirectEarlier else .directEarlier)
  | _ => none

-- connects: Panini.Batch.B044 | Panini.Batch.B045 | past_exact | Earlier narration requires every possible event time to precede today before directness can matter.
-- coverage: 3.2.110 | past_exact | A wholly past interval admitting a tick today uses the general past.
-- coverage: 3.2.111 | past_exact | Laṅ supplies the default for the wholly earlier interval before the indirect distinction.
theorem past_exact (t : B044.Window) (indirect : Bool) :
    past t indirect =
      if t.last < t.today then some (if indirect then .indirectEarlier else .directEarlier)
      else if t.last < 0 then some .general else none := by
  by_cases h : t.last < t.today
  · rw [past, (B044.imperfect_iff t).mpr ((B044.before_iff ..).mpr h), if_pos h]
  rw [if_neg h]
  by_cases h0 : t.last < 0
  · have hl : B044.ordinary t = some .lung := by
      simp [B044.aorist_iff, B044.before_iff, h, h0]
    rw [past, hl, if_pos h0]
  · have hn : B044.ordinary t = none := by
      have any (k : B044.Lakara) : (if t.last < 0 then some k else none) = none := if_neg h0
      exact any _
    rw [past, hn, if_neg h0]

def fromPast : B045.Lakara → Option Selection
  | .lung => some .lung | .lang => some .lang
  | .lit => some .lit | .lat => some .lat | .lrt => none

def fromNear : B055.Lakara → Option Selection
  | .luN => some .lung | .laT => some .lat | _ => none

def finite : B057.Affix → Option B057.Lakara
  | .finite l => some l | _ => none

def fromMood (sense : B062.Sense) : B057.Lakara → Option Selection
  | .ling => some (.ling sense) | .lot => some .lot
  | .lung => some .lung | .lang => some .lang | _ => none

def request (ws : List B057.Word) : List Selection :=
  let initial := (B057.directives .request false ws).filterMap finite
  (B057.prohibit ws initial).filterMap (fromMood .potential)

def select : Context → List Selection
  | .story t indirect style =>
    (past t indirect).toList.flatMap fun period => (B045.narrate period style).filterMap fromPast
  | .reply q a w => (B045.reply q a w).filterMap fromPast
  | .recent close => (B055.near .past close).filterMap fromNear
  | .request ws => request ws
  | .blessing wanted attained g =>
    ((B057.benediction wanted attained g .clause).filterMap finite).filterMap
      (fromMood .benediction)

def slot (n : Count) : B063.Slot := ⟨.parasmai, .third, n⟩

def ending34 : Count → B034.Ending
  | .sg => .tip | .du => .tas | .pl => .jhi

def number62 : Count → B062.Number
  | .sg => .sg | .du => .du | .pl => .pl

def aoristEnd (n : Count) (infixSlot : B034.Substitute) : B063.Ending :=
  if infixSlot = .sic then B063.substitute .others (.lung "bhid" .audible) (slot n)
  else .original (slot n)

def lingEnd (n : Count) (s : B062.Sense) : B063.Ending :=
  let reading := match s with
    | .potential => B063.Sense.injunction | .benediction => .blessing
  B063.substitute .others (.ling reading) (slot n)

inductive Outcome where
  | aorist (frame : B034.Frame B034.Substitute) (jhiDecision : B063.Ending)
  | imperfect (ending : B061.Ending)
  | perfect (word : String)
  | present (ending : B061.Ending)
  | imperative (ending : B062.Imperative)
  | optative (ending : B062.Optative) (jhiDecision : B063.Ending)
  deriving DecidableEq, Repr

def realize (n : Count) : Selection → List Outcome
  | .lung =>
    (B034.derive .bhid .ordinary .lung (ending34 n)).map fun f =>
      .aorist f (aoristEnd n f.infixSlot)
  | .lang =>
    (B061.forms (.ordinary "bhid") .lang .parasmai (Perfect.slot n)).map
      fun pair => .imperfect pair.2
  | .lit => (Perfect.forms .bhid n).map .perfect
  | .lat =>
    (B061.forms (.ordinary "bhid") .lat .parasmai (Perfect.slot n)).map
      fun pair => .present pair.2
  | .lot => [.imperative (B062.imperative .ordinary .para .prathama (number62 n))]
  | .ling s => [.optative (B062.ling s .para .prathama (number62 n)) (lingEnd n s)]

def derive (c : Context) (n : Count) : List Outcome := (select c).flatMap (realize n)

/-! ## Recovering the choice and number

The decoder sees only the result. It looks for every matching number,
so ambiguity would give a list of length at least two. The liṅ sense
is recovered from the marker on the whole affix.
-/

def kind : Outcome → Selection
  | .aorist .. => .lung
  | .imperfect _ => .lang
  | .perfect _ => .lit
  | .present _ => .lat
  | .imperative _ => .lot
  | .optative e _ => .ling (if e.affixMark = some .k then .benediction else .potential)

def numbers (x : Outcome) : List Count :=
  [Count.sg, .du, .pl].filter fun n => decide (x ∈ realize n (kind x))

-- connects: Panini.Grammar.Perfect | Panini.Batch.B061 | recover | The isolated perfect and the other ending records retain their own grammatical numbers.
-- connects: Panini.Batch.B062 | Panini.Batch.B063 | recover | The two liṅ readings are distinguished by the affix marker across all three third-person positions.
theorem recover (n : Count) (l : Selection) :
    ∀ x ∈ realize n l, kind x = l ∧ numbers x = [n] := by
  cases l with
  | ling s => cases s <;> cases n <;> decide
  | _ => cases n <;> decide

/-- Complete inverse test, also rejecting manufactured records whose
combination of ending, infix, marker or spelling is never generated. -/
theorem derive_iff (c : Context) (n : Count) (x : Outcome) :
    x ∈ derive c n ↔ kind x ∈ select c ∧ numbers x = [n] := by
  rw [derive, List.mem_flatMap]
  constructor
  · rintro ⟨l, hl, hx⟩
    obtain ⟨he, hn⟩ := recover _ _ _ hx
    exact ⟨he.symm ▸ hl, hn⟩
  · rintro ⟨hl, hn⟩
    have mem : n ∈ numbers x := hn.symm ▸ List.mem_cons_self
    exact ⟨_, hl, of_decide_eq_true (List.mem_filter.mp mem).2⟩

theorem local_size (n : Count) (l : Selection) :
    (realize n l).Nodup ∧ (realize n l).length = (if l = .lung then 2 else 1) := by
  cases l with
  | ling s => cases s <;> cases n <;> decide
  | _ => cases n <;> decide

-- connects: Panini.Batch.B034 | Panini.Grammar.Perfect | branch_count | The two bhid aorists add exactly one branch per luṅ choice while each perfect and each other selection contributes one.
theorem branch_count (c : Context) (n : Count) :
    (derive c n).length = (select c).length + (select c).count .lung := by
  unfold derive
  generalize select c = ls
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.flatMap_cons, List.length_append, (local_size n l).2, ih,
      List.length_cons, List.count_cons]
    by_cases he : l = .lung <;> simp [he] <;> omega

-- connects: Panini.Batch.B034 | Panini.Batch.B063 | aorist_exact | Only the overt sic route can feed the jhi to jus test on these two bhid aorists.
-- coverage: 3.1.43 | aorist_exact | A third-person bhid luṅ places cli between this root and the matching tiṅ.
-- coverage: 3.1.44 | aorist_exact | The sic default is preserved beside optional aṅ.
-- coverage: 3.1.57 | aorist_exact | The three parasmaipada positions of bhid each have both aṅ and sic.
-- coverage: 3.4.109 | aorist_exact | Only plural jhi after the audible sic of this luṅ fragment receives jus.
theorem aorist_exact (n : Count) :
    realize n .lung =
      [.aorist ⟨.bhid, .ang, ending34 n⟩ (.original (slot n)),
       .aorist ⟨.bhid, .sic, ending34 n⟩ (if n = .pl then .jus else .original (slot n))] := by
  cases n <;> rfl

theorem no_crossed_aorist (c : Context) (n : Count) :
    .aorist ⟨.bhid, .ang, ending34 n⟩ .jus ∉ derive c n ∧
    (.aorist ⟨.bhid, .sic, ending34 n⟩ .jus ∈ derive c n ↔
      .lung ∈ select c ∧ n = .pl) := by
  have h (a : B034.Substitute) :
      .aorist ⟨.bhid, a, ending34 n⟩ .jus ∈ derive c n ↔
        .lung ∈ select c ∧ .aorist ⟨.bhid, a, ending34 n⟩ .jus ∈ realize n .lung := by
    constructor
    · intro hx
      obtain ⟨l, hl, hr⟩ := List.mem_flatMap.mp hx
      have he : Selection.lung = l := (recover _ _ _ hr).1
      subst l
      exact ⟨hl, hr⟩
    · exact fun ⟨hl, hr⟩ => List.mem_flatMap.mpr ⟨.lung, hl, hr⟩
  rw [h, h, aorist_exact]
  cases n <;> simp [slot]

/-! ## Narration and the perfect -/

def earlier (indirect : Bool) (style : B045.Narrative) : List Selection :=
  (B045.narrate (if indirect then .indirectEarlier else .directEarlier) style).filterMap fromPast

def hasSma : B045.Narrative → Bool
  | .temporal _ sma => sma
  | _ => false

def pairsPast : B045.Narrative → Bool
  | .marked _ => true
  | .plain question recent => question && recent
  | _ => false

theorem story_eq (t : B044.Window) (i : Bool) (style : B045.Narrative) :
    select (.story t i style) =
      if t.last < t.today then earlier i style
      else if t.last < 0 then [.lung] else [] := by
  rw [select, past_exact]
  split
  · simp [earlier]
  · split <;> rfl

/-- None of the finite alternatives in the narration selector is lost
when transferring the recensions' distinct lakāra types. -/
theorem transfer_narrative (period : B045.Past) (style : B045.Narrative) :
    let ls := B045.narrate period style
    (ls.filterMap fromPast).length = ls.length ∧ (ls.filterMap fromPast).Nodup := by
  cases style with
  | plain q r | temporal q r => cases period <;> cases q <;> cases r <;> decide
  | marked w => cases period <;> cases w <;> decide

private theorem earlier_facts (i : Bool) (style : B045.Narrative) :
    (.lit ∈ earlier i style ↔ i = true ∧ hasSma style = false) ∧
    (earlier i style = [.lang, .lit] ↔ i = true ∧ pairsPast style = true) ∧
    ((earlier i style).length + (earlier i style).count .lung = 4 ↔
      style = .temporal true false) := by
  cases style with
  | plain q r | temporal q r => cases i <;> cases q <;> cases r <;> decide
  | marked w => cases i <;> cases w <;> decide

-- connects: Panini.Batch.B044 | Panini.Grammar.Perfect | perfect_iff | A possible tick today defeats the perfect even when awareness is indirect.
-- connects: Panini.Batch.B045 | Panini.Grammar.Perfect | perfect_iff | The generated isolated word survives only on the indirect earlier branch without sma.
-- coverage: 3.2.115 | perfect_iff | Indirect earlier narration feeds all three perfect slots of active bhid.
-- coverage: 3.2.118 | perfect_iff | Sma displaces the indirect perfect even when purā is present.
theorem perfect_iff (t : B044.Window) (i : Bool) (style : B045.Narrative)
    (n : Count) (w : String) :
    .perfect w ∈ derive (.story t i style) n ↔
      B044.before t t.today ∧ i = true ∧ hasSma style = false ∧
        w ∈ Perfect.forms .bhid n := by
  have key : .perfect w ∈ derive (.story t i style) n ↔
      .lit ∈ select (.story t i style) ∧ w ∈ Perfect.forms .bhid n := by
    rw [derive, List.mem_flatMap]
    constructor
    · rintro ⟨l, hl, hx⟩
      have he : Selection.lit = l := (recover _ _ _ hx).1
      subst l
      exact ⟨hl, by simpa [realize] using hx⟩
    · exact fun ⟨hl, hw⟩ => ⟨.lit, hl, by simpa [realize] using hw⟩
  rw [key, story_eq, B044.before_iff]
  split
  · simp [(earlier_facts i style).1, and_assoc, *]
  · split <;> simp [*]

-- connects: Panini.Batch.B044 | Panini.Batch.B045 | imperfect_and_perfect | The earlier interval and indirect awareness interact with two kinds of narrative trigger.
-- coverage: 3.2.116 | imperfect_and_perfect | Ha or śaśvat adds the imperfect to the indirect perfect.
-- coverage: 3.2.117 | imperfect_and_perfect | An unmarked question needs the recency qualification for the same pair.
theorem imperfect_and_perfect (t : B044.Window) (i : Bool) (style : B045.Narrative) :
    select (.story t i style) = [.lang, .lit] ↔
      B044.before t t.today ∧ i = true ∧ pairsPast style = true := by
  rw [story_eq, B044.before_iff]
  split
  · simp [(earlier_facts i style).2.1, *]
  · split <;> simp [*]

-- connects: Panini.Batch.B045 | Panini.Batch.B034 | four_iff | The purā reading gives three lakāras but four actual records because bhid splits at cli.
-- coverage: 3.2.122 | four_iff | Purā without sma in earlier narration retains the ordinary choice alongside luṅ and laṭ.
theorem four_iff (t : B044.Window) (i : Bool) (style : B045.Narrative) (n : Count) :
    (derive (.story t i style) n).length = 4 ↔
      B044.before t t.today ∧ style = .temporal true false := by
  rw [branch_count, story_eq, B044.before_iff]
  split
  · simp [(earlier_facts i style).2.2, *]
  · split <;> simp [*]

-- connects: Panini.Batch.B045 | Panini.Batch.B061 | sma_present | Either awareness reading has the same laṭ ending under narrative sma.
-- coverage: 3.2.119 | sma_present | Laṭ replaces direct earlier laṅ in the presence of sma.
theorem sma_present (t : B044.Window) (i pura : Bool) (n : Count)
    (h : B044.before t t.today) :
    derive (.story t i (.temporal pura true)) n = [.present (Perfect.original n)] := by
  rw [derive, story_eq, if_pos ((B044.before_iff ..).mp h)]
  cases i <;> cases n <;> rfl

/-! ## Immediate replies and the near past -/

theorem kind_iff (c : Context) (n : Count) (l : Selection) :
    (∃ x ∈ derive c n, kind x = l) ↔ l ∈ select c := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ((derive_iff ..).mp hx).1
  · intro hl
    have pos : 0 < (realize n l).length := by rw [(local_size n l).2]; split <;> decide
    have hx := List.getElem_mem (l := realize n l) pos
    exact ⟨_, List.mem_flatMap.mpr ⟨l, hl, hx⟩, (recover _ _ _ hx).1⟩

/-- List order does not convey preference. For a fixed number, equality
of the sets of results is equivalent to equality of the selections. -/
theorem same_outputs (c d : Context) (n : Count) :
    (∀ x, x ∈ derive c n ↔ x ∈ derive d n) ↔
      ∀ l, l ∈ select c ↔ l ∈ select d := by
  constructor
  · intro he l
    rw [← kind_iff c n l, ← kind_iff d n l]
    simp only [he]
  · intro he x
    rw [derive_iff, derive_iff, he]

-- connects: Panini.Batch.B045 | Panini.Batch.B055 | reply_near_iff | Near past and a reply with na or nu give the same three outcomes in different order.
-- coverage: 3.2.121 | reply_near_iff | Exactly na or nu in a genuine immediate answer keeps both present and aorist.
-- coverage: 3.3.131 | reply_near_iff | Nearness to the present licenses laṭ beside luṅ in the same-day past sample.
theorem reply_near_iff (q a : Bool) (w : B045.Particle) (n : Count) :
    (∀ x, x ∈ derive (.reply q a w) n ↔ x ∈ derive (.recent true) n) ↔
      q = true ∧ a = true ∧ (w = .na ∨ w = .nu) := by
  rw [same_outputs]
  constructor
  · intro he
    have hl := (he .lat).mpr (by decide)
    have hu := (he .lung).mpr (by decide)
    cases q <;> cases a <;> cases w <;> first | decide | contradiction
  · rintro ⟨rfl, rfl, hw⟩ l
    rcases hw with rfl | rfl <;> change l ∈ [Selection.lat, .lung] ↔ l ∈ [.lung, .lat] <;>
      simp [or_comm]

-- connects: Panini.Batch.B045 | Panini.Batch.B034 | single_reply | The two aorist paths rule out a unique branch except under nanu in an answer.
-- coverage: 3.2.120 | single_reply | Nanu selects laṭ alone only in an actual answer to a preceding question.
theorem single_reply (q a : Bool) (w : B045.Particle) (n : Count) :
    (derive (.reply q a w) n).length = 1 ↔ q = true ∧ a = true ∧ w = .nanu := by
  rw [branch_count]
  cases q <;> cases a <;> cases w <;> decide

/-! ## Requests, blessings and prohibitions -/

theorem request_eq (ws : List B057.Word) :
    request ws =
      if ws.head? = some .mang then
        if ws[1]? = some .sma then [.lung, .lang] else [.lung]
      else if .sma ∈ ws then [.lot] else [.ling .potential, .lot] := by
  have base : (B057.directives .request false ws).filterMap finite =
      (if .sma ∈ ws then [.lot] else [.ling, .lot]) := by
    by_cases hs : B057.Word.sma ∈ ws <;>
      simp [B057.directives, B057.directiveSense, hs, finite]
  rw [request, base]
  cases ws with
  | nil => rfl
  | cons w tail =>
    have ht : tail[0]? = tail.head? := by cases tail <;> rfl
    cases w <;> simp [B057.prohibit, ht]
    all_goals first | rfl | split <;> rfl

def requestForm : B056.Form → Option Selection
  | .lin => some (.ling .potential)
  | .lot => some .lot
  | _ => none

/-- An arbitrary supplied transitive paradigm suffices for comparing
the two selectors. Its word strings are never used to generate endings. -/
-- connects: Panini.Batch.B056 | Panini.Batch.B057 | respectful_request | Sma removes the liṅ branch of the ordinary request without changing the choice of loṭ.
-- coverage: 3.3.161 | respectful_request | The baseline respectful request licenses liṅ.
-- coverage: 3.3.162 | respectful_request | Its loṭ alternative survives the sma restriction.
-- coverage: 3.3.166 | respectful_request | Non-prohibitive request with linked sma retains only the imperative.
theorem respectful_request (p : B056.Paradigm) (ws : List B057.Word)
    (h : ws.head? ≠ some .mang) :
    select (.request ws) =
      (((B056.prescriptions .respectfulRequest p).map Prod.fst).filterMap requestForm).filter
        (fun l => decide (.sma ∉ ws ∨ l = .lot)) := by
  rw [select, request_eq, if_neg h]
  by_cases hs : B057.Word.sma ∈ ws <;>
    simp [B056.prescriptions, requestForm, hs]

-- connects: Panini.Batch.B057 | Panini.Batch.B034 | prohibition | The māṅ override cannot suppress the two internal luṅ alternatives, even if sma adds laṅ.
-- coverage: 3.3.175 | prohibition | Māṅ overrides both ordinary request moods with the two bhid aorist routes.
-- coverage: 3.3.176 | prohibition | Immediately following sma adds the imperfect and keeps both aorists.
theorem prohibition (tail : List B057.Word) (n : Count) :
    derive (.request (.mang :: tail)) n =
      realize n .lung ++ (if tail.head? = some .sma then realize n .lang else []) := by
  rw [derive, select, request_eq]
  cases tail with
  | nil => simp
  | cons h t => cases h <;> simp

-- connects: Panini.Batch.B057 | Panini.Batch.B063 | prohibitive_jus_iff | Recover a prohibitive particle and plural number from the sic route with jus.
theorem prohibitive_jus_iff (ws : List B057.Word) (n : Count) :
    .aorist ⟨.bhid, .sic, ending34 n⟩ .jus ∈ derive (.request ws) n ↔
      ws.head? = some .mang ∧ n = .pl := by
  rw [(no_crossed_aorist ..).2, select, request_eq]
  split <;> split <;> simp [*]

-- connects: Panini.Batch.B057 | Panini.Batch.B062 | blessing_exact | Only a wanted but unrealized goal licenses the two personal alternatives here.
-- coverage: 3.3.173 | blessing_exact | Clausal blessing yields both benedictive liṅ and loṭ when its goal passes the test.
theorem blessing_exact (wanted attained : List Nat) (g : Nat) (n : Count) :
    derive (.blessing wanted attained g) n =
      if g ∈ wanted ∧ g ∉ attained then realize n (.ling .benediction) ++ realize n .lot
      else [] := by
  rw [derive, select, B057.benediction]
  split <;> simp [finite, fromMood]

def optatives (c : Context) (n : Count) : List B062.Optative :=
  (derive c n).filterMap fun
    | .optative e _ => some e
    | _ => none

-- connects: Panini.Batch.B057 | Panini.Batch.B062 | ling_contrast | The same intermediate sounds do not license exchange of the two markers.
-- coverage: 3.4.103 | ling_contrast | The ordinary parasmaipada liṅ of a request has ṅ as its marker.
-- coverage: 3.4.104 | ling_contrast | The same third-person slot in a blessing has k instead.
theorem ling_contrast (g : Nat) (n : Count) :
    ∃ req bless : B062.Optative,
      optatives (.request []) n = [req] ∧ optatives (.blessing [g] [] g) n = [bless] ∧
      req.sounds = bless.sounds ∧ req.affixMark = some .ng ∧ bless.affixMark = some .k := by
  refine ⟨B062.ling .potential .para .prathama (number62 n),
    B062.ling .benediction .para .prathama (number62 n), ?_⟩
  rw [optatives, optatives, blessing_exact, if_pos (by simp)]
  cases n <;> decide

-- connects: Panini.Batch.B062 | Panini.Batch.B063 | ling_jus | The difference in liṅ markers leaves the later jhi replacement test invariant.
-- coverage: 3.4.108 | ling_jus | Both liṅ senses receive jus exactly in the plural in this third-person active fragment.
theorem ling_jus (n : Count) (s : B062.Sense) :
    lingEnd n s = .jus ↔ n = .pl := by
  cases n <;> cases s <;> decide

/-! ## Distinctness and regression checks -/

theorem select_distinct (c : Context) : (select c).Nodup := by
  cases c with
  | story t i style =>
    rw [story_eq]
    split
    · exact (transfer_narrative (if i then .indirectEarlier else .directEarlier) style).2
    · split <;> decide
  | reply q a w => cases q <;> cases a <;> cases w <;> decide
  | recent b => cases b <;> decide
  | request ws => rw [select, request_eq]; split <;> split <;> decide
  | blessing w a g => rw [select, B057.benediction]; split <;> decide

/-- Every count in `branch_count` counts different records. No
deduplication step is needed, including where the two moods sound alike. -/
theorem distinct (c : Context) (n : Count) : (derive c n).Nodup := by
  have hd := select_distinct c
  unfold derive
  generalize select c = ls at *
  induction ls with
  | nil => simp
  | cons l ls ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hd
    rw [List.flatMap_cons, List.Nodup, List.pairwise_append]
    refine ⟨(local_size n l).1, ih ht, ?_⟩
    intro x hx y hy he
    subst y
    obtain ⟨k, hk, hm⟩ := List.mem_flatMap.mp hy
    have heq : l = k := (recover n l x hx).1.symm.trans (recover n k x hm).1
    exact hn (heq.symm ▸ hk)

private def yesterday : B044.Window := ⟨-6, -5, -4, by decide, by decide⟩

theorem sample :
    (derive (.story yesterday true (.temporal true false)) .pl).length = 4 ∧
    .perfect "bibhiduḥ" ∈ derive (.story yesterday true (.temporal true false)) .pl ∧
    .perfect "bibheda" ∉ derive (.story yesterday true (.temporal true false)) .pl ∧
    derive (.story yesterday true (.temporal true true)) .pl = [.present (B061.plain "jhi")] ∧
    (derive (.request [.mang, .sma]) .pl).length = 3 ∧
    (derive (.request [.mang, .other, .sma]) .pl).length = 2 ∧
    derive (.blessing [3] [2, 3] 3) .pl = [] := by
  decide

end Panini.Derivation.Tense
