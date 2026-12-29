import Panini.Batch.B027
import Panini.Batch.B057
import Panini.Derivation.AgentNouns
import Panini.Derivation.AngaChange
import Panini.Derivation.AoristOverrides
import Panini.Derivation.ClassSigns
import Panini.Derivation.StemReplacements
import Panini.Derivation.VerbalDomains

/-!
# A command, an obligation and a wish concerning the same action

Consider making one mat, kaṭa, with a single agent. For an obligation
a debt can be in kind, here a mat owed to another person. This is an
application of the debt reading to kṛ. The commentary illustrates debt
with dā and illustrates necessity with kṛ. Hold the lexical input fixed
to see which readings survive in the words themselves.

Work in ordinary speech, active third singular parasmaipada for kṛ
with no preverb. Supply that pada and a masculine agent, optionally
explicit as Rāma. Words are isolated forms, without external sandhi or
accent. For a time expression and for a directive observe the verbal
word. For the four modal readings also observe its dependents. For the
two naming licenses compare two other established lexemes. Each
construction has its own proposed analyses. No global choice between
unrelated uses of the same particle or affix is inferred.

Kāśikā on 3.3.161–176, especially the changes with sma and yad,
the contrast of agents and patients, and the māṅ overrides
* https://sa.wikisource.org/wiki/काशिकावृत्तिः/तृतीयोध्यायः
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.166.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.167.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.168.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.169.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.170.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.171.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.173.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.174.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.175.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.176.htm
-/

namespace Panini.Derivation.Obligation

open Batch Grammar
open B057 (Affix Force Word Reading Focus Lakara)

/-! ## Four lakāras and five audible results

The ordinary class sign of kṛ feeds a strong or weak ending. In the
potential, ṅ-marking licenses both weak grade and loss of u before y.
In the benediction the ārdhadhātuka suffix sees the bare root. Use the
same normalization of adjacent s before final t as StemReplacements.
The sic body for kṛ is supplied by AoristOverrides before augmentation.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.109.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.110.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.74.htm
-/

def withClass (tail : List Char) (weak : Bool) : List String :=
  match tail with
  | [] => []
  | h :: t =>
    let e : B156.Ending := ⟨h,String.mk t,if weak then .ngit else .plain,true⟩
    let grade : B175.Affix := {kind := .sarvaTin, first := h, rest := t, pit := !weak}
    ClassSigns.Entry.kr.ordinary.flatMap fun st =>
      (ClassSigns.build ⟨st,.same⟩).flatMap fun b =>
        (B156.stems b e false).map fun base =>
          String.mk (B175.regular base.toList .simple grade ++ tail)

def ling (sense : B062.Sense) : List String :=
  let e := B062.ling sense .para .prathama .sg
  let tail := StemReplacements.afterLing sense .sg
  if StemReplacements.lingArdha sense .sg then
    if e.affixMark = some .k ∧ tail.head? = some 'y' then
      StemReplacements.writeLing (B178.rStem ["k"] .benedictiveY) tail
    else []
  else (withClass tail (e.affixMark == some .ng)).map AoristOverrides.transliterate

def imperative : List String :=
  let e := B062.imperative .ordinary .para .prathama .sg
  (withClass (e.body.map ItAugment.code) (!e.pit)).map AoristOverrides.transliterate

def imperfect : List String :=
  let e := B061.secondary false .praSg
  withClass e.text.toList (!e.pit)

def aorist : List String :=
  (B034.derive .kr .ordinary .lung .tip).flatMap fun f =>
    AoristOverrides.bodies f.stem f.infixSlot f.ending

def augment (mang : Bool) (l : B154.Lakara) (body : String) : Option String :=
  match body.toList with
  | [] => none
  | h :: t => some (AoristOverrides.transliterate (String.mk (B154.augment .ordinary mang l h t).1))

def finite (mang : Bool) (sense : B062.Sense) : Lakara → List String
  | .lot => imperative
  | .ling => ling sense
  | .lung => aorist.filterMap (augment mang .lun)
  | .lang => imperfect.filterMap (augment mang .lan)
  | _ => []

-- connects: Panini.Derivation.ClassSigns | Panini.Derivation.StemReplacements | two_ling | Liṅ classification selects the class-sign and y-initial path for kuryāt but the direct root path for kriyāt.
-- connects: Panini.Batch.B062 | Panini.Batch.B178 | two_ling | The k-marked y-initial blessing identifies the ri substitution site on the single onset consonant k.
-- coverage: 6.4.109 | two_ling | A weak y-initial potential next to kar plus u loses u on the way to kuryāt.
-- coverage: 6.4.110 | two_ling | The weak liṅ stem has kur against the strong kar of karotu.
-- coverage: 7.4.28 | two_ling | The third singular benedictive of kṛ has kri before y.
theorem two_ling (m : Bool) :
    finite m .potential .ling = ["kuryāt"] ∧
    finite m .benediction .ling = ["kriyāt"] ∧
    finite m .potential .lot = ["karotu"] ∧ finite m .benediction .lot = ["karotu"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

-- connects: Panini.Derivation.AoristOverrides | Panini.Batch.B154 | augmented | The same sic body reaches an overtly different word under the māṅ test.
-- connects: Panini.Batch.B061 | Panini.Batch.B154 | augmented | The secondary active ending feeds a strong class stem, with the same augmentation choice as luṅ.
-- coverage: 6.4.74 | augmented | With māṅ the ordinary luṅ and laṅ forms both lack a.
theorem augmented (s : B062.Sense) (m : Bool) :
    finite m s .lung = [if m then "kārṣīt" else "akārṣīt"] ∧
    finite m s .lang = [if m then "karot" else "akarot"] := by
  cases m <;> exact ⟨rfl,rfl⟩


/-! ## The nonfinite alternatives

Only kṛ's ordinary patient kṛtyas with this masculine singular patient.
Two tavya histories survive in the list. For the infinitive assume the
aniṭ analysis and marker-stripped tum. Use the ṇini stem routine only
after another rule has selected that suffix. No membership in a lexical
group from 3.1.134 is inferred.
-/

def patients : List String :=
  [B036.Affix.tavyat, .tavya, .aniyar, .kyap, .nyat].flatMap
    (VerbalDomains.obligation (Krtya.base .kr))

def infinitive : String :=
  let ending : B175.Affix := {kind := .ardha, first := 't', rest := ['u','m']}
  ClassSigns.spell (B175.regular "kf".toList .simple ending ++ ending.text)

def maker : List String :=
  ((AgentNouns.general "" "kf".toList).filter (·.affix == .trc)).flatMap AgentNouns.nominative

def obligor : List String :=
  AgentNouns.nominative (AgentNouns.groupStem "kf" .nini)

/-- Proper names are separate examples from the Kāśikā. Use the tan
derivation for tanti and supply the established kta name stem devadatta.
Only the latter's outer inflection is computed here. -/
def names : Affix → List String
  | .ktic => (AngaChange.derive .tan .ktic).flatMap (AngaChange.inflect .sg)
  | .kta => Paradigm.forms "devadatt" .masc .nom .sg
  | _ => []

def forms (mang : Bool) (sense : B062.Sense) : Affix → List String
  | .finite l => finite mang sense l
  | .krtya => patients
  | .trc => maker
  | .nini => obligor
  | .tumun => [infinitive]
  | x => names x

def kWords := ["kartavyaḥ","kartavyaḥ","karaṇīyaḥ","kṛtyaḥ","kāryaḥ"]

-- connects: Panini.Derivation.AgentNouns | Panini.Derivation.VerbalDomains | nominal_forms | A common kṛ gives two distinct agent words and five patient analyses in the masculine singular.
theorem nominal_forms :
    maker = ["kartā"] ∧ obligor = ["kārī"] ∧ patients = kWords ∧
    infinitive = "kartum" ∧ names .ktic = ["tantiḥ"] ∧ names .kta = ["devadattaḥ"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## Time nouns and ordinary positive directives

The time noun analysis requests only the tumun versus liṅ comparison,
excluding the parallel lyuṭ route. The words in the list are already
identified as belonging to that construction. In particular conditional
yadi is not an occurrence of the trigger yad.
-/

def positive (as : List Affix) := as.flatMap (forms false .potential)

def timed (f : Force) (ws : List Word) := positive (B057.timeConstruction f ws)

def TimeUse (f : Force) (ws : List Word) : Prop :=
  B057.directiveSense f ∧ (.kala ∈ ws ∨ .samaya ∈ ws ∨ .vela ∈ ws)

instance (f : Force) (ws : List Word) : Decidable (TimeUse f ws) := by
  unfold TimeUse; infer_instance

-- connects: Panini.Batch.B057 | Panini.Batch.B175 | time_eq | The construction without yad grades kṛ before tum, whereas yad gives the finite weak stem.
-- coverage: 3.3.167 | time_eq | A directive sense with kāla, samaya or velā gives kartum without yad.
-- coverage: 3.3.168 | time_eq | Yad at such a site changes the result to kuryāt.
theorem time_eq (f : Force) (ws : List Word) :
    timed f ws = if TimeUse f ws then [if .yad ∈ ws then "kuryāt" else "kartum"] else [] := by
  unfold timed B057.timeConstruction TimeUse
  split
  · split <;> rfl
  · rfl

theorem time_recovery (f : Force) (ws : List Word) :
    ("kartum" ∈ timed f ws ↔ TimeUse f ws ∧ .yad ∉ ws) ∧
    ("kuryāt" ∈ timed f ws ↔ TimeUse f ws ∧ .yad ∈ ws) := by
  rw [time_eq]
  have h : "kartum" ≠ "kuryāt" := by decide
  by_cases ht : TimeUse f ws <;> by_cases hy : Word.yad ∈ ws <;>
    simp [ht,hy,h,Ne.symm h]


/-- Clock ticks and a positive duration for one muhūrta are supplied
in the same units. Exactly one muhūrta is still on the near side.
Limit the directive study to present or future schedules. -/
structure Schedule where
  now : Nat
  begins : Nat
  muhurta : Nat
  deriving DecidableEq, Repr

def Schedule.Valid (s : Schedule) : Prop := 0 < s.muhurta ∧ s.now ≤ s.begins
def Schedule.Beyond (s : Schedule) : Prop := s.now + s.muhurta < s.begins

instance (s : Schedule) : Decidable s.Valid := by unfold Schedule.Valid; infer_instance
instance (s : Schedule) : Decidable s.Beyond := by unfold Schedule.Beyond; infer_instance

def prior (s : Schedule) (f : Force) (ws : List Word) :=
  B057.directives f (decide s.Beyond) ws

/-- For a negative directive we ask only for the finite construction
headed by māṅ. Thus the override acts on lakāras. No claim is made
about prohibiting a nominal expression. A homophone otherMa can be
present in the input without introducing this analysis. -/
def selection (s : Schedule) (f : Force) (ws : List Word) : List Affix :=
  if s.Valid ∧ f ≠ .assertion then
    if ws.head? = some .mang then
      (B057.prohibit ws ((prior s f ws).filterMap Tense.finite)).map Affix.finite
    else prior s f ws
  else []

def directive (s : Schedule) (f : Force) (ws : List Word) : List String :=
  (selection s f ws).flatMap (forms (ws.head? == some .mang) .potential)

theorem invalid (s : Schedule) (f : Force) (ws : List Word)
    (h : ¬s.Valid ∨ f = .assertion) : directive s f ws = [] := by
  rcases h with h | h <;> simp [directive,selection,h]

private theorem regular (s : Schedule) (f : Force) (ws : List Word)
    (hv : s.Valid) (hf : f ≠ .assertion) (hp : ws.head? ≠ some .mang) :
    directive s f ws = positive (prior s f ws) := by
  have e : (ws.head? == some .mang) = false := by simp [hp]
  simp [directive,selection,hv,hf,hp,e,positive]

-- connects: Panini.Batch.B057 | Panini.Derivation.VerbalDomains | orders | Late sma removes all five kṛtya forms as well as the potential, leaving karotu.
-- coverage: 3.3.163 | orders | Commands, permission and a due action in the immediate construction give the kṛtya words and karotu.
-- coverage: 3.3.164 | orders | Delay beyond a muhūrta adds kuryāt to those alternatives without sma.
-- coverage: 3.3.165 | orders | The combination of delay and sma restricts the list to karotu.
theorem orders (s : Schedule) (f : Force) (ws : List Word)
    (hv : s.Valid) (hf : B057.directiveSense f) (hp : ws.head? ≠ some .mang) :
    directive s f ws =
      if s.Beyond then
        if .sma ∈ ws then ["karotu"] else "kuryāt" :: (kWords ++ ["karotu"])
      else kWords ++ ["karotu"] := by
  have hn : f ≠ .assertion := by rintro rfl; contradiction
  rw [regular s f ws hv hn hp]
  simp only [prior,B057.directives,hf,↓reduceIte,decide_eq_true_eq]
  by_cases hd : s.Beyond <;> by_cases hs : Word.sma ∈ ws <;> simp only [hd,hs,↓reduceIte] <;> rfl

-- connects: Panini.Batch.B057 | Panini.Batch.B062 | request | The loṭ singular survives linked sma irrespective of the clock.
-- coverage: 3.3.166 | request | A respectful request loses kuryāt with sma even before a muhūrta has elapsed.
theorem request (s : Schedule) (ws : List Word)
    (hv : s.Valid) (hp : ws.head? ≠ some .mang) :
    directive s .request ws =
      if .sma ∈ ws then ["karotu"] else ["kuryāt","karotu"] := by
  rw [regular s _ ws hv (by decide) hp]
  by_cases h : Word.sma ∈ ws <;>
    simp only [prior,B057.directives,B057.directiveSense,h,↓reduceIte] <;> rfl

-- connects: Panini.Batch.B057 | Panini.Batch.B154 | negative | Māṅ both overrides the prior finite menu and suppresses the augment on every surviving stem.
-- coverage: 3.3.175 | negative | The negative finite directive replaces all prior moods with unaugmented kārṣīt alone in the absence of immediately following sma.
-- coverage: 3.3.176 | negative | Only immediately following sma adds unaugmented karot and retains kārṣīt.
theorem negative (s : Schedule) (f : Force) (tail : List Word)
    (hv : s.Valid) (hf : f ≠ .assertion) :
    directive s f (.mang :: tail) =
      if tail.head? = some .sma then ["kārṣīt","karot"] else ["kārṣīt"] := by
  simp only [directive, selection, if_pos (show s.Valid ∧ f ≠ .assertion from ⟨hv,hf⟩), List.head?_cons, ↓reduceIte, B057.prohibit]
  split <;> rfl


/-- Total inverse at the level of a single observed word. The ordinary
sma test scans the associated words, the prohibitive one tests just
the second position. -/
theorem directive_iff (s : Schedule) (f : Force) (ws : List Word) (w : String) :
    w ∈ directive s f ws ↔
      s.Valid ∧ f ≠ .assertion ∧
      (if ws.head? = some .mang then
         w = "kārṣīt" ∨ (ws.tail.head? = some .sma ∧ w = "karot")
       else w = "karotu" ∨
         ((f = .request ∨ s.Beyond) ∧ .sma ∉ ws ∧ w = "kuryāt") ∨
         (B057.directiveSense f ∧ ¬(s.Beyond ∧ .sma ∈ ws) ∧ w ∈ kWords)) := by
  by_cases hv : s.Valid
  · by_cases hf : f = .assertion
    · rw [invalid s f ws (.inr hf)]; simp [hf]
    by_cases hp : ws.head? = some .mang
    · cases ws with
      | nil => contradiction
      | cons a tail =>
        have ha : a = .mang := Option.some.inj hp
        subst a
        rw [negative s f tail hv hf]
        by_cases hs : tail.head? = some .sma <;> simp [hv,hf,hs]
    rw [if_neg hp]
    by_cases hr : f = .request
    · subst f
      rw [request s ws hv hp]
      by_cases hs : Word.sma ∈ ws <;>
        simp [hs,hv,B057.directiveSense,or_comm]
    have hd : B057.directiveSense f := by cases f <;> first | contradiction | rfl
    rw [orders s f ws hv hd hp]
    by_cases h : s.Beyond <;> by_cases hs : Word.sma ∈ ws <;>
      simp [hv,hf,hd,hr,h,hs,or_assoc,or_comm,or_left_comm]
  · simp [invalid s f ws (.inl hv),hv]

-- connects: Panini.Batch.B057 | Panini.Derivation.ClassSigns | karot_iff | Seeing the unaugmented strong imperfect recovers the immediate prohibitive sequence and an eligible directive context.
theorem karot_iff (s : Schedule) (f : Force) (ws : List Word) :
    "karot" ∈ directive s f ws ↔
      s.Valid ∧ f ≠ .assertion ∧ ws.head? = some .mang ∧ ws.tail.head? = some .sma := by
  have h₁ : "karot" ≠ "kārṣīt" := by decide
  have h₂ : "karot" ≠ "karotu" := by decide
  have h₃ : "karot" ≠ "kuryāt" := by decide
  have h₄ : "karot" ∉ kWords := by decide
  by_cases hp : ws.head? = some .mang <;> simp [directive_iff,hp,h₁,h₂,h₃,h₄]

/-! ## A desired result, with the very same imperative

Supply a goal key for the relevant event or the intended blessing
encoded by a name. The name examples are two separate instantiations
of the suffix licenses, one for tan and one for the supplied name with
datta. They are not suffix alternatives on the same lexical item.
-/

def wish (desired achieved : List Nat) (g : Nat) (u : B057.Use) : List String :=
  (B057.benediction desired achieved g u).flatMap (forms false .benediction)

def wishWords : B057.Use → List String
  | .clause => ["kriyāt","karotu"]
  | .properName => ["tantiḥ","devadattaḥ"]
  | .ordinaryNoun => []

-- connects: Panini.Batch.B057 | Panini.Batch.B178 | wish_eq | An unattained goal supplies the very liṅ analysis licensing kri rather than kur.
-- connects: Panini.Batch.B057 | Panini.Derivation.AngaChange | wish_eq | In the proper-name construction the same test on the goal enables retention of tan's n in tantiḥ.
-- coverage: 3.3.173 | wish_eq | The present wish for an unattained result gives kriyāt alongside karotu.
-- coverage: 3.3.174 | wish_eq | The two selected benedictive name examples require both the goal condition and proper-name use.
theorem wish_eq (desired achieved : List Nat) (g : Nat) (u : B057.Use) :
    wish desired achieved g u =
      if g ∈ desired ∧ g ∉ achieved then wishWords u else [] := by
  unfold wish B057.benediction
  split <;> cases u <;> rfl

theorem wish_directive (desired achieved : List Nat) (g : Nat)
    (s : Schedule) (f : Force) (ws : List Word) (w : String) :
    (w ∈ wish desired achieved g .clause ∧ w ∈ directive s f ws) ↔
      (g ∈ desired ∧ g ∉ achieved) ∧ s.Valid ∧ f ≠ .assertion ∧
      ws.head? ≠ some .mang ∧ w = "karotu" := by
  have h₁ : ∀ w ∈ wishWords .clause, w ≠ "kārṣīt" ∧ w ≠ "karot" ∧
      w ≠ "kuryāt" ∧ w ∉ kWords := by decide
  rw [wish_eq, directive_iff]
  by_cases hg : g ∈ desired ∧ g ∉ achieved
  · rw [if_pos hg]
    constructor
    · rintro ⟨hw,hv,hf,h⟩
      obtain ⟨hne,hn,hl,hk⟩ := h₁ w hw
      by_cases hp : ws.head? = some .mang
      · simp [hp,hne,hn] at h
      · exact ⟨hg,hv,hf,hp,by simpa [hp,hl,hk] using h⟩
    · rintro ⟨_,hv,hf,hp,rfl⟩
      exact ⟨by decide,hv,hf,by rw [if_neg hp]; exact .inl rfl⟩
  · simp [hg]


/-! ## When the dependent identifies a reading

Use the ordinary object genitive with tṛc and with ṇini of necessity.
The other ṇini reading denotes a debtor, hence the accusative in this
restricted domain. We supply no separate avaśyam word. The Kāśikā
treats necessity as a semantic qualification. The future use of in,
which would also select the accusative, is excluded.

For all ordinary patient kṛtyas use B027's tavya case behavior. The
single object is expressed in the kṛtya, with no additional object
slot. Rāma can then take the genitive or instrumental. Use nominative
Rāma and accusative kaṭa in the active finite clause. These are three
word observations in a fixed role order, before external sandhi.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.65.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.71.htm
-/

structure Phrase where
  actor : String
  object : String
  predicate : String
  deriving DecidableEq, Repr

def roleCase : B027.Vibhakti → B063.Case
  | .acc => .acc | .gen => .gen | .instr => .instr | .dat => .dat

def slots (r : Reading) (i : Nat) : Affix → List (B063.Case × B063.Case)
  | .trc => (B027.markKrt .trc ⟨i,.object⟩ []).map fun c => (.nom,roleCase c)
  | .nini =>
    let source := if r = .debt then B027.InSource.debt else .necessity
    (B027.markKrt (.inSuffix source) ⟨i,.object⟩ []).map fun c => (.nom,roleCase c)
  | .krtya => (B027.markKrt .tavya ⟨i,.agent⟩ []).map fun c => (roleCase c,.nom)
  | .finite .ling => [(.nom,.acc)]
  | _ => []

def accompany (r : Reading) (i : Nat) (a : Affix) : List Phrase :=
  (slots r i a).flatMap fun (c,d) =>
    (Paradigm.forms "rām" .masc c .sg).flatMap fun actor =>
      (Paradigm.forms "kaṭ" .masc d .sg).flatMap fun object =>
        (forms false .potential a).map (Phrase.mk actor object)

/-- Keep the reading when carrying a suffix into case assignment. In
particular the same ṇini license can lead to two different phrases. -/
def reports (rs : List Reading) (i : Nat) (f : Focus) : List Phrase :=
  rs.flatMap fun r => (B057.modal [r] f).flatMap (accompany r i)

theorem reports_iff (rs : List Reading) (i : Nat) (f : Focus) (p : Phrase) :
    p ∈ reports rs i f ↔
      ∃ r ∈ rs, ∃ a ∈ B057.modal [r] f, p ∈ accompany r i a := by
  simp [reports,List.mem_flatMap]

def appropriate : Phrase := ⟨"rāmaḥ","kaṭasya","kartā"⟩
def necessary : Phrase := ⟨"rāmaḥ","kaṭasya","kārī"⟩
def owed : Phrase := ⟨"rāmaḥ","kaṭam","kārī"⟩
def potential : Phrase := ⟨"rāmaḥ","kaṭam","kuryāt"⟩
def passive : List Phrase :=
  ["rāmasya","rāmeṇa"].flatMap fun s => kWords.map (Phrase.mk s "kaṭaḥ")

def predicted (r : Reading) : Focus → List Phrase
  | .agent => match r with
    | .worthy => [appropriate]
    | .necessity => [necessary]
    | .debt => [owed]
    | .ability => []
  | .patient => passive
  | .predication => if r = .worthy ∨ r = .ability then [potential] else []

-- connects: Panini.Batch.B057 | Panini.Batch.B027 | one_reading | Modal force selects the source of in, which controls the case of the same object.
-- connects: Panini.Batch.B027 | Panini.Grammar.Paradigm | one_reading | Both licensed agent cases of kṛtyas reach inflected Rāma and the agent noun readings give distinct object endings.
-- connects: Panini.Batch.B057 | Panini.Derivation.AgentNouns | one_reading | In this agent position tṛc and ṇini give different nominatives of kṛ, while the two ṇini readings agree on kārī.
-- coverage: 3.3.169 | one_reading | Worthiness has kartā as well as the patient kṛtyas and finite kuryāt.
-- coverage: 3.3.170 | one_reading | Necessity and indebtedness yield kārī in the agent slot.
-- coverage: 3.3.171 | one_reading | Both ṇini readings retain five alternative patient histories with both agent cases.
-- coverage: 3.3.172 | one_reading | Ability licenses the finite kuryāt plus kṛtyas but no agent noun here.
-- coverage: 2.3.70 | one_reading | A debt expressed by in gives kaṭam, against kaṭasya for necessity.
-- coverage: 2.3.71 | one_reading | For each ordinary patient kṛtya both rāmasya and rāmeṇa occur with kaṭaḥ.
theorem one_reading (r : Reading) (i : Nat) (f : Focus) :
    reports [r] i f = predicted r f := by
  cases r <;> cases f <;> rfl

theorem reports_eq (rs : List Reading) (i : Nat) (f : Focus) :
    reports rs i f = rs.flatMap (fun r => predicted r f) := by
  have h (r : Reading) : (B057.modal [r] f).flatMap (accompany r i) = predicted r f := by
    simpa only [reports,List.flatMap_singleton] using one_reading r i f
  simp only [reports,h]


/-! ## A menu of possible readings

A union of analyses should give back the unlabelled affix choices if
only the final predicate is observed. The full phrase can distinguish
more. In the following comparisons an observation records membership,
without access to order or the multiplicity of derivations.
-/

private theorem split_reading (rs : List Reading) (P : Reading → Prop) :
    (∃ r ∈ rs, P r) ↔
      (.worthy ∈ rs ∧ P .worthy) ∨ (.necessity ∈ rs ∧ P .necessity) ∨
      (.debt ∈ rs ∧ P .debt) ∨ (.ability ∈ rs ∧ P .ability) := by
  constructor
  · rintro ⟨r,h,p⟩
    cases r <;> simp [h,p]
  · rintro (⟨h,p⟩ | ⟨h,p⟩ | ⟨h,p⟩ | ⟨h,p⟩) <;> exact ⟨_,h,p⟩

theorem modal_union (rs : List Reading) (f : Focus) (a : Affix) :
    a ∈ B057.modal rs f ↔ ∃ r ∈ rs, a ∈ B057.modal [r] f := by
  rw [split_reading]
  cases f <;> simp [B057.modal,or_and_right,and_or_left,or_assoc,or_left_comm,or_comm]

private theorem project (r : Reading) (i : Nat) (a : Affix) (w : String) :
    (∃ p ∈ accompany r i a, p.predicate = w) ↔
      (slots r i a ≠ [] ∧ w ∈ forms false .potential a) := by
  constructor
  · rintro ⟨p,h,rfl⟩
    obtain ⟨⟨c,d⟩,hc,h⟩ := List.mem_flatMap.mp h
    obtain ⟨u,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨v,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact ⟨List.ne_nil_of_mem hc,hw⟩
  · rintro ⟨h,hw⟩
    obtain ⟨⟨c,d⟩,hcd⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨_,List.mem_flatMap.mpr ⟨(c,d),hcd,
      List.mem_flatMap.mpr ⟨_,Paradigm.form_mem "rām" .masc c .sg,
        List.mem_flatMap.mpr ⟨_,Paradigm.form_mem "kaṭ" .masc d .sg,
          List.mem_map.mpr ⟨w,hw,rfl⟩⟩⟩⟩,rfl⟩

private theorem has_slots (r : Reading) (i : Nat) (a : Affix) (f : Focus)
    (ha : a ∈ B057.modal [r] f) : slots r i a ≠ [] := by
  cases f <;> simp [B057.modal] at ha
  · rcases ha with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact List.cons_ne_nil _ _
    · cases r <;> exact List.cons_ne_nil _ _
  · obtain ⟨_,rfl⟩ := ha
    exact List.cons_ne_nil _ _
  · obtain ⟨_,rfl⟩ := ha
    exact List.cons_ne_nil _ _

-- connects: Panini.Batch.B057 | Panini.Batch.B027 | projection | Forgetting the two dependents reproduces the original modal menu at the level of observable predicate words even when both ṇini readings were supplied.
theorem projection (rs : List Reading) (i : Nat) (f : Focus) (w : String) :
    w ∈ (reports rs i f).map Phrase.predicate ↔ w ∈ positive (B057.modal rs f) := by
  rw [List.mem_map,positive,List.mem_flatMap]
  constructor
  · rintro ⟨p,hp,hw⟩
    obtain ⟨r,hr,a,ha,h⟩ := (reports_iff ..).mp hp
    exact ⟨a,(modal_union ..).mpr ⟨r,hr,ha⟩,((project ..).mp ⟨p,h,hw⟩).2⟩
  · rintro ⟨a,ha,hw⟩
    obtain ⟨r,hr,ha⟩ := (modal_union ..).mp ha
    obtain ⟨p,hp,h⟩ := (project ..).mpr ⟨has_slots r i a f ha,hw⟩
    exact ⟨p,(reports_iff ..).mpr ⟨r,hr,a,ha,hp⟩,h⟩


theorem agent_iff (rs : List Reading) (i : Nat) (p : Phrase) :
    p ∈ reports rs i .agent ↔
      (.worthy ∈ rs ∧ p = appropriate) ∨ (.necessity ∈ rs ∧ p = necessary) ∨
      (.debt ∈ rs ∧ p = owed) := by
  rw [reports_eq,List.mem_flatMap,split_reading]
  simp [predicted]

def finiteReading (rs : List Reading) : Prop := .worthy ∈ rs ∨ .ability ∈ rs

theorem predication_iff (rs : List Reading) (i : Nat) (p : Phrase) :
    p ∈ reports rs i .predication ↔ finiteReading rs ∧ p = potential := by
  rw [reports_eq,List.mem_flatMap,split_reading]
  simp [predicted,finiteReading,or_and_right]

theorem patient_iff (rs : List Reading) (i : Nat) (p : Phrase) :
    p ∈ reports rs i .patient ↔ rs ≠ [] ∧ p ∈ passive := by
  rw [reports_eq,List.mem_flatMap]
  constructor
  · rintro ⟨r,hr,h⟩
    exact ⟨List.ne_nil_of_mem hr,h⟩
  · rintro ⟨h,hp⟩
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨r,hr,hp⟩

/-- An inverse restricted to the given candidate readings. -/
def analyse (rs : List Reading) (i : Nat) (f : Focus) (p : Phrase) : List Reading :=
  rs.filter fun r => decide (p ∈ reports [r] i f)

theorem analyse_iff (rs : List Reading) (i : Nat) (f : Focus) (p : Phrase) (r : Reading) :
    r ∈ analyse rs i f p ↔ r ∈ rs ∧ p ∈ predicted r f := by
  simp [analyse,one_reading]

theorem succeeds (rs : List Reading) (i : Nat) (f : Focus) (p : Phrase) :
    analyse rs i f p ≠ [] ↔ p ∈ reports rs i f := by
  rw [reports_eq,List.mem_flatMap]
  constructor
  · intro h
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨r,(analyse_iff ..).mp hr⟩
  · rintro ⟨r,h⟩
    exact List.ne_nil_of_mem ((analyse_iff ..).mpr h)

-- connects: Panini.Batch.B027 | Panini.Derivation.AgentNouns | obligation_readings | The two histories predict the same bare predicate. Object case recovers necessity or debt even in the presence of arbitrary additional readings.
theorem obligation_readings (rs : List Reading) (i : Nat) :
    ("kārī" ∈ (reports rs i .agent).map Phrase.predicate ↔
      .necessity ∈ rs ∨ .debt ∈ rs) ∧
    (necessary ∈ reports rs i .agent ↔ .necessity ∈ rs) ∧
    (owed ∈ reports rs i .agent ↔ .debt ∈ rs) := by
  have hn : necessary ≠ appropriate := by decide
  have hd : owed ≠ appropriate := by decide
  have hnd : necessary ≠ owed := by decide
  refine ⟨?_,by simp [agent_iff,hn,hnd],by simp [agent_iff,hd,Ne.symm hnd]⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨p,h,e⟩
    rcases (agent_iff ..).mp h with ⟨_,rfl⟩ | ⟨hn',_⟩ | ⟨hd',_⟩
    · exact absurd e (by decide)
    · exact .inl hn'
    · exact .inr hd'
  · rintro (h | h)
    · exact ⟨necessary,(agent_iff ..).mpr (.inr (.inl ⟨h,rfl⟩)),rfl⟩
    · exact ⟨owed,(agent_iff ..).mpr (.inr (.inr ⟨h,rfl⟩)),rfl⟩

def Same (xs ys : List Reading) : Prop :=
  ∀ i f p, p ∈ reports xs i f ↔ p ∈ reports ys i f

private theorem nonempty_iff (rs : List Reading) :
    rs ≠ [] ↔ finiteReading rs ∨ .necessity ∈ rs ∨ .debt ∈ rs := by
  have h : rs ≠ [] ↔ ∃ r ∈ rs, True := by
    constructor
    · intro h
      obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ h
      exact ⟨r,hr,trivial⟩
    · rintro ⟨r,h,_⟩
      exact List.ne_nil_of_mem h
  rw [h,split_reading]
  simp [finiteReading,or_assoc,or_left_comm,or_comm]

/-- Exact loss of information. Worthiness, necessity and debt are
individually recoverable from the possible phrases. Ability adds a new
observation precisely in the absence of worthiness. -/
theorem same_iff (xs ys : List Reading) :
    Same xs ys ↔
      (.worthy ∈ xs ↔ .worthy ∈ ys) ∧
      (.necessity ∈ xs ↔ .necessity ∈ ys) ∧
      (.debt ∈ xs ↔ .debt ∈ ys) ∧
      (finiteReading xs ↔ finiteReading ys) := by
  constructor
  · intro h
    have ha (rs : List Reading) : appropriate ∈ reports rs 0 .agent ↔ .worthy ∈ rs := by
      have hn : appropriate ≠ necessary := by decide
      have hd : appropriate ≠ owed := by decide
      simp [agent_iff,hn,hd]
    have hx := (obligation_readings xs 0).2
    have hy := (obligation_readings ys 0).2
    exact ⟨(ha xs).symm.trans ((h 0 .agent appropriate).trans (ha ys)),
      hx.1.symm.trans ((h 0 .agent necessary).trans hy.1),
      hx.2.symm.trans ((h 0 .agent owed).trans hy.2),
      by simpa [predication_iff] using h 0 .predication potential⟩
  · rintro ⟨hw,hn,hd,hf⟩ i f p
    cases f <;> simp only [agent_iff,predication_iff,patient_iff,nonempty_iff,hw,hn,hd,hf]

theorem ability_hidden (rs : List Reading) :
    Same (.ability :: rs) rs ↔ finiteReading rs := by
  simp [same_iff,finiteReading]


/-! ## Recovering readings without a supplied focus -/

def focus? (w : String) : Option Focus :=
  if w = "kartā" ∨ w = "kārī" then some .agent
  else if w = "kuryāt" then some .predication
  else if w ∈ kWords then some .patient
  else none

theorem focus_of_report {rs : List Reading} {i : Nat} {f : Focus} {p : Phrase}
    (h : p ∈ reports rs i f) : focus? p.predicate = some f := by
  cases f with
  | agent =>
    rcases (agent_iff ..).mp h with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
  | predication =>
    obtain ⟨_,rfl⟩ := (predication_iff ..).mp h
    rfl
  | patient =>
    have all : ∀ q ∈ passive, focus? q.predicate = some .patient := by decide
    exact all p ((patient_iff ..).mp h).2

def hear (rs : List Reading) (i : Nat) (p : Phrase) : List Reading :=
  (focus? p.predicate).toList.flatMap fun f => analyse rs i f p

theorem hear_iff (rs : List Reading) (i : Nat) (p : Phrase) (r : Reading) :
    r ∈ hear rs i p ↔ r ∈ rs ∧ ∃ f, p ∈ reports [r] i f := by
  rw [hear,List.mem_flatMap]
  constructor
  · rintro ⟨f,_,h⟩
    obtain ⟨hr,hp⟩ := (analyse_iff ..).mp h
    exact ⟨hr,f,by rwa [one_reading]⟩
  · rintro ⟨hr,f,hp⟩
    exact ⟨f,by rw [focus_of_report hp]; simp,(analyse_iff ..).mpr
      ⟨hr,by rwa [← one_reading r i f]⟩⟩

/-- The comparison of observations in same_iff needs no external
label for the focus and no external identifier for the governor. -/
theorem unlabeled (xs ys : List Reading) :
    Same xs ys ↔ ∀ p, (∃ f, p ∈ reports xs 0 f) ↔ ∃ f, p ∈ reports ys 0 f := by
  constructor
  · intro h p
    exact exists_congr (fun f => h 0 f p)
  · have move (rs : List Reading) (i j : Nat) (f : Focus) :
        reports rs i f = reports rs j f := by rw [reports_eq,reports_eq]
    intro h i f p
    rw [move xs i 0,move ys i 0]
    constructor
    · intro hp
      obtain ⟨g,hq⟩ := (h p).mp ⟨f,hp⟩
      have hg : f = g := Option.some.inj ((focus_of_report hp).symm.trans (focus_of_report hq))
      rwa [hg]
    · intro hq
      obtain ⟨g,hp⟩ := (h p).mpr ⟨f,hq⟩
      have hg : f = g := Option.some.inj ((focus_of_report hq).symm.trans (focus_of_report hp))
      rwa [hg]


/-! ## Boundary and rejection tests -/

private def boundary : Schedule := ⟨3,7,4⟩
private def late : Schedule := ⟨3,8,4⟩

example :
    directive boundary .command [.sma] = kWords ++ ["karotu"] ∧
    directive late .command [.sma] = ["karotu"] ∧
    directive late .permission [] = ["kuryāt"] ++ kWords ++ ["karotu"] ∧
    directive boundary .request [.sma] = ["karotu"] ∧
    directive boundary .request [] = ["kuryāt","karotu"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

example :
    timed .due [.kala,.yad] = ["kuryāt"] ∧ timed .due [.kala,.yadi] = ["kartum"] ∧
    timed .permission [.samaya] = ["kartum"] ∧ timed .command [.vela,.yad] = ["kuryāt"] ∧
    timed .due [.yad] = [] ∧ timed .assertion [.kala] = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example :
    directive late .request [.mang,.sma] = ["kārṣīt","karot"] ∧
    directive late .request [.mang,.other,.sma] = ["kārṣīt"] ∧
    directive late .request [.otherMa,.sma] = ["karotu"] ∧
    directive late .assertion [.mang,.sma] = [] ∧
    directive ⟨5,4,1⟩ .command [] = [] ∧
    directive ⟨5,8,0⟩ .command [] = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example :
    wish [3,5] [3] 5 .clause = ["kriyāt","karotu"] ∧
    wish [3,5] [3] 3 .clause = [] ∧
    wish [3,5] [3] 5 .properName = ["tantiḥ","devadattaḥ"] ∧
    wish [3,5] [3] 5 .ordinaryNoun = [] ∧ wish [3,5] [3] 7 .properName = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def inventory : List Reading := [.worthy,.necessity,.debt,.ability]

example (i : Nat) :
    hear inventory i ⟨"rāmaḥ","kaṭasya","kārī"⟩ = [.necessity] ∧
    hear inventory i ⟨"rāmaḥ","kaṭam","kārī"⟩ = [.debt] ∧
    hear inventory i ⟨"rāmaḥ","kaṭasya","kartā"⟩ = [.worthy] ∧
    hear inventory i ⟨"rāmaḥ","kaṭam","kuryāt"⟩ = [.worthy,.ability] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

example (i : Nat) :
    hear inventory i ⟨"rāmeṇa","kaṭaḥ","kartavyaḥ"⟩ = inventory ∧
    hear inventory i ⟨"rāmasya","kaṭaḥ","kāryaḥ"⟩ = inventory ∧
    hear inventory i ⟨"rāmaḥ","kaṭam","kartā"⟩ = [] ∧
    hear inventory i ⟨"rāmeṇa","kaṭam","kartavyaḥ"⟩ = [] ∧
    hear inventory i ⟨"rāmaḥ","kaṭam","kriyāt"⟩ = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

example : Same [.worthy,.debt] [.ability,.debt,.worthy] ∧
    ¬ Same [.necessity,.debt] [.ability,.debt,.necessity] ∧
    ¬ Same [.necessity] [.debt] := by
  simp [same_iff,finiteReading]

end Panini.Derivation.Obligation
