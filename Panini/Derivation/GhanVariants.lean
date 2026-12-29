import Panini.Batch.B009
import Panini.Batch.B050
import Panini.Batch.B051
import Panini.Batch.B064
import Panini.Batch.B115
import Panini.Batch.B126
import Panini.Batch.B150
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B171
import Panini.Batch.B197

/-!
# Action and naming in 3.3.40–50

We compare nominal readings with two distinct paths to a further
svārthika affix. The input to ṇac records the participants. For inuṇ
we follow the finite survey in B051. The remaining cases use selected
preverbs, named senses and ordinary controls. These are unaccented
stems, with no claim that the modeled suffixes exhaust all possible
derivations. In particular we leave aside the lyuṭ extension at 3.3.44,
the extra roots discussed at 3.3.43 and the sam-ud case at 3.3.49.

Forms follow the Kāśikā and Nyāsa.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.44.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.40.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.48.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.164.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.6.htm
-/

namespace Panini.Derivation.GhanVariants

open Panini.Batch
open B050 (ExchangeVerb Denotation Gender)

/-! ## From two actions to exchange within a larger record

Interpret one edge as an action of the first party in exchange with
the second. Each list concerns a single verb. We compare B009 only on
the common test for a reversed distinct pair. The separate finite-voice
restrictions at 1.3.15–16 are outside this nominal selection test.
-/

abbrev Tasks := List (Nat × Nat)

def bilateral (r : ExchangeVerb) (d : Denotation) (g : Gender) (ts : Tasks) : Bool :=
  ts.any fun a => ts.any fun b => (B050.nac r d g a b).isSome

-- coverage: 3.3.43 | bilateral_iff | Within any record of occurrences of one of the three vi-ava verbs, license ṇac exactly for feminine action with a reversed pair of distinct parties.
-- connects: Panini.Batch.B009 | Panini.Batch.B050 | bilateral_iff | Compare the finite-list exchange test to the two-event ṇac condition without importing the voice restrictions.
theorem bilateral_iff (r : ExchangeVerb) (d : Denotation) (g : Gender) (ts : Tasks) :
    bilateral r d g ts = true ↔ d = .action ∧ g = .feminine ∧ B009.exchanged ts := by
  simp only [bilateral, List.any_eq_true, B009.exchanged_iff]
  constructor
  · rintro ⟨⟨x, y⟩, hxy, ⟨z, w⟩, hzw, he⟩
    obtain ⟨hd, hg, hne, rfl, rfl⟩ := (B050.reciprocalAction ..).mp he
    exact ⟨hd, hg, _, _, hne, hxy, hzw⟩
  · rintro ⟨hd, hg, x, y, hne, hxy, hyx⟩
    exact ⟨(x, y), hxy, (y, x), hyx,
      (B050.reciprocalAction ..).mpr ⟨hd, hg, hne, rfl, rfl⟩⟩

/-- SLP1 on the sound interfaces. Use the supplied vi-ava onset vyava
and the root grade of B050. The second item of B050.nacForms is reserved
for checking the result. -/
def nacStem (r : ExchangeVerb) : String :=
  "vyava" ++ B050.beforeA true (B050.exchangeSpelling r) ++ "a"

/-- The a of añ is visible between two applications of the final-vowel
rule. The reciprocal flag at the y boundary controls the grade. -/
def afterAnj (s : String) (reciprocal : Bool) : List String :=
  (B171.onset s "" "aY" true reciprocal).filterMap fun b =>
    let base := B158.aiEdit (.tad .other) b.toList ++ ['a']
    if B064.fromSuffix "añ" false = .ngip then
      some (String.mk (B158.aiEdit .feminineI base ++ ['I']))
    else none

def finishNac (r : ExchangeVerb) (prior : List B115.Layer) : List String :=
  let s := nacStem r
  (B115.selfSuffix s (prior ++ [.nac]) .feminine .event).flatMap fun a =>
    if a = .anj then afterAnj s true else []

def reciprocalForms (r : ExchangeVerb) (d : Denotation) (g : Gender)
    (ts : Tasks) (prior : List B115.Layer := []) : List String :=
  if bilateral r d g ts then finishNac r prior else []

-- coverage: 5.4.14 | nac_agreement | The terminal ṇac grants feminine añ for all earlier histories and each completed form matches the shorter derivation.
-- coverage: 4.1.15 | nac_agreement | The named suffix añ leads to ṅīp in the three reciprocal a-stems.
-- coverage: 6.4.148 | nac_agreement | Remove the final a before añ and again before feminine ī in the three example stems.
-- connects: Panini.Batch.B050 | Panini.Batch.B115 | nac_agreement | Compare the compact feminine output with explicit self-suffix selection followed by the onset and feminine operations.
-- connects: Panini.Batch.B064 | Panini.Batch.B158 | nac_agreement | A named suffix selects the feminine operation after a-vowel loss.
theorem nac_agreement (r : ExchangeVerb) (prior : List B115.Layer) :
    finishNac r prior = [(B050.nacForms r).2] := by
  dsimp only [finishNac]
  rw [(B115.finalNac _ _ _ prior).mpr rfl]
  cases r <;> rfl

-- coverage: 7.3.6 | grading_contrast | Withholding the reciprocal veto yields a different initial sequence at each of the three vi-ava stems.
-- connects: Panini.Batch.B050 | Panini.Batch.B171 | grading_contrast | The reciprocal condition protects first-vowel lengthening against the glide-boundary insertion.
theorem grading_contrast (r : ExchangeVerb) :
    afterAnj (nacStem r) true = [(B050.nacForms r).2] ∧
    afterAnj (nacStem r) false ≠ [(B050.nacForms r).2] := by
  cases r <;> decide

def identify : String → Option ExchangeVerb
  | "vyAvakroSI" => some .call
  | "vyAvaleKI" => some .write
  | "vyAvahAsI" => some .laugh
  | _ => none

theorem identify_iff (w : String) (r : ExchangeVerb) :
    identify w = some r ↔ w = (B050.nacForms r).2 := by
  constructor
  · unfold identify
    split <;> simp_all
    all_goals rintro rfl; rfl
  · rintro rfl
    cases r <;> rfl

/-- A spelling recovers the verb and places an existential constraint on
the action record. It cannot recover the names or order of participants. -/
theorem reciprocal_iff (w : String) (r : ExchangeVerb) (d : Denotation)
    (g : Gender) (ts : Tasks) (h : List B115.Layer) :
    w ∈ reciprocalForms r d g ts h ↔
      identify w = some r ∧ d = .action ∧ g = .feminine ∧ B009.exchanged ts := by
  simp [reciprocalForms, nac_agreement, identify_iff, ← bilateral_iff r, and_comm]

/-! ## Pervasion and the competing ghañ of sam-ru and sam-dru

Both roots have ghañ in the ordinary action reading. The two marked
primary suffixes feed the same final grade but only inuṇ feeds aṇ here.
Take the canonical prefix spellings saṃ before r and san before d.
SLP1 M represents anusvāra, R represents the retroflex nasal.
-/

inductive SamVerb where
  | ru | dru
  deriving DecidableEq, Repr

def SamVerb.root : SamVerb → B051.Root
  | .ru => .ru | .dru => .dru

def SamVerb.text : SamVerb → String
  | .ru => "ru" | .dru => "dru"

def SamVerb.pre : SamVerb → String
  | .ru => "saM" | .dru => "san"

/-- The eC outcomes needed after strengthening i and u. -/
def glide (snd : Sound) : List Char :=
  (B126.beforeVowel (.p snd)).filterMap fun p => match p with
    | .aa => some 'A'
    | .p .y => some 'y'
    | .p .v => some 'v'
    | _ => none

def rightGrade (s : String) (m : B170.Marker) : String :=
  let graded := B170.strengthen (.ordinary m) s.toList
  String.mk (match graded.reverse with
    | 'E' :: rest => rest.reverse ++ glide .ai
    | 'O' :: rest => rest.reverse ++ glide .au
    | _ => graded)

def samBase (v : SamVerb) (m : B170.Marker) : String :=
  v.pre ++ rightGrade v.text m

-- coverage: 7.2.115 | same_grade | Both ṇ-marked inuṇ and ñ-marked ghañ trigger final vṛddhi at ru and dru.
-- coverage: 6.1.78 | same_grade | The resulting au gives āv before either vowel-initial residue.
-- connects: Panini.Batch.B170 | Panini.Batch.B126 | same_grade | Convert the result of strengthening to the vowel-contact representation in each sam example.
theorem same_grade (v : SamVerb) :
    samBase v .nit = samBase v .nyit ∧
    samBase v .nit = v.pre ++ B050.beforeA true v.text := by
  cases v <;> exact ⟨rfl, rfl⟩

/-- The target is the final n of the retained in before suffixal a.
The prefix may contain an earlier nasal, which is left alone. -/
def nasalContact (s : List Char) : Option String :=
  match s.reverse with
  | 'n' :: rev =>
    let beforeN := rev.reverse
    some (String.mk (beforeN ++ [B197.inPada beforeN, 'a']))
  | _ => none

def afterAn (front : String) : List String :=
  (B159.nBases (.i front.toList) (.an .other)).flatMap fun b =>
    (B171.onset (String.mk b) "" "aR").filterMap fun z => nasalContact z.toList

def inunStem (v : SamVerb) (h : List B115.Layer) : List String :=
  let front := samBase v .nit
  (B115.selfSuffix (front ++ "in") (h ++ [.inun]) .neuter .event).flatMap fun a =>
    if a = .an then afterAn front else []

-- coverage: 5.4.15 | inun_result | The final inuṇ calls for aṇ even in the neuter event reading with arbitrary earlier layers.
-- coverage: 6.4.164 | inun_result | The nonpatronymic aṇ retains in unlike añ before the last sound operations at the two forms.
-- coverage: 8.4.2 | inun_result | In the selected stems r effects ṇ across āvi after the taddhita grade.
-- connects: Panini.Batch.B115 | Panini.Batch.B159 | inun_result | The same-meaning suffix determined by final inuṇ protects the in stem.
-- connects: Panini.Batch.B171 | Panini.Batch.B197 | inun_result | The internal n test operates on the graded whole word in the two pervasion examples.
theorem inun_result (v : SamVerb) (h : List B115.Layer) :
    B159.nBases (.i (samBase v .nit).toList) .anj = [(samBase v .nit).toList] ∧
    inunStem v h = [match v with | .ru => "sAMrAviRa" | .dru => "sAndrAviRa"] := by
  constructor
  · exact (B159.nonPatronymicIn _).2
  · dsimp only [inunStem]
    rw [B115.finalInun]
    cases v <;> rfl

def samForms (v : SamVerb) (u : B051.Use) (h : List B115.Layer := []) : List String :=
  (B051.select v.root .sam .ordinary u).flatMap fun a =>
    match a with
    | .inun => inunStem v h
    | .ghan => [samBase v .nyit ++ "a"]
    | _ => []

def pervading : SamVerb → String
  | .ru => "sAMrAviRa" | .dru => "sAndrAviRa"

def ordinary : SamVerb → String
  | .ru => "saMrAva" | .dru => "sandrAva"

-- coverage: 3.3.44 | survey | The completed inuṇ plus aṇ stem displaces the ordinary ghañ word exactly on a nonempty whole whose every part participates.
-- connects: Panini.Batch.B051 | Panini.Batch.B115 | survey | The action reading selects a primary history and only the pervading path calls the aṇ operation.
theorem survey (v : SamVerb) (xs : List Bool) (h : List B115.Layer) :
    samForms v (.action xs) h =
      (if xs ≠ [] ∧ false ∉ xs then [pervading v] else [ordinary v]) := by
  unfold samForms
  rw [B051.select]
  split
  · have he : inunStem v h = [pervading v] := by
      cases v <;> exact (inun_result _ _).2
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using he
  · cases v <;> rfl

theorem survey_inverse (v : SamVerb) (xs : List Bool) :
    (pervading v ∈ samForms v (.action xs) ↔ xs ≠ [] ∧ false ∉ xs) ∧
    (ordinary v ∈ samForms v (.action xs) ↔ xs = [] ∨ false ∈ xs) := by
  rw [survey]
  have h : pervading v ≠ ordinary v := by cases v <;> decide
  split
  · rename_i hp
    simp [hp.1, hp.2, Ne.symm h]
  · rename_i hp
    by_cases he : xs = []
    · simp [he, h]
    · have hf : false ∈ xs := Decidable.byContradiction fun hno => hp ⟨he, hno⟩
      simp [h, hf]

theorem only_actions (v : SamVerb) (agent named : Bool) (h : List B115.Layer) :
    samForms v (.role agent named) h =
      (if !agent && named then [ordinary v] else []) := by
  cases v <;> cases agent <;> cases named <;> rfl

/-! ## Recovering a suffix in the remaining lexical contrasts

The following dictionary excludes the reciprocal and pervasion uses
above. For ci we take the three special preverbs or zero in B050's
contrasts and use B051 for the ac background. For ni-vṛ include the
attested lengthening of ni before the grain name (Nyāsa at 3.3.48 on
upasargasya ghañi, 6.3.122 in the pinned numbering). This case is
outside the enumerated pairs of B150. We use its length operation
with that explicit license. Nivara is prior to feminine formation.
For ud-śri and ud-pū use the supplied junctions ucch-r and ut-p.
As in B051 the single ud is distinct from sam-ud.
-/

inductive Collect where
  | picking (near theft : Bool) | residence | altar | body | heaping | multitude
  | association (living stacked : Bool)
  deriving DecidableEq, Repr

def Collect.env : Collect → B050.Preverb × B050.Sense
  | .picking near theft => (.pra, .picking near theft)
  | .residence => (.ni, .residence)
  | .altar => (.aa, .altar)
  | .body => (.bare, .body)
  | .heaping => (.ni, .heaping)
  | .multitude => (.ni, .multitude)
  | .association living stacked => (.ni, .group living stacked)

def Collect.pre : Collect → B051.Preverb
  | .picking .. => .pra | .altar => .aa | .body => .bare | _ => .ni

abbrev Outcome := B051.Affix × String

def collect (c : Collect) : List Outcome :=
  let (p, s) := c.env
  match B050.selectGhan p .ci s with
  | some plan =>
    let revised := B050.adjust plan (B050.spelling .ci)
    [(.ghan, B050.join p (rightGrade revised .nyit ++ "a"))]
  | none => (B051.choices .ci c.pre .ordinary).filterMap fun a =>
    (B051.render .ci a).map fun root => (a, B050.join p root)

-- coverage: 3.3.40 | picking | Non-theft within reach gives long ā without substitution of k. Otherwise the regular ac supplies short a.
-- connects: Panini.Batch.B050 | Panini.Batch.B051 | picking | Fill the negative pra-ci cases with their ac control instead of dropping the stem.
theorem picking (near theft : Bool) :
    collect (.picking near theft) =
      if near && !theft then [(.ghan, "pracAya")] else [(.ac, "pracaya")] := by
  cases near <;> cases theft <;> rfl

-- coverage: 3.3.42 | group | The animate association reading without stacking changes c to k and lengthens. The other three controls receive ac.
-- connects: Panini.Batch.B050 | Panini.Batch.B170 | group | Apply the initial k license before grading the resulting vowel-final base at the ñ-marked suffix.
theorem group (living stacked : Bool) :
    collect (.association living stacked) =
      if living && !stacked then [(.ghan, "nikAya")] else [(.ac, "nicaya")] := by
  cases living <;> cases stacked <;> rfl

inductive Grasp where
  | ava | ni | pra | pari
  deriving DecidableEq, Repr

def Grasp.pre : Grasp → B051.Preverb
  | .ava => .ava | .ni => .ni | .pra => .pra | .pari => .pari

def Grasp.special : Grasp → B051.Sense
  | .ava | .ni => .curse | .pra => .desireToObtain | .pari => .sacrifice

inductive RiceRoot where | vrNy | vrNg deriving DecidableEq, Repr
inductive UdRoot where | shri | yu | puu | dru deriving DecidableEq, Repr
inductive AaRoot where | ru | plu deriving DecidableEq, Repr

inductive Item where
  | ci (reading : Collect)
  | grah (preverb : Grasp) (special : Bool)
  | rice (root : RiceRoot) (special : Bool)
  | ud (root : UdRoot)
  | aa (root : AaRoot)
  deriving DecidableEq, Repr

def slp (s : String) : String :=
  String.mk (s.toList.map fun c => match c with
    | 'ś' => 'S' | 'ā' => 'A' | _ => c)

def attach (p : B051.Preverb) (r : B051.Root) (a : B051.Affix) (root : String) :
    String :=
  match p with
  | .ni =>
    let extend := (r = .vrNy ∨ r = .vrNg) ∧ a = .ghan
    (if extend then B150.lengthen "ni" else "ni") ++ root
  | .ud =>
    match r with
    | .shri => "ucC" ++ root.drop 1
    | .puu => "ut" ++ root
    | _ => "ud" ++ root
  | .pra => "pra" ++ root
  | .ava => "ava" ++ root
  | .pari => "pari" ++ root
  | .aa => "A" ++ root
  | _ => root

def prefixed (r : B051.Root) (p : B051.Preverb) (s : B051.Sense) : List Outcome :=
  (B051.choices r p s).filterMap fun a =>
    (B051.render r a).map fun root => (a, attach p r a (slp root))

def derive : Item → List Outcome
  | .ci c => collect c
  | .grah p b => prefixed .grah p.pre (if b then p.special else .ordinary)
  | .rice r b => prefixed (if r = .vrNy then .vrNy else .vrNg) .ni
      (if b then .wildRice else .ordinary)
  | .ud v => prefixed (match v with
      | .shri => .shri | .yu => .yu | .puu => .puu | .dru => .dru) .ud .ordinary
  | .aa v => prefixed (if v = .ru then .ru else .plu) .aa .ordinary

-- coverage: 3.3.45 | grah_switch | The curse reading switches from ap to ghañ with both ava and ni.
-- coverage: 3.3.46 | grah_switch | The special pra reading of desire to obtain gives pragrāha against pragraha.
-- coverage: 3.3.47 | grah_switch | The sacrifice reading of pari-grah gives parigrāha against parigraha.
theorem grah_switch (p : Grasp) (b : Bool) :
    derive (.grah p b) = [(if b then .ghan else .ap,
      (match p with | .ava => "ava" | .ni => "ni" | .pra => "pra" | .pari => "pari")
        ++ (if b then "grAha" else "graha"))] := by
  cases p <;> cases b <;> rfl

-- coverage: 3.3.48 | rice_pair | Both vṛ roots yield nīvāra with the wild rice condition and nivara before gender formation otherwise.
-- coverage: 6.3.122 | rice_pair | Add the Nyāsa's preverb lengthening in the grain example to the restricted preverb inventory.
-- connects: Panini.Batch.B051 | Panini.Batch.B150 | rice_pair | Affix selection under ni conditions the attested additional preverb lengthening for vṛ.
theorem rice_pair (v : RiceRoot) (b : Bool) :
    derive (.rice v b) =
      (if b then [(.ghan, "nIvAra")] else [(.ap, "nivara")]) ∧
    B150.forms "ni" (.ghan "vAra") B150.preverb = ["ni"] := by
  cases v <;> cases b <;> exact ⟨rfl, rfl⟩

-- coverage: 3.3.49 | simple_ud | After single ud realize the four ghañ forms with their supplied preverb junctions.
-- coverage: 3.3.50 | simple_ud | The two ā roots permit both grades in opposite output orders reflecting different defaults.
theorem simple_ud :
    ([UdRoot.shri, .yu, .puu, .dru].flatMap fun u => derive (.ud u)) =
      [(.ghan, "ucCrAya"), (.ghan, "udyAva"), (.ghan, "utpAva"), (.ghan, "uddrAva")] ∧
    derive (.aa .ru) = [(.ghan, "ArAva"), (.ap, "Arava")] ∧
    derive (.aa .plu) = [(.ap, "Aplava"), (.ghan, "AplAva")] := by decide

def dictionary : List Item :=
  [.ci (.picking true false), .ci (.picking true true), .ci (.picking false false),
   .ci (.picking false true), .ci .residence, .ci .altar, .ci .body,
   .ci .heaping, .ci .multitude, .ci (.association true false),
   .ci (.association true true), .ci (.association false false),
   .ci (.association false true),
   .grah .ava true, .grah .ava false, .grah .ni true, .grah .ni false,
   .grah .pra true, .grah .pra false, .grah .pari true, .grah .pari false,
   .rice .vrNy true, .rice .vrNy false, .rice .vrNg true, .rice .vrNg false,
   .ud .shri, .ud .yu, .ud .puu, .ud .dru, .aa .ru, .aa .plu]

theorem exhaustive (x : Item) : x ∈ dictionary := by
  cases x with
  | ci c =>
    cases c with
    | picking a b | association a b => cases a <;> cases b <;> decide
    | _ => decide
  | grah p b => cases p <;> cases b <;> decide
  | rice r b => cases r <;> cases b <;> decide
  | ud r => cases r <;> decide
  | aa r => cases r <;> decide

/-- A local ending diagnostic. Its success is asserted only on outputs
in this dictionary. In particular the short -aya outputs here all come
from ci. The long ā of a preverb is never consulted. -/
def suffix (w : String) : B051.Affix :=
  match w.toList.reverse with
  | 'a' :: _ :: 'A' :: _ => .ghan
  | 'a' :: 'y' :: 'a' :: _ => .ac
  | _ => .ap

private def checked (x : Item) : Bool :=
  !(derive x).isEmpty && (derive x).all fun out => suffix out.2 == out.1

private theorem all_checked : dictionary.all checked = true := by decide

theorem recover_suffix (x : Item) :
    derive x ≠ [] ∧ ∀ a w, (a, w) ∈ derive x → suffix w = a := by
  have h := List.all_eq_true.mp all_checked x (exhaustive x)
  simp only [checked, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  constructor
  · intro he
    simp [he] at h
  · exact fun a w hw => h.2 (a, w) hw

def parse (w : String) : List Item :=
  dictionary.filter fun x => (suffix w, w) ∈ derive x

theorem parse_iff (w : String) (x : Item) :
    x ∈ parse w ↔ ∃ a, (a, w) ∈ derive x := by
  simp only [parse, List.mem_filter, exhaustive x, true_and, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨a, h⟩
    rwa [(recover_suffix x).2 a w h]

/-- An affix is identifiable from a generated word even when the
underlying root or sense cannot be recovered uniquely. -/
theorem same_affix (x y : Item) (a b : B051.Affix) (w : String)
    (hx : (a, w) ∈ derive x) (hy : (b, w) ∈ derive y) : a = b :=
  ((recover_suffix x).2 a w hx).symm.trans ((recover_suffix y).2 b w hy)

-- coverage: 3.3.41 | ci_inverses | Residence and heaping share nikāya with the animate association, while the altar and body forms remain separate.
-- coverage: 3.3.42 | ci_inverses | Each excluded association remains a possible reading of nicaya together with simple multitude.
theorem ci_inverses :
    parse "nikAya" = [.ci .residence, .ci .heaping, .ci (.association true false)] ∧
    parse "nicaya" = [.ci .multitude, .ci (.association true true),
      .ci (.association false false), .ci (.association false true)] ∧
    parse "AkAya" = [.ci .altar] ∧ parse "kAya" = [.ci .body] ∧
    parse "pracAya" = [.ci (.picking true false)] ∧ parse "nicAya" = [] := by decide

theorem further_inverses :
    parse "nIvAra" = [.rice .vrNy true, .rice .vrNg true] ∧
    parse "nivAra" = [] ∧ parse "nIvara" = [] ∧
    parse "parigrAha" = [.grah .pari true] ∧
    parse "ArAva" = [.aa .ru] ∧ parse "Arava" = [.aa .ru] ∧
    suffix "ArAva" ≠ suffix "Arava" := by decide

example :
    reciprocalForms .call .action .feminine [(3, 7), (4, 5), (7, 3)] =
      ["vyAvakroSI"] ∧
    reciprocalForms .call .action .feminine [(3, 7), (4, 5), (7, 4)] = [] ∧
    reciprocalForms .call .action .feminine [(3, 3), (3, 3)] = [] ∧
    reciprocalForms .call .participant .feminine [(3, 7), (7, 3)] = [] ∧
    samForms .dru (.action []) = ["sandrAva"] ∧
    samForms .dru (.action [true, false]) = ["sandrAva"] ∧
    samForms .dru (.action [true, true]) = ["sAndrAviRa"] := by decide

end Panini.Derivation.GhanVariants
