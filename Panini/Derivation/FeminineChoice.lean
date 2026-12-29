import Panini.Batch.B004
import Panini.Batch.B008
import Panini.Batch.B013
import Panini.Batch.B035
import Panini.Batch.B063
import Panini.Batch.B078
import Panini.Batch.B121
import Panini.Batch.B157
import Panini.Batch.B163
import Panini.Batch.B176
import Panini.Batch.B200
import Panini.Derivation.AgentNouns
import Panini.Derivation.Feminine
import Panini.Derivation.Possessor
import Panini.Derivation.TechnicalNames

/-!
# Reading a feminine form back to its formation

Two distinct sources of bhavat have the same audible stem and obtain
the same feminine suffix. Only the participle receives num there. A
second contrast starts from the same compound in pād and varies the
referent. Here the actual feminine suffix can change, or be absent.
A bare base can still take sup, as in the kinship and numeral examples.

We study the two direct cases without vocative, in ordinary isolated
forms. Supply the lexical reading, grammatical gender and any intended
compound meaning. Only positive feminine derivations are attempted.
An empty list gives no feminine analysis from this fragment. All the
regular examples are outside further competing lexical prescriptions.
Accent, external sandhi and unrelated feminine affixes are excluded.

Kāśikā and the examples of the Laghu-Siddhānta-Kaumudī
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.10.htm
-/

namespace Panini.Derivation.FeminineChoice

open Batch Grammar Integration
open B063 (Stri Gender Referent Base)
open B160 (Direct Count)

/-! ## The two earlier histories and the two feminine citations

Supply the honorific with nasal u as in the tyadādi list. For the
competing participle assume śatṛ already licensed on bhū, active, and
compute the thematic base. Use uk markers only on a non-root source.
In particular a marker on the root does not trigger 4.1.6 here.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.74.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.115.htm
-/

inductive Reading where
  | honor | participle
  deriving DecidableEq, Repr

def taught : Reading → List B008.Phone
  | .honor => [.c (.stop .labial .voicedAsp), B008.oral .a, .c .v, B008.oral .a,
      .c (.stop .dental .voiceless), .v .u .unspecified true]
  | .participle => [.c .sh, B008.oral .a, .c (.stop .dental .voiceless),
      .v .vocalicR .unspecified true]

def domain : Reading → B008.Domain
  | .honor => .otherInstruction
  | .participle => .affix false false

def ukMarker : B008.Phone → Option Char
  | .v .u _ _ => some 'u'
  | .v .vocalicR _ _ => some 'ṛ'
  | .v .vocalicL _ _ => some 'ḷ'
  | _ => none

def markers (d : B008.Domain) (ps : List B008.Phone) : List Char :=
  if d = .root then []
  else ((B008.analyse d ps).flatMap B008.Piece.lost).filterMap ukMarker

def signs (r : Reading) := markers (domain r) (taught r)

def feminineCitation (s : Stri) : List B008.Phone :=
  match s with
  | .ngip => [.c (.stop .velar .nasal), B008.oral .ii, .c (.stop .labial .voiceless)]
  | .tap => [.c (.stop .retroflex .voiceless), B008.oral .aa, .c (.stop .labial .voiceless)]

def residue (s : Stri) := B008.surface (.affix false false) (feminineCitation s)

-- connects: Panini.Batch.B008 | Panini.Batch.B063 | marker_pair | Compute the two earlier uk markers and the sole audible vowel of each following feminine suffix.
-- coverage: 1.3.2 | marker_pair | The supplied nasal vowels of the honorific and of śatṛ contribute the different uk markers.
-- coverage: 1.3.7 | marker_pair | The initial retroflex stop of ṭāp drops.
-- coverage: 1.3.8 | marker_pair | The initial velar nasal of ṅīp and initial ś of śatṛ drop as affix markers.
-- coverage: 1.3.9 | marker_pair | Only ā and ī remain in the two feminine suffixes and only at remains in śatṛ.
theorem marker_pair :
    signs .honor = ['u'] ∧ signs .participle = ['ṛ'] ∧
    B008.surface (domain .participle) (taught .participle) =
      [B008.oral .a,.c (.stop .dental .voiceless)] ∧
    residue .tap = [B008.oral .aa] ∧ residue .ngip = [B008.oral .ii] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def honorPhone : B008.Phone → Option B163.Phone
  | .c (.stop .labial .voicedAsp) => some (.listed .bh)
  | .v .a _ false => some (.listed .a)
  | .c .v => some (.listed .v)
  | .c (.stop .dental .voiceless) => some (.listed .t)
  | _ => none

def theme : List B163.Stem :=
  (B035.vikarana .bhvadi "BU" none .ordinary (.sarva .kartari)).flatMap fun st =>
    if st.sign = .shap ∧ B175.regular st.left .simple B175.sap = ['B','o'] then
      (VowelJunction.surfaces "B" .internal false .o .a "").filterMap Phonemes.readSLP?
    else []

def stems (r : Reading) (feminine : Bool) : List B163.Stem :=
  let audible := B008.surface (domain r) (taught r)
  match r with
  | .honor => (audible.mapM honorPhone).toList
  | .participle =>
    if audible = [B008.oral .a,.c (.stop .dental .voiceless)] then
      if feminine then theme.flatMap fun x => (B163.satr x .shap false false .ngii).map (·.body)
      else theme.map B163.satrStem
    else []

def history (r : Reading) : List B063.Stem :=
  (stems r false).map fun xs => .regular (Nasal.spell xs) (signs r)

-- connects: Panini.Batch.B008 | Panini.Batch.B063 | both_ngip | A distinct, actually deleted uk marker supplies each ṅīp license on the same audible stem.
-- connects: Panini.Batch.B035 | Panini.Batch.B163 | both_ngip | The śap analysis of bhū supplies the theme for the obligatory nasal in its feminine participle.
-- coverage: 4.1.6 | both_ngip | The u-marked honorific and ṛ-marked participle both obtain ṅīp.
-- coverage: 7.1.81 | both_ngip | The participle adds num in the ṅī context after śap.
theorem both_ngip (r : Reading) :
    history r = [.regular "bhavat" (signs r)] ∧
    (history r).flatMap (B063.proposals .feminine) = [.extended "bhavat" .ngip] ∧
    (stems r true).map Nasal.spell = [if r = .honor then "bhavat" else "bhavant"] := by
  cases r <;> exact ⟨rfl,rfl,rfl⟩

-- coverage: 4.1.6 | root_control | A root marker is excluded from the uk test. The unmarked final t alone licenses no ṅīp in the example.
theorem root_control (ps : List B008.Phone) :
    B063.proposals .feminine (.regular "ukhāsrat" (markers .root ps)) = [] ∧
    B063.proposals .feminine (.regular "bhavat" []) = [] := by
  exact ⟨rfl,rfl⟩


/-! ## Direct inflection following the actual proposal

Keep the proposed bare or extended base at sup attachment. On an
extended route the supplied body has already undergone any changes
before the feminine vowel. The earlier Feminine.realize routine needs
only that vowel's identity and the rewritten direct-case ending.
-/

def citation (d : Direct) (n : Count) := (B160.Sup.direct d n).citation

def attached (b : Base) (d : Direct) (n : Count) : Bool :=
  B063.attach (Feminine.row d) (Feminine.column n) b ==
    some (b,.nominal (citation d n))

-- coverage: 4.1.1 | attach_iff | Plain bases and both extensions can proceed to these direct endings. Roots and completed words cannot.
-- coverage: 4.1.2 | attach_iff | The six nominal choices agree with the direct-case citations entering the substitution procedure.
-- connects: Panini.Batch.B063 | Panini.Batch.B160 | attach_iff | Check agreement of attachment and the input to direct substitutions throughout the two rows.
theorem attach_iff (b : Base) (d : Direct) (n : Count) :
    attached b d n ↔ (∃ x, b = .plain x) ∨ (∃ x s, b = .extended x s) := by
  cases b <;> cases d <;> cases n <;> simp [attached,B063.attach,Feminine.row,
    Feminine.column,citation,B160.Sup.citation,B063.sup]

def extended (x body : String) (s : Stri) (d : Direct) (n : Count) : List String :=
  if attached (.extended x s) d n then
    let kind := if s = .tap then B160.Kind.feminineAp else .common
    let final := if residue s = [B008.oral .aa] then "ā" else "ī"
    let noun : B160.Nominal := ⟨(body ++ final).toList,kind,false⟩
    (Feminine.realize s (B160.directEnding noun d n)).map (body ++ ·)
  else []

-- connects: Panini.Batch.B008 | Panini.Batch.B160 | extended_eq | The vowel surviving the actual feminine markers feeds the direct ending decision.
-- connects: Panini.Batch.B063 | Panini.Derivation.Feminine | extended_eq | Preserve the chosen pre-feminine base in the attachment check, including consonant-final inputs.
theorem extended_eq (x body : String) (s : Stri) (d : Direct) (n : Count) :
    extended x body s d n = [body ++ Feminine.tail s d n] := by
  have ha := (attach_iff (.extended x s) d n).mpr (.inr ⟨x,s,rfl⟩)
  have hd := (Feminine.attached body s d n).symm.trans (Feminine.rewrite_eq body s d n)
  rw [Feminine.nominal,Feminine.stem_eq] at hd
  have he := Option.some.inj hd
  have hv : (if residue s = [B008.oral .aa] then "ā" else "ī") =
      Feminine.endingVowel s := by cases s <;> rfl
  rw [extended,if_pos ha]
  simp only [hv]
  change (Feminine.realize s (B160.directEnding
    ⟨(body ++ Feminine.endingVowel s).data,if s = .tap then .feminineAp else .common,false⟩
      d n)).map (body ++ ·) = _
  rw [he,Feminine.realized_cells]
  rfl

inductive Simple where
  | name | crane | maker | staff | fisher | same (r : Reading)
  deriving DecidableEq, Repr

def Simple.inputs : Simple → List B063.Stem
  | .name => [.regular "devadatta" []]
  | .crane => [.regular "kruñc" []]
  | .maker => [.regular "kartṛ" []]
  | .staff => ((Possessor.realize .staff .ini).map
      (fun b => B063.Stem.regular b.text [])).toList
  | .fisher => [.van "dhī"]
  | .same r => history r

def Simple.route : Simple → Stri
  | .name | .crane => .tap
  | _ => .ngip

def Simple.before : Simple → String
  | .name => "devadatta" | .crane => "kruñc" | .maker => "kartṛ"
  | .staff => "daṇḍin" | .fisher => "dhīvar" | .same _ => "bhavat"

def choose (g : Gender) (s : Simple) := s.inputs.flatMap (B063.proposals g)

-- connects: Panini.Derivation.Possessor | Panini.Batch.B063 | choice_eq | The staff derivative in -in and the agent in ṛ choose the same feminine affix.
-- coverage: 4.1.3 | choice_eq | Across this sample a nonempty proposal requires and suffices for feminine input.
-- coverage: 4.1.4 | choice_eq | Both short-a devadatta and consonant-final ajādi kruñc take ṭāp.
-- coverage: 4.1.5 | choice_eq | Kartṛ and daṇḍin give ṅīp.
-- coverage: 4.1.7 | choice_eq | For suffixal van in dhīvan the n changes to r together with ṅīp.
theorem choice_eq (g : Gender) (s : Simple) :
    choose g s = if g = .feminine then [.extended s.before s.route] else [] := by
  cases g <;> cases s <;> first | rfl | rename_i r; cases r <;> rfl


def prepare (s : Simple) (x : String) : List String :=
  match s with
  | .name => (VowelJunction.surfaces (x.dropRight 1) .internal false .a .aa "").map
      (·.dropRight 1)
  | .maker => (VowelJunction.surfaces (x.dropRight 1) .internal false .r .ii "").map
      (·.dropRight 1)
  | .same r => (stems r true).map Nasal.spell
  | _ => [x]

def Simple.body : Simple → String
  | .name => "devadatt" | .maker => "kartr"
  | .same .participle => "bhavant"
  | s => s.before

def simpleWords (g : Gender) (s : Simple) (d : Direct) (n : Count) :=
  (choose g s).flatMap fun
    | .extended x a => (prepare s x).flatMap fun b => extended x b a d n
    | _ => []

-- connects: Panini.Grammar.VowelJunction | Panini.Batch.B063 | simple_eq | The ṭāp and ṅīp choices lead to contraction in devadattā and ṛ to r in kartrī.
-- coverage: 6.1.77 | simple_eq | Final ṛ of kartṛ becomes r before feminine ī in all six cells.
-- coverage: 6.1.101 | simple_eq | Final a of devadatta contracts with the ā of ṭāp before declension.
theorem simple_eq (g : Gender) (s : Simple) (d : Direct) (n : Count) :
    simpleWords g s d n =
      if g = .feminine then [s.body ++ Feminine.tail s.route d n] else [] := by
  have hp : prepare s s.before = [s.body] := by
    cases s <;> first | rfl | rename_i r; cases r <;> rfl
  rw [simpleWords,choice_eq]
  split <;> simp only [List.flatMap_singleton, List.flatMap_nil, hp, extended_eq]

def observed (r : Reading) (d : Direct) (n : Count) :=
  simpleWords .feminine (.same r) d n

def original (r : Reading) : B004.Citation :=
  let audible := (stems r false).flatMap fun xs => (Phonemes.slp xs).toList.map B004.UnitSound.said
  if r = .honor then audible ++ (signs r).map B004.UnitSound.marked else audible

/-- Compare a separate operation on the same underlying nominal.
The lexical u belongs to the honorific itself. The participle has a
marker on the suffix, without a tyadādi marker on the whole nominal. -/
def secondary (r : Reading) :=
  B078.personal (B004.pronounced (original r)) (B004.tyadadi.contains (original r))

-- connects: Panini.Batch.B004 | Panini.Batch.B078 | lexical_effect | Identical audible bhavat supports the two special secondary affixes only on the earlier marked honorific citation.
-- coverage: 1.1.74 | lexical_effect | The tyadādi honorific alone is vṛddha in this pair.
-- coverage: 4.2.115 | lexical_effect | Both special affixes require the honorific source of bhavat.
theorem lexical_effect (r : Reading) :
    B004.pronounced (original r) = "Bavat".toList ∧
    (B004.vrddha (original r) .elsewhere .other ↔ r = .honor) ∧
    secondary r = if r = .honor then [.Thak,.chas] else [.aN] := by
  cases r <;> decide

/-- A prefix test within the image of observed. The complete parser
below also checks the entire word against the computed paradigm. -/
def recognize (w : String) : Option Reading :=
  match w.toList with
  | 'b'::'h'::'a'::'v'::'a'::'n'::'t'::_ => some .participle
  | 'b'::'h'::'a'::'v'::'a'::'t'::_ => some .honor
  | _ => none

-- connects: Panini.Batch.B163 | Panini.Batch.B078 | recover_source | The nasal in the feminine word recovers which source has the independent special secondary choices even without knowing case or number.
theorem recover_source {r : Reading} {d : Direct} {n : Count} {w : String}
    (h : w ∈ observed r d n) :
    recognize w = some r ∧
    (secondary r = [.Thak,.chas] ↔ recognize w = some .honor) := by
  simp only [observed,simple_eq,↓reduceIte,List.mem_singleton] at h
  subst w
  have hrec : recognize (Simple.body (.same r) ++ Feminine.tail (Simple.route (.same r)) d n) =
      some r := by cases r <;> cases d <;> cases n <;> rfl
  rw [hrec,(lexical_effect r).2.2]
  cases r <;> decide

theorem erased_impossible (d : Direct) (n : Count) :
    ¬ ∃ predict : List Base → List String, ∀ r,
      predict ((history r).flatMap (B063.proposals .feminine)) = observed r d n := by
  rintro ⟨predict,h⟩
  have a := h .honor
  have b := h .participle
  rw [(both_ngip .honor).2.1] at a
  rw [(both_ngip .participle).2.1] at b
  have he := a.symm.trans b
  simp only [observed,simple_eq,↓reduceIte] at he
  cases d <;> cases n <;> contradiction


/-! ## A feminine with or without a suffix

The two and three compounds are ordinary bahuvrīhis. The count of
feet is independent of the number of entities described. The verse
reading means that the entity is an ṛc, independently of the text in
which the word occurs. All inputs are outside kumbhapadī. The result
of the a-lopa rule is required before applying 4.1.8–9.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.139.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.140.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.130.htm
-/

inductive Feet where
  | two | three
  deriving DecidableEq, Repr

def Feet.pre : Feet → String
  | .two => "dvi" | .three => "tri"

def footChoices (g : Gender) (p : Feet) (r : Referent) : List Base :=
  (B121.endings [p.pre] .pada {}).flatMap fun last =>
    if last = "pād" then B063.proposals g (.padCompound p.pre r) else []

-- connects: Panini.Batch.B121 | Panini.Batch.B063 | compound_choice | The deletion after a numeral supplies the pād member required for both feminine decisions.
-- coverage: 5.4.140 | compound_choice | After dvi or tri the bahuvrīhi final pāda loses a.
-- coverage: 4.1.8 | compound_choice | Both the bare form and ṅīp are available in the ordinary feminine compound.
-- coverage: 4.1.9 | compound_choice | If the referent is an ṛc only ṭāp is selected.
theorem compound_choice (p : Feet) (r : Referent) :
    B121.endings [p.pre] .pada {} = ["pād"] ∧
    footChoices .feminine p r =
      if r = .rcVerse then [.extended (p.pre ++ "pād") .tap]
      else [.plain (p.pre ++ "pād"), .extended (p.pre ++ "pād") .ngip] := by
  cases p <;> cases r <;> exact ⟨rfl,rfl⟩

def directSlot : Direct → Count → B176.Slot
  | .nom,.sg => .nom | .nom,.du => .nomDual | .nom,.pl => .jas
  | .acc,.sg => .acc | .acc,.du => .accDual | .acc,.pl => .accPlural

/-- In these six cells only śas is weak, so the short stem is needed
only for the accusative plural. Both pause stops are retained after
the loss of nominative s. -/
def bareFoot (p : Feet) (d : Direct) (n : Count) : List String :=
  let e := directSlot d n
  if d = .nom ∧ n = .sg then
    if B126.endingResidue (.p .d) .neither .su [.p .s] = [] then
      (B200.finalStop .dental none).map fun x => p.pre ++ "pā" ++ Possessor.spell x
    else []
  else
    let stem := if e.strong then [p.pre ++ "pAd"] else B157.nominal .sas (.pad p.pre)
    stem.flatMap fun x =>
      (Phonemes.slpToIAST? x).toList.flatMap fun z => Paradigm.pause (z ++ e.sound)

def bareTails : Direct → Count → List String
  | .nom,.sg => ["pād","pāt"]
  | .nom,.pl => ["pādaḥ"]
  | .acc,.sg => ["pādam"]
  | .acc,.pl => ["padaḥ"]
  | _,.du => ["pādau"]

-- connects: Panini.Batch.B176 | Panini.Batch.B157 | bare_forms | Of the six cells only weak śas feeds the bha operation in the bare branch.
-- connects: Panini.Batch.B126 | Panini.Batch.B200 | bare_forms | Loss of nominative s makes final d subject to both stop treatments at pause.
-- coverage: 6.4.130 | bare_forms | Bare pād shortens before śas and stays long in the other direct cells.
-- coverage: 8.4.56 | bare_forms | The bare nominative singular retains both final d and t at pause.
theorem bare_forms (p : Feet) (d : Direct) (n : Count) :
    bareFoot p d n = (bareTails d n).map (p.pre ++ ·) := by
  cases p <;> cases d <;> cases n <;> rfl

def initial (s : Stri) : Sound :=
  if residue s = [B008.oral .ii] then .i else .a

def shorten (p : Feet) (s : Stri) : String :=
  if B013.svadiStatus (p.pre ++ "pād") ⟨initial s,some .p,false⟩ = .bha
  then p.pre ++ "pad" else p.pre ++ "pād"

-- connects: Panini.Batch.B013 | Panini.Batch.B121 | reduced | Both surviving feminine vowels induce bha and the ī branch agrees with the independent samāsānta calculation.
-- coverage: 1.4.18 | reduced | Before either of the two vowel-initial feminine suffixes the non-strong host is bha.
-- coverage: 6.4.130 | reduced | The reduced member is pad before both feminine vowels.
theorem reduced (p : Feet) (s : Stri) :
    B013.svadiStatus (p.pre ++ "pād") ⟨initial s,some .p,false⟩ = .bha ∧
    shorten p s = p.pre ++ "pad" ∧
    (B121.endings [p.pre] .pada {feminine := true}).map (p.pre ++ ·) =
      [p.pre ++ "pād",shorten p .ngip ++ "ī"] := by
  cases p <;> cases s <;> exact ⟨rfl,rfl,rfl⟩

def footWords (p : Feet) (r : Referent) (d : Direct) (n : Count) :=
  (footChoices .feminine p r).flatMap fun
    | .extended x s => extended x (shorten p s) s d n
    | .plain x => if attached (.plain x) d n then bareFoot p d n else []
    | _ => []

-- connects: Panini.Batch.B121 | Panini.Derivation.Feminine | foot_eq | Both outcomes of ordinary eligibility and the exclusive verse reading survive through each of the six inflected cells.
theorem foot_eq (p : Feet) (r : Referent) (d : Direct) (n : Count) :
    footWords p r d n =
      if r = .rcVerse then [p.pre ++ "pad" ++ Feminine.tail .tap d n]
      else (bareTails d n).map (p.pre ++ ·) ++ [p.pre ++ "pad" ++ Feminine.tail .ngip d n] := by
  have h := (attach_iff (.plain (p.pre ++ "pād")) d n).mpr (.inl ⟨_,rfl⟩)
  rw [footWords,(compound_choice p r).2]
  split <;> simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,h,↓reduceIte,
    extended_eq,(reduced p _).2.1,bare_forms]


/-! ## Blocking is compatible with ordinary nominal inflection

For a member of svasrādi take mātṛ in the kinship reading. For the
ṣaṭ prohibition take the cardinal pañcan, restricting use to plural.
The original lexical item is retained until the attachment step.
For nominative mātā use the change to an and the resulting n-final
window in the lexical class.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.94.htm
-/

inductive Exception where
  | mother | five
  deriving DecidableEq, Repr

def Exception.stem : Exception → String
  | .mother => "mātṛ" | .five => TechnicalNames.Entry.five.citation

def Exception.input : Exception → B063.Stem
  | .mother => .regular "mātṛ" []
  | .five => .numeral TechnicalNames.Entry.five.citation

-- connects: Panini.Batch.B063 | Panini.Derivation.TechnicalNames | blocked | The same lexical n-final numeral classified as ṣaṭ proceeds with a bare base.
-- coverage: 4.1.10 | blocked | Both mātṛ and pañcan resist the feminine suffix. The surviving plain bases admit sup.
theorem blocked (e : Exception) (d : Direct) (n : Count) :
    B063.proposals .feminine e.input = [.plain e.stem] ∧
    attached (.plain e.stem) d n = true ∧
    Labels.sat TechnicalNames.Entry.five.analysis = true := by
  refine ⟨?_,(attach_iff ..).mpr (.inl ⟨_,rfl⟩),rfl⟩
  cases e <;> rfl

def mother (d : Direct) (n : Count) : List String :=
  match d,n with
  | .nom,.sg =>
    let a := B164.anang "mAtf".toList ⟨.nom,.sg⟩
    ((B151.nominal .ordinary .su .lexical a.reverse).filterMap
      AgentNouns.nEdge).filterMap Phonemes.slpToIAST?
  | .acc,.pl =>
    (B128.nominal .r .short .shas .fem .ordinary).flatMap fun ending =>
      (Phonemes.slpToIAST? (String.mk ending)).toList.flatMap fun text =>
        Paradigm.pause ("māt" ++ text)
  | _,_ =>
    (B176.decline (.vocalicR "māt") (directSlot d n)).flatMap fun form =>
      Paradigm.pause (form.base ++ form.last ++ form.aug ++ form.ending)

def withoutSuffix (e : Exception) (d : Direct) (n : Count) : List String :=
  (B063.proposals .feminine e.input).flatMap fun b =>
    if b = .plain e.stem ∧ attached b d n then
      match e with
      | .mother => mother d n
      | .five => if n = .pl then
          (TechnicalNames.bareN TechnicalNames.Entry.five.analysis e.stem d false).toList.map
            (fun xs => Nasal.spell (xs.map B163.Phone.listed))
        else []
    else []

def motherWord : Direct → Count → String
  | .nom,.sg => "mātā" | .acc,.sg => "mātaram"
  | _,.du => "mātarau"
  | .nom,.pl => "mātaraḥ" | .acc,.pl => "mātṝḥ"

-- connects: Panini.Batch.B063 | Panini.Batch.B164 | bare_exceptions | Preserved kinship ṛ remains available for an in the nominative singular.
-- connects: Panini.Batch.B128 | Panini.Batch.B176 | bare_exceptions | Mātṛ has guṇa in the strong non-singular nominatives but long ṝ in the feminine accusative plural.
-- connects: Panini.Batch.B063 | Panini.Batch.B185 | bare_exceptions | The bare numeral retains n for attachment. Only after plural luk does final n disappear.
-- coverage: 7.1.94 | bare_exceptions | In mātṛ before nonvocative su, an supplies the n-stem window.
-- coverage: 7.1.22 | bare_exceptions | Both direct plural endings disappear for pañcan.
-- coverage: 8.2.7 | bare_exceptions | Final n loss yields mātā and pañca after the respective ending deletions.
theorem bare_exceptions (d : Direct) (n : Count) :
    withoutSuffix .mother d n = [motherWord d n] ∧
    withoutSuffix .five d n = (if n = .pl then ["pañca"] else []) := by
  cases d <;> cases n <;> exact ⟨rfl,rfl⟩


/-! ## Recovering compound analyses without the meanings or the endings

Read off the first member from the prefix. Recognize the endings
independently of the preceding numeral. A missing case label marks
an actual nominative-accusative ambiguity. -/

inductive Path where
  | bare | ngip | tap
  deriving DecidableEq, Repr

def Path.sense : Path → Referent
  | .tap => .rcVerse
  | _ => .ordinary

structure Observation where
  feet : Feet
  path : Path
  number : Count
  row : Option Direct
  deriving DecidableEq, Repr

def readFoot (w : String) : Option Observation := do
  let p ← match String.mk (w.toList.take 3) with
    | "dvi" => some Feet.two
    | "tri" => some Feet.three
    | _ => none
  match String.mk (w.toList.drop 3) with
  | "pād" | "pāt" => some ⟨p,.bare,.sg,some .nom⟩
  | "pādam" => some ⟨p,.bare,.sg,some .acc⟩
  | "pādau" => some ⟨p,.bare,.du,none⟩
  | "pādaḥ" => some ⟨p,.bare,.pl,some .nom⟩
  | "padaḥ" => some ⟨p,.bare,.pl,some .acc⟩
  | "padī" => some ⟨p,.ngip,.sg,some .nom⟩
  | "padīm" => some ⟨p,.ngip,.sg,some .acc⟩
  | "padyau" => some ⟨p,.ngip,.du,none⟩
  | "padyaḥ" => some ⟨p,.ngip,.pl,some .nom⟩
  | "padīḥ" => some ⟨p,.ngip,.pl,some .acc⟩
  | "padā" => some ⟨p,.tap,.sg,some .nom⟩
  | "padām" => some ⟨p,.tap,.sg,some .acc⟩
  | "pade" => some ⟨p,.tap,.du,none⟩
  | "padāḥ" => some ⟨p,.tap,.pl,none⟩
  | _ => none

def reading (w : String) :=
  (readFoot w).map fun z => (z.feet, z.path.sense, z.number, z.row)

def caseInfo (r : Referent) (d : Direct) (n : Count) :=
  if n = .du ∨ (r = .rcVerse ∧ n = .pl) then none else some d

-- connects: Panini.Batch.B063 | Panini.Derivation.Feminine | read_foot | Both alternatives of the ordinary reading, both pausal stops and the exclusive verse route recover the numeral, denotation and grammatical number.
theorem read_foot (p : Feet) (r : Referent) (d : Direct) (n : Count) :
    ∀ w ∈ footWords p r d n, reading w = some (p,r,n,caseInfo r d n) := by
  rw [foot_eq]
  cases p <;> cases r <;> cases d <;> cases n <;> decide

/-- Complete overlap test after one successful observation. -/
theorem same_foot {p : Feet} {r : Referent} {d : Direct} {n : Count} {w : String}
    (h : w ∈ footWords p r d n) (q : Feet) (t : Referent) (e : Direct) (m : Count) :
    w ∈ footWords q t e m ↔
      p = q ∧ r = t ∧ n = m ∧ (d = e ∨ n = .du ∨ (r = .rcVerse ∧ n = .pl)) := by
  constructor
  · intro k
    have hh := Option.some.inj ((read_foot p r d n w h).symm.trans (read_foot q t e m w k))
    simp only [Prod.mk.injEq] at hh
    obtain ⟨rfl,rfl,rfl,eq⟩ := hh
    refine ⟨rfl,rfl,rfl,?_⟩
    by_cases ha : n = .du ∨ (r = .rcVerse ∧ n = .pl)
    · exact .inr ha
    · left; simpa [caseInfo,ha] using eq
  · rintro ⟨rfl,rfl,rfl,he⟩
    rcases he with rfl | rfl | ⟨rfl,rfl⟩
    · exact h
    · rw [foot_eq] at h ⊢
      cases d <;> cases e <;> exact h
    · rw [foot_eq] at h ⊢
      cases d <;> cases e <;> exact h


/-! ## Inferring all direct slots on the competing bhavat histories -/

def cells : List (Direct × Count) :=
  [Direct.nom,.acc].flatMap fun d => [Count.sg,.du,.pl].map (d,·)

theorem observed_iff (r : Reading) (d : Direct) (n : Count) (w : String) :
    w ∈ observed r d n ↔ w = (Simple.same r).body ++ Feminine.tail .ngip d n := by
  simp [observed,simple_eq,Simple.route]

def parse (w : String) : List (Reading × Direct × Count) :=
  (recognize w).toList.flatMap fun r =>
    (cells.filter fun dn => decide (w ∈ observed r dn.1 dn.2)).map (r,·)

theorem parse_iff (w : String) (r : Reading) (d : Direct) (n : Count) :
    (r,d,n) ∈ parse w ↔ w ∈ observed r d n := by
  have mem : (d,n) ∈ cells := by cases d <;> cases n <;> decide
  constructor
  · intro h
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨c,m⟩,hm,h⟩ := List.mem_map.mp ha
    change (a,c,m) = (r,d,n) at h
    cases h
    exact of_decide_eq_true (List.mem_filter.mp hm).2
  · intro h
    exact List.mem_flatMap.mpr ⟨r,by rw [(recover_source h).1]; simp,
      List.mem_map.mpr ⟨(d,n),List.mem_filter.mpr ⟨mem,decide_eq_true h⟩,rfl⟩⟩

-- connects: Panini.Batch.B163 | Panini.Derivation.Feminine | same_source | Even allowing an unknown case and number, a feminine output determines the earlier source of bhavat. The dual alone preserves both rows.
theorem same_source {w : String} {r : Reading} {d : Direct} {n : Count}
    (h : w ∈ observed r d n) (t : Reading) (e : Direct) (m : Count) :
    (t,e,m) ∈ parse w ↔ r = t ∧ n = m ∧ (d = e ∨ n = .du) := by
  rw [parse_iff]
  by_cases ht : r = t
  · subst t
    rw [observed_iff,(observed_iff ..).mp h,Feminine.cells_eq_iff]
    simp
  · have hn : w ∉ observed t e m := fun k =>
      ht (Option.some.inj ((recover_source h).1.symm.trans (recover_source k).1))
    simp [ht,hn]

example :
    simpleWords .feminine .name .nom .sg = ["devadattā"] ∧
    simpleWords .feminine .crane .nom .sg = ["kruñcā"] ∧
    simpleWords .feminine .maker .nom .sg = ["kartrī"] ∧
    simpleWords .feminine .staff .acc .sg = ["daṇḍinīm"] ∧
    simpleWords .feminine .fisher .nom .pl = ["dhīvaryaḥ"] ∧
    simpleWords .masculine .maker .nom .sg = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example :
    parse "bhavatī" = [(.honor,.nom,.sg)] ∧
    parse "bhavantī" = [(.participle,.nom,.sg)] ∧
    parse "bhavantyau" = [(.participle,.nom,.du),(.participle,.acc,.du)] ∧
    parse "bhavat" = [] ∧ parse "bhavantīyau" = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

example :
    footWords .two .ordinary .nom .sg = ["dvipād","dvipāt","dvipadī"] ∧
    footWords .two .rcVerse .nom .sg = ["dvipadā"] ∧
    footWords .three .ordinary .acc .pl = ["tripadaḥ","tripadīḥ"] ∧
    footWords .three .rcVerse .acc .pl = ["tripadāḥ"] ∧
    reading "tripādī" = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

example :
    withoutSuffix .mother .nom .sg = ["mātā"] ∧
    withoutSuffix .mother .acc .pl = ["mātṝḥ"] ∧
    withoutSuffix .five .nom .pl = ["pañca"] ∧
    withoutSuffix .five .acc .pl = ["pañca"] ∧
    withoutSuffix .five .acc .du = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Derivation.FeminineChoice
