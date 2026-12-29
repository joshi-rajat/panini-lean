import Panini.Batch.B076
import Panini.Batch.B078
import Panini.Batch.B084
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B173
import Panini.Batch.B177
import Panini.Derivation.AngaChange
import Panini.Derivation.AffixDisappearances
import Panini.Grammar.Phonemes
import Panini.Grammar.VowelJunction

/-!
# Successive place derivatives and the information in their forms

Take a licensed śaiṣika relation with no further exception, and supply
the region, segmentation, intended referent and territorial status.
We follow the Kāśikā examples on 4.2.76 and 4.2.119–131. We vary some
features counterfactually to test the exact conditions, without claiming
extra historical places or alternative genders for the attested names.

* https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/द्वितीयः_पादः
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.44.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.13.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.119.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.120.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.121.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.122.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.123.htm

The spellings are unaccented. The final words are at pause. SLP is
used for the sound-sensitive operations, IAST for towns and outputs.
The affix interpreter is restricted to the vowel-final examples below.
-/

namespace Panini.Derivation.EasternTowns

open Batch Grammar
open B076 (Region)
open B078 (Affix Area Stem Territory NumberUse)
open B063 (Count)

/-- No tacit conversion from a letter sequence that the sound parser rejects. -/
def iast (cs : Stem) := (Phonemes.slpToIAST? (String.mk cs)).toList

/-- Use the Nyāsa on 4.2.119, which explicitly applies 7.4.13 after
the k replacement of ṭh. Reuse only B177's vowel operation and retain
the history of ṭhañ. The input here is already graded. -/
def afterTha (b : Stem) (suffix : Stem) : List String :=
  let shorten := fun (front : Stem) (v : B177.Vowel) =>
    (iast front.reverse).flatMap fun l => (iast suffix).map fun r =>
      l ++ (B177.shortAn v).sound ++ r
  match b.reverse, suffix with
  | 'u' :: front, 'k' :: _ => shorten front .u
  | 'U' :: front, 'k' :: _ => shorten front .uu
  | _, _ => iast (b ++ suffix)

/-- For our ṭhañ inputs 7.3.51 gives k and the final vowel surfaces
as short u. Before aṇ or vuñ the u is graded to o and undergoes
an internal vowel junction. Kan preserves the base without vṛddhi. -/
def assemble (w : Stem) (a : Affix) : List String :=
  let marker : B170.Marker := match a with
    | .vuY | .ThaY => .nyit
    | .aN => .nit
    | _ => .plain
  let b := B170.strengthen (.taddhita marker false) w
  match a with
  | .ThaY =>
    if w.getLast? ∈ [some 'u', some 'U'] then
      afterTha b (B173.thaSuffix (String.mk w) "" ['W', 'a'])
    else []
  | .kan => iast (b ++ ['k', 'a'])
  | .cha => iast (B158.aiEdit (.tad .other) b ++ B159.expandInitial ['C','a'])
  | .aN | .vuY =>
    let tail := if a = .aN then ['a'] else B159.glideAffix true ['v','u']
    if b.getLast? ∈ [some 'u', some 'U'] then
      let changed := B158.uEdit (.tad .other) b
      if changed.getLast? = some 'o' then
        (iast changed.dropLast).flatMap fun l =>
          (iast tail.tail).flatMap fun r => VowelJunction.surfaces l .internal false .o .a r
      else []
    else iast (B158.aiEdit (.tad .other) b ++ tail)
  | _ => []

def inflect (g : Paradigm.Gender) (n : Count) (w : String) : List String :=
  match w.toList.reverse with
  | 'a' :: cs => Paradigm.forms (String.mk cs.reverse) g .nom n
  | _ => []

def render (w : String) (choices : List Affix) (n : Count := .sg) :=
  (choices.flatMap (assemble w.toList)).flatMap (inflect .masc n)

def places (w : String) (a : Area) (desert : Bool := false) (n : Count := .sg) :=
  render w (B078.landscape w.toList a desert) n

/-- Isolate the u-final layer of selection. The only possible difference
between the two place readings is failure of the eastern vṛddha test. -/
-- coverage: 4.2.119 | final_u_split | The non-eastern place reading accepts both quantities without a vṛddha test.
-- coverage: 4.2.120 | final_u_split | Exactly a failed eastern vṛddha test makes the two u-final suffix lists differ.
theorem final_u_split (w : Stem) (h : w.getLast? ∈ [some 'u', some 'U']) :
    B078.uForm w .otherPlace = [.ThaY] ∧
    B078.uForm w .eastern =
      (if B078.vrddha w .eastern then [.ThaY] else [.aN]) := by
  cases hv : B078.vrddha w .eastern <;> simp [B078.uForm, B078.basic, h, hv]

-- coverage: 7.4.13 | quantity_lost | Before the k replacing ṭh, final u and ū lose their contrast for arbitrary identical graded prefixes.
-- connects: Panini.Batch.B173 | Panini.Batch.B177 | quantity_lost | The original final controls ṭh substitution, whose output conditions shortening.
theorem quantity_lost (raw graded : Stem) :
    afterTha (graded ++ ['U']) (B173.thaSuffix (String.mk (raw ++ ['U'])) "" ['W','a']) =
    afterTha (graded ++ ['u']) (B173.thaSuffix (String.mk (raw ++ ['u'])) "" ['W','a']) := by
  simp [B173.thaSuffix, B173.kEndings, afterTha, B177.shortAn]

-- coverage: 4.2.119 | nisada | On the Nyāsa's non-eastern long-ū input ṭhañ surfaces with short u and k.
theorem nisada :
    places "nizAdakarzU" .otherPlace = ["naiṣādakarṣukaḥ"] ∧
    places "nizAdakarzU" .otherPlace = places "nizAdakarzu" .otherPlace := by decide

-- coverage: 7.3.51 | vastu_contrast | Nāpita-vāstu retains u before k while the non-vṛddha eastern Malla-vāstu takes aṇ.
-- connects: Panini.Batch.B078 | Panini.Batch.B173 | vastu_contrast | Regional qualification determines whether ṭh is replaced by k.
-- connects: Panini.Batch.B158 | Panini.Grammar.VowelJunction | vastu_contrast | The aṇ alternative grades final u to o before the change to av.
theorem vastu_contrast :
    places "nApitavAstu" .eastern = ["nāpitavāstukaḥ"] ∧
    places "mallavAstu" .eastern = ["māllavāstavaḥ"] ∧
    places "mallavAstu" .otherPlace = ["māllavāstukaḥ"] ∧
    places "pawu" .nonPlace false .pl = ["pāṭavāḥ"] := by decide

def sharedGrounds (w : Stem) (d : Bool) : Bool :=
  decide (d = true ∨ B078.upadha w = some 'y' ∨ "prasTa".toList <:+ w ∨
      "pura".toList <:+ w ∨ "vaha".toList <:+ w)

def eastGrounds (w : Stem) : Bool :=
  decide (B078.upadha w = some 'r' ∨ w.getLast? = some 'I')

def finalU (w : Stem) := decide (w.getLast? ∈ [some 'u', some 'U'])

private theorem landscape_lists (w : Stem) (d : Bool) :
    B078.landscape w .eastern d =
      (if B078.vrddha w .eastern then
        if sharedGrounds w d || eastGrounds w then [.vuY]
        else if finalU w then [.ThaY] else [.cha]
       else [.aN]) ∧
    B078.landscape w .otherPlace d =
      (if B078.vrddha w .otherPlace && sharedGrounds w d then [.vuY]
       else if finalU w then [.ThaY]
       else if B078.vrddha w .otherPlace then [.cha] else [.aN]) := by
  cases he : B078.vrddha w .eastern <;>
    simp [B078.landscape, B078.uForm, B078.basic, he, sharedGrounds,
      eastGrounds, finalU, or_assoc]

/-- A region switch can qualify a place as vṛddha, narrow the u-final
rule, or introduce an additional ground for vuñ. This characterizes
precisely when the switch is visible in the selected suffix, for arbitrary
sound sequences in the landscape fragment. -/
-- coverage: 4.2.120 | distinguish_region | If neither vṛddha test succeeds, region is visible precisely on final u or ū.
-- coverage: 4.2.123 | distinguish_region | If the stem already qualifies as vṛddha, only unmasked r or ī conditions make the region visible in the suffix.
theorem distinguish_region (w : Stem) (d : Bool) :
    B078.landscape w .eastern d ≠ B078.landscape w .otherPlace d ↔
      (if B078.vrddha w .otherPlace then
         sharedGrounds w d = false ∧ eastGrounds w = true
       else if B078.vrddha w .eastern then
         sharedGrounds w d = true ∨ eastGrounds w = true ∨ finalU w = false
       else finalU w = true) := by
  have incl : B078.vrddha w .otherPlace = true → B078.vrddha w .eastern = true := by
    simp only [B078.vrddha, decide_eq_true_eq]
    rintro (h|⟨h,_⟩)
    · exact .inl h
    · contradiction
  rw [(landscape_lists w d).1, (landscape_lists w d).2]
  revert incl
  cases B078.vrddha w .otherPlace <;> cases B078.vrddha w .eastern <;>
    cases sharedGrounds w d <;> cases eastGrounds w <;> cases finalU w <;> decide

/-- A pura ending already suffices for vuñ outside the east.
Inside the east it additionally has the requisite penultimate r. -/
-- coverage: 4.2.122 | pura_overlap | A vṛddha place name in pura qualifies by its ending in both regions.
-- coverage: 4.2.123 | pura_overlap | The penultimate r ground on that same word adds no new form in the east.
theorem pura_overlap (p : Stem) (h : ∀ a : Area, a ≠ .nonPlace →
    B078.vrddha (p ++ "pura".toList) a = true) :
    B078.upadha (p ++ "pura".toList) = some 'r' ∧
    B078.landscape (p ++ "pura".toList) .otherPlace false = [.vuY] ∧
    B078.landscape (p ++ "pura".toList) .eastern false = [.vuY] := by
  have eq : p ++ "pura".toList = (p ++ ['p','u']) ++ ['r','a'] := by
    rw [List.append_assoc]
    rfl
  exact ⟨by rw [eq, B078.penultimate],
    B078.threeEndings p _ _ _ (by decide) (h _ (by decide)) (by decide),
    B078.easternRorI _ _ (h _ (by decide)) (.inl ⟨_, _, eq⟩)⟩

-- coverage: 4.2.121 | landscape_words | Desert denotation and penultimate y each displace cha on the selected vṛddha names.
-- coverage: 4.2.122 | landscape_words | The three qualifying endings in non-eastern place readings.
-- coverage: 4.2.123 | landscape_words | The penultimate r of Pāṭaliputra selects vuñ in the east with a masculine plural output.
-- connects: Panini.Batch.B078 | Panini.Batch.B159 | landscape_words | The same stems take expanded vuñ or cha depending on place and denotation.
theorem landscape_words :
    places "ErAvata" .otherPlace true = ["airāvatakaḥ"] ∧
    places "ErAvata" .otherPlace false = ["airāvatīyaḥ"] ∧
    places "sANkASya" .otherPlace = ["sāṅkāśyakaḥ"] ∧
    places "mAlAprasTa" .otherPlace = ["mālāprasthakaḥ"] ∧
    places "nAndIpura" .otherPlace = ["nāndīpurakaḥ"] ∧
    places "pEluvaha" .otherPlace = ["pailuvahakaḥ"] ∧
    places "pAwaliputra" .eastern false .pl = ["pāṭaliputrakāḥ"] := by decide


/-! ## From a founder to a town, then to its derivative

Kakanda and Makanda are the eastern examples. Dattāmitra supplies the
Sauvīra contrast. The region is the same in both stages. For the second
stage no other village, country or proper-name exception is active.
The inner aṇ and añ differ in their markers but have the same spelling.
-/

inductive Founder where
  | kakanda | makanda | dattamitra
  deriving DecidableEq, Repr

def Founder.name : Founder → String
  | .kakanda => "kakanda" | .makanda => "makanda" | .dattamitra => "dattāmitra"

def Founder.front : Founder → String
  | .kakanda => "kākand" | .makanda => "mākand" | .dattamitra => "dāttāmitr"

structure Context where
  region : Region
  feminine : Bool
  deriving DecidableEq

def Context.area (c : Context) : Area :=
  if c.region = .east then .eastern else .otherPlace

def Context.site (c : Context) := B076.Site.town c.region c.feminine

def towns (f : Founder) (c : Context) := B076.forms f.name c.site

/-- Preserve both affix decisions and the intermediate place name.
Phonemes transcribes this IAST name into individual sounds before the
penultimate and final sound tests. -/
structure History where
  inner : B076.Plan
  town : String
  outer : Affix
  word : String
  deriving DecidableEq

def histories (f : Founder) (c : Context) : List History :=
  (B076.plans f.name c.site).flatMap fun p =>
    let town := B076.realize f.name c.site p
    (Phonemes.iastToSLP town).flatMap fun w =>
      (B078.landscape w.toList c.area false).flatMap fun a =>
        (render w [a]).map fun word => ⟨p, town, a, word⟩

def descendants (c : Context) (f : Founder) := (histories f c).map History.word

def takesVun (c : Context) (f : Founder) : Bool :=
  decide (c.region = .east) && (c.feminine || decide (f = .dattamitra))

-- coverage: 4.2.76 | town_history | The regional feminine añ decision is retained in the input history even when the first spelling agrees with aṇ.
-- coverage: 4.2.123 | town_history | Final ī and penultimate r are computed on the output of town formation, and both are restricted to the east.
-- connects: Panini.Batch.B076 | Panini.Batch.B078 | town_history | The generated place name is the actual input to the second suffix decision in the same region.
-- connects: Panini.Grammar.Phonemes | Panini.Batch.B078 | town_history | Transcribe each intermediate IAST name before testing the region-dependent sounds.
theorem town_history (f : Founder) (c : Context) :
    let inner := if c.feminine && decide (c.region ≠ .elsewhere)
                 then B076.Affix.aNj else .aN
    let town := f.front ++ (if c.feminine then "ī" else "a")
    let a := if takesVun c f then Affix.vuY else .cha
    let w := f.front ++ (if takesVun c f then "akaḥ" else "īyaḥ")
    towns f c = [town] ∧ histories f c = [⟨.add inner, town, a, w⟩] := by
  rcases c with ⟨r,g⟩
  cases f <;> cases r <;> cases g <;> exact ⟨rfl,rfl⟩

theorem outer_word (f : Founder) (c : Context) :
    descendants c f = [f.front ++ (if takesVun c f then "akaḥ" else "īyaḥ")] := by
  rw [descendants, (town_history f c).2]
  rfl

theorem outer_eq (c d : Context) (f : Founder) :
    descendants c f = descendants d f ↔ takesVun c f = takesVun d f := by
  rw [outer_word, outer_word]
  cases takesVun c f <;> cases takesVun d f <;> cases f <;> decide

/-- The second stage can reveal the eastern reading although no
first-stage spelling reveals it. Outside the east the second stage also
forgets the gender of the place. -/
theorem recover_context (c d : Context) :
    descendants c = descendants d ↔
      (c.region = .east ↔ d.region = .east) ∧
      (c.region = .east → c.feminine = d.feminine) := by
  constructor
  · intro h
    have r := (outer_eq c d .dattamitra).1 (congrFun h _)
    have g := (outer_eq c d .kakanda).1 (congrFun h _)
    simp [takesVun] at r g
    refine ⟨r, fun h => ?_⟩
    simpa [h, r.mp h] using g
  · rintro ⟨h,t⟩
    funext f
    apply (outer_eq c d f).2
    by_cases he : c.region = .east
    · simp [takesVun, he, h.mp he, t he]
    · simp [takesVun, he, mt h.mpr he]

theorem founder_examples :
    towns .kakanda ⟨.east, true⟩ = ["kākandī"] ∧
    descendants ⟨.east, true⟩ .kakanda = ["kākandakaḥ"] ∧
    descendants ⟨.east, true⟩ .makanda = ["mākandakaḥ"] ∧
    towns .dattamitra ⟨.sauvira, true⟩ = ["dāttāmitrī"] ∧
    descendants ⟨.sauvira, true⟩ .dattamitra = ["dāttāmitrīyaḥ"] := by decide


/-! ## Compounds and common nouns

On the agni example we fuse the two a sounds in the place name while
keeping the members for the suffix decision. We do not use the disputed
fourth member of the list in 4.2.126.

For the common nouns we follow the sūtra examples. Nagara here is the
ordinary noun. The lexical extensions for araṇya in the vārttika are
excluded. The ship is feminine, the water neuter and the person masculine.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.126.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.127.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.128.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.129.htm
-/

/-- The first member has pada status. Its final a before a lengthens,
whereas a non-pada internal contact would use pararūpa. -/
def joined := VowelJunction.surfaces "kāṇḍ" .word false .a .a "gni"

def agni (split : Bool) : List String :=
  (joined.flatMap Phonemes.iastToSLP).flatMap fun w =>
    let parts := if split then ["kARqa".toList, "agni".toList] else [w.toList]
    let choices := match B078.compound parts .otherPlace with
      | some a => [a]
      | none => B078.landscape w.toList .otherPlace false
    render w choices

-- coverage: 4.2.126 | agni_split | Only a real second member agni gets the compound vuñ, despite the same post-sandhi place name.
-- connects: Panini.Grammar.VowelJunction | Panini.Batch.B078 | agni_split | The a-a junction supplies a shared audible base while constituent history controls the derivative.
theorem agni_split :
    joined = ["kāṇḍāgni"] ∧ agni true = ["kāṇḍāgnakaḥ"] ∧ agni false = ["kāṇḍāgnīyaḥ"] ∧
    render "dArukacCa" (B078.compound ["dAru".toList, "kacCa".toList]
      .otherPlace).toList = ["dārukacchakaḥ"] := by decide

open B078 (Evaluation Referent)

/-- The gaṇa may supply vuñ. Otherwise retain the ordinary aṇ on
samudra and nagara. We consult only the human rule on araṇya. -/
def common (w : String) (r : Referent) (e : Evaluation) : List String :=
  let choices := match B078.lexical w.toList .nonPlace r e with
    | some a => [a]
    | none => if w = "araRya" then [] else B078.basic w.toList .nonPlace
  choices.flatMap (assemble w.toList)

def shipForm (w : String) : List String :=
  (Phonemes.iastToSLP w).flatMap fun s =>
    match s.toList.reverse with
    | 'a' :: 'k' :: 'a' :: rest =>
      (B173.feminine (String.mk rest.reverse) .simple).filterMap Phonemes.slpToIAST?
    | _ => []

def sea (r : Referent) : List String :=
  (common "samudra" r .neutral).flatMap fun stem =>
    match r with
    | .human => inflect .masc .sg stem
    | .ship => shipForm stem
    | .other => inflect .neuter .sg stem

-- coverage: 4.2.127 | sea_words | Samudra takes vuñ for a human and a ship, falling back to aṇ for water.
-- coverage: 7.3.44 | sea_words | A shared sāmudraka becomes sāmudrikā under direct feminine āp.
-- connects: Panini.Batch.B078 | Panini.Batch.B173 | sea_words | The ship reading feeds the vuñ derivative to the feminine pre-k alternation.
theorem sea_words :
    common "samudra" .human .neutral = ["sāmudraka"] ∧
    common "samudra" .ship .neutral = ["sāmudraka"] ∧
    sea .human = ["sāmudrakaḥ"] ∧ sea .ship = ["sāmudrikā"] ∧
    sea .other = ["sāmudram"] := by decide

theorem sea_recovery (r t : Referent) :
    (common "samudra" r .neutral = common "samudra" t .neutral ↔
      (r = .other ↔ t = .other)) ∧
    (sea r = sea t ↔ r = t) := by
  cases r <;> cases t <;> decide

def citizen (e : Evaluation) := (common "nagara" .human e).flatMap (inflect .masc .sg)

-- coverage: 4.2.128 | citizen_iff | The same derivative nāgarakaḥ expresses either censure or expertise. Neutrality is audible.
theorem citizen_iff (e t : Evaluation) :
    citizen e = (if e = .neutral then ["nāgaraḥ"] else ["nāgarakaḥ"]) ∧
    (citizen e = citizen t ↔ (e = .neutral ↔ t = .neutral)) := by
  cases e <;> cases t <;> decide

-- coverage: 4.2.129 | forest_human | In the sūtra-only reading, the human restriction is necessary and sufficient for this āraṇyaka derivative.
theorem forest_human (r : Referent) (e : Evaluation) :
    (common "araRya" r e).flatMap (inflect .masc .sg) =
      (if r = .human then ["āraṇyakaḥ"] else []) := by
  cases r <;> cases e <;> decide


/-! ## Janapadas and the comparison with their rulers

The lexical number of a territorial name is distinct from both the
inflection of a particular derivative and a plural formed only incidentally.
For the village control we exclude Vāhīka and other independent triggers.
The Yugandhara example uses the attested alternatives without the separate
Kacchādi question on Kuru.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.124.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.125.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.130.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.131.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.100.htm
-/

/-- The area field does not affect the four country examples, as shown
below. Here .otherPlace is the reference setting. -/
def district (w : String) (k : Territory) (n : NumberUse) : List String :=
  render w (B078.country w.toList .otherPlace k n)

-- coverage: 4.2.124 | boundary | Śyāmāyana as a boundary country takes vuñ independently of number. The ordinary village control retains cha.
-- coverage: 4.2.125 | boundary | Aṅga distinguishes lexical from incidental plurals at the actual derivative.
theorem boundary (k : Territory) (n : NumberUse) :
    district "SyAmAyana" k n =
      (if k = .village then ["śyāmāyanīyaḥ"] else ["śyāmāyanakaḥ"]) ∧
    district "aNga" k n =
      (if k ≠ .village ∧ n = .lexicalPlural then ["āṅgakaḥ"] else ["āṅgaḥ"]) := by
  cases k <;> cases n <;> decide

-- coverage: 4.2.130 | yugandhara | Optional vuñ in place of the lexical-plural requirement keeps aṇ as an alternative.
theorem yugandhara :
    B078.district "yuganDara".toList .otherPlace .country .lexicalPlural = [.vuY] ∧
    district "yuganDara" .country .lexicalPlural = ["yaugandharakaḥ", "yaugandharaḥ"] := by
  decide

open B084 (Country)

/-- Construct the unaccented nominative plural used in the equality test.
Vṛji follows the short-i paradigm. -/
def plural (l : Country) : List String :=
  match l.stem.toList.reverse with
  | 'i' :: front => AngaChange.decline (String.mk front.reverse) .masc .pl
  | _ => inflect .masc .pl l.stem

def territoryWords (l : Country) :=
  (Phonemes.iastToSLP l.stem).flatMap fun w => district w .country .lexicalPlural

theorem area_irrelevant (l : Country) :
    (Phonemes.iastToSLP l.stem).flatMap (fun w =>
      render w (B078.country w.toList .eastern .country .lexicalPlural)) =
    territoryWords l := by
  cases l <;> rfl

def territorialPlan (p : B084.Plan) :=
  (B084.simpleStem p).toList.flatMap (inflect .masc .sg)

/-- The ruler stems for comparison in the singular are supplied as
in the commentary. Each is vṛddha, hence the comparison with prior cha. -/
def royal : Country → String
  | .«aṅga» => "āṅga" | .«vaṅga» => "vāṅga"
  | .madra => "mādra" | .«vṛji» => "vārjya"

/-- The devotion relation is given. The subject must be a ruler and
its plural (supplied here) must agree for the transfer to be audible. -/
def devotion (l : Country) (ruler : Bool) (pl : String) : List String :=
  (B084.devotion {devotion := [royal l]} .nom .gen (royal l)
    (.regional l ruler pl) .cha).toList.flatMap territorialPlan

-- coverage: 4.2.131 | plan_agreement | Kan retains the original Madra and Vṛji vowel grades in the two independent derivations.
-- connects: Panini.Batch.B078 | Panini.Batch.B084 | plan_agreement | Computing the district affix and realizing it independently agrees with the four territorial transfer plans.
-- connects: Panini.Batch.B084 | Panini.Derivation.AngaChange | plan_agreement | Vṛji's plural for the transfer test agrees with the computed short-i plural.
theorem plan_agreement (l : Country) :
    plural l = [l.plural] ∧
    territoryWords l = territorialPlan l.plan ∧
    territoryWords l ≠ territorialPlan (B084.attach (royal l) .cha) := by
  cases l <;> decide

theorem four_countries :
    territoryWords .«aṅga» = ["āṅgakaḥ"] ∧ territoryWords .«vaṅga» = ["vāṅgakaḥ"] ∧
    territoryWords .madra = ["madrakaḥ"] ∧ territoryWords .«vṛji» = ["vṛjikaḥ"] := by
  decide

-- coverage: 4.3.100 | transfer_iff | Under the indicated devotion relation the country word reappears exactly for a ruler agreeing in the generated nominative plural.
-- connects: Panini.Batch.B078 | Panini.Batch.B084 | transfer_iff | A lexical country choice and a transfer through the ruler relation converge exactly under plural agreement.
theorem transfer_iff (l : Country) (ruler : Bool) (pl : String) :
    devotion l ruler pl = territoryWords l ↔ ruler = true ∧ pl ∈ plural l := by
  obtain ⟨hp, hw, hn⟩ := plan_agreement l
  rw [devotion, B084.devotion, B084.ruler_transfer, hp, List.mem_singleton]
  split
  · rename_i h
    simp [B084.asya, h, hw]
  · rename_i h
    simp [B084.asya, h, Ne.symm hn]


/-- The transfer also identifies the country uniquely within this sample.
An unsuccessful transfer cannot imitate a *different* country's output. -/
theorem recover_country (l m : Country) (ruler : Bool) (pl : String) :
    devotion l ruler pl = territoryWords m ↔
    l = m ∧ ruler = true ∧ pl ∈ plural l := by
  by_cases same : l = m
  · subst m
    simpa using transfer_iff l ruler pl
  have hn : territoryWords l ≠ territoryWords m ∧
      territorialPlan (B084.attach (royal l) .cha) ≠ territoryWords m := by
    revert same
    cases l <;> cases m <;> decide
  rw [devotion, B084.devotion, B084.ruler_transfer]
  split <;> simp [B084.asya, same, ← (plan_agreement l).2.1, hn.1, hn.2]

/-! ## Supplying the ruler plural through actual luk

For the two overlapping lands in B072 and B084, derive the ruler
nominals with aṇ. We use the nonfeminine descendants' own number.
This is the source of plural agreement given by the Nyāsa on 4.3.100.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.62.htm
The earlier transfer theorem also accepts a supplied plural, so that
Vaṅga, Vṛji and mismatches remain testable independently.
-/

inductive Dynasty where
  | anga | madra
  deriving DecidableEq, Repr

def Dynasty.land : Dynasty → B072.Land
  | .anga => .anga | .madra => .madra

def Dynasty.country : Dynasty → Country
  | .anga => .«aṅga» | .madra => .madra

def Dynasty.count : Count → Nat
  | .sg => 1 | .du => 2 | .pl => 3

def titleStems (d : Dynasty) (n : Count) : List String :=
  let w := d.land.spelling.toList
  (AffixDisappearances.countryForms d.land (Dynasty.count n) .stem .masculine).flatMap
    fun result => match result with
    | .keep .«aṇ» => assemble w .aN
    | .luk .«aṇ» => iast w
    | _ => []

def titles (d : Dynasty) (n : Count) :=
  (titleStems d n).flatMap (inflect .masc n)

def throughRuler (d : Dynasty) :=
  (titles d .pl).flatMap (devotion d.country true)

-- coverage: 2.4.62 | title_agreement | The intrinsic plural loses aṇ for two ruling families, removing initial grade and giving the territorial plural.
-- connects: Panini.Derivation.AffixDisappearances | Panini.Batch.B084 | title_agreement | The transfer's plural agreement holds only at the generated plural, with singular and dual controls.
theorem title_agreement (d : Dynasty) (n : Count) :
    titleStems d n =
      [if n = .pl then d.country.stem else royal d.country] ∧
    (titles d n = plural d.country ↔ n = .pl) := by
  cases d <;> cases n <;> decide

-- coverage: 4.3.100 | through_ruler_iff | Independent inflection of a royal descent form supplies the agreement for base and suffix transfer, with exact country recovery.
-- connects: Panini.Derivation.AffixDisappearances | Panini.Batch.B078 | through_ruler_iff | Plural tadrāja luk predicts which transferred result agrees with an independently generated regional form.
theorem through_ruler_iff (d : Dynasty) (l : Country) :
    throughRuler d = territoryWords l ↔ d.country = l := by
  rw [throughRuler, (title_agreement d .pl).2.mpr rfl, (plan_agreement d.country).1,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, recover_country,
    (plan_agreement d.country).1]
  simp

theorem madra_history :
    titles .madra .sg = ["mādraḥ"] ∧ titles .madra .du = ["mādrau"] ∧
    titles .madra .pl = ["madrāḥ"] ∧ throughRuler .madra = ["madrakaḥ"] ∧
    devotion .madra true "mādrāḥ" = ["mādrīyaḥ"] ∧
    devotion .madra false "madrāḥ" = ["mādrīyaḥ"] := by decide

end Panini.Derivation.EasternTowns
