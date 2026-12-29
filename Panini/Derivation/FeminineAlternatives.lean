import Panini.Batch.B008
import Panini.Batch.B032
import Panini.Batch.B065
import Panini.Batch.B121
import Panini.Batch.B197
import Panini.Derivation.Feminine
import Panini.Derivation.FeminineStems
import Panini.Derivation.StemAlternation

/-!
# Feminine choices distinguished by markers, register and inflection

Inputs are analysed, principal uses of feminine prātipadikas. The compound
boundaries, meanings and intended register are supplied. The direct-case
projection below is the ordinary unaccented nonvocative nominative. A Vedic
choice of stem can also be inspected in this projection, which does not
predict special Vedic case endings. The pitch of an affix is computed only
at its introduction, before competition for accent in the word.

Kāśikā on the separate triggers, intervening members and diagnostic forms
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.25.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.27.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.28.htm
* https://sanskritvidya.com/panini/4/1/29
* https://sanskrit.nic.in/msp/upload/digitized_slm_pdf/Shastri/1st_year/VS_I_05_Path_1_4.pdf#page=30
* https://akshara.ru/sutraani/4/1/28 (Bālamanoramā on singular coincidence)
-/

namespace Panini.Derivation.FeminineAlternatives

open Batch Grammar
open B064 (Route Usage)
open B160 (Count)

def pMark : B008.Phone := .c (.stop .labial .voiceless)
def ngMark : B008.Phone := .c (.stop .velar .nasal)
def dMark : B008.Phone := .c (.stop .retroflex .voiced)

def citation : Route → List B008.Phone
  | .ngip => [ngMark, B008.oral .ii, pMark]
  | .ngis => [ngMark, B008.oral .ii, .c .ss]
  | .dap => [dMark, B008.oral .aa, pMark]
  | .tap => [.c (.stop .retroflex .voiceless), B008.oral .aa, pMark]
  | _ => []

def it (r : Route) := (B008.analyse (.affix false false) (citation r)).flatMap B008.Piece.lost

def vowel (r : Route) : Option Char :=
  match B008.surface (.affix false false) (citation r) with
  | [.v .ii _ false] => some 'ī'
  | [.v .aa _ false] => some 'ā'
  | _ => none

def initialPitch (r : Route) : Option B032.Pitch := do
  let _ ← vowel r
  return B032.pitch false ((it r).contains pMark)

-- connects: Panini.Batch.B008 | Panini.Batch.B032 | marker_effects | The elided final p controls the low reading despite identical long ī.
-- coverage: 1.3.9 | marker_effects | Exactly one vowel survives in each of the four represented affixes.
-- coverage: 3.1.3 | marker_effects | The ī of ṅīṣ receives the default affix pitch at introduction.
-- coverage: 3.1.4 | marker_effects | The three p-marked affixes receive anudātta at introduction.
theorem marker_effects (r : Route) :
    (vowel r = some 'ī' ↔ r = .ngip ∨ r = .ngis) ∧
    (vowel r = some 'ā' ↔ r = .tap ∨ r = .dap) ∧
    (dMark ∈ it r ↔ r = .dap) ∧
    (initialPitch r = some .udatta ↔ r = .ngis) ∧
    (initialPitch r = some .anudatta ↔ r = .ngip ∨ r = .tap ∨ r = .dap) := by
  cases r <;> decide

/-- Preceding text is already adjusted. The index into the two
inflection tables encodes only the surviving āp or ṅī family. -/
def longCase (body : String) (r : Route) (n : Count) : List String :=
  match vowel r with
  | some 'ī' =>
    let b : B160.Nominal := ⟨(body ++ "ī").data, .common, false⟩
    (Feminine.realize .ngip (B160.directEnding b .nom n)).map (body ++ ·)
  | some 'ā' =>
    let b : B160.Nominal := ⟨(body ++ "ā").data, .feminineAp, false⟩
    (Feminine.realize .tap (B160.directEnding b .nom n)).map (body ++ ·)
  | _ => []

-- connects: Panini.Batch.B008 | Panini.Derivation.Feminine | long_table | The two marker-erased vowels pick out distinct nominative tables, with ṅīp and ṅīṣ sharing one table.
-- coverage: 7.1.18 | long_table | Both surviving āp endings take the special dual giving e, while the ī endings give yau.
theorem long_table (body : String) (r : Route) (n : Count) :
    longCase body r n = match vowel r with
      | some 'ī' => [body ++ Feminine.tail .ngip .nom n]
      | some 'ā' => [body ++ Feminine.tail .tap .nom n]
      | _ => [] := by
  cases r <;> cases n <;>
    simp [longCase, show vowel .ngip = some 'ī' from rfl, show vowel .ngis = some 'ī' from rfl,
      show vowel .tap = some 'ā' from rfl, show vowel .dap = some 'ā' from rfl,
      show vowel .bare = none from rfl, show vowel .sphaNgis = none from rfl,
      B160.directEnding, B160.numeralPlural, B160.Kind.pronominal, String.data_append,
      List.getLast?_append] <;> exact ⟨_, rfl, rfl⟩

/-! ### The three paths of a final -an

Use just the strong nominatives on the bare path. All three have
ordinary penult lengthening here. On the other paths the final member
is in the bha environment before the feminine vowel. In the normal
-an contraction the only features needed by anWindow are bha and
absence of locative optionality. Its internal ṭā tag represents this
ordinary vowel environment, never the case ending of the output.
-/

inductive Head where
  | king | cord | joint
  deriving Repr, DecidableEq

def Head.front : Head → String
  | .king => "rAj"
  | .cord => "dAm"
  | .joint => "parv"

def Head.stem (h : Head) := StemAlternation.iast (h.front ++ "an").toList

def Head.weak (h : Head) :=
  (StemAlternation.anWindow h.front true false).map fun s =>
    StemAlternation.iast (StemAlternation.palatal s.toList)

def Head.short (h : Head) (r : Route) : String :=
  StemAlternation.iast (B158.ditEdit ((it r).contains dMark) (h.front ++ "an").toList)

-- connects: Panini.Batch.B064 | Panini.Batch.B157 | cluster_agreement | The trigger for the feminine route agrees with independent bha loss in all three -an members.
-- connects: Panini.Batch.B008 | Panini.Batch.B158 | cluster_agreement | Ḍāp removes the complete an, while the ṅīp markers do not trigger ṭi deletion.
-- coverage: 6.4.134 | cluster_agreement | Ordinary weak rājan and dāman lose their penultimate a.
-- coverage: 6.4.137 | cluster_agreement | The rv of parvan prevents the same loss.
-- coverage: 6.4.143 | cluster_agreement | The ḍ marker of ḍāp deletes ṭi from the three represented stems.
-- coverage: 8.4.40 | cluster_agreement | Loss in rājan brings n into contact with j and gives ñ.
theorem cluster_agreement (h : Head) :
    (B064.clusterBlocks h.stem = true ↔ h.weak = [h.stem]) ∧
    h.weak = [match h with | .king => "rājñ" | .cord => "dāmn" | .joint => "parvan"] ∧
    h.short .dap = StemAlternation.iast h.front.data ∧ h.short .ngip = h.stem := by
  cases h <;> decide

def noSuffix (h : Head) (n : Count) : List String :=
  let k := Feminine.column n
  (StemAlternation.grade .nom k (h.front ++ "an")).flatMap fun s =>
    let left := StemAlternation.boundary .nom k s.data
    let right := StemAlternation.residue (B063.sup .nom k) s.data
    let adjusted := match left.reverse with
      | 'n' :: rev => rev.reverse ++ [if B197.inPada rev.reverse = 'R' then 'ṇ' else 'n']
      | _ => left
    Paradigm.pause (StemAlternation.iast (adjusted ++ right))

def localForms (h : Head) (n : Count) (r : Route) : List String :=
  match r with
  | .bare => noSuffix h n
  | .dap => longCase (h.short r) r n
  | .ngip => h.weak.flatMap fun w => longCase w r n
  | _ => []

def strongTail (h : Head) : Count → String
  | .sg => "ā"
  | .du => if h = .joint then "āṇau" else "ānau"
  | .pl => if h = .joint then "āṇaḥ" else "ānaḥ"

-- connects: Panini.Derivation.StemAlternation | Panini.Derivation.Feminine | three_columns | Bare n-inflection competes with the two long-vowel tables at the same number.
-- connects: Panini.Batch.B197 | Panini.Derivation.StemAlternation | three_columns | N surviving at the strong dual or plural boundary is retroflex only in parvan.
-- coverage: 8.4.2 | three_columns | The r of parvan reaches the surviving nasal across v and long ā, unlike r before the j in rājan.
-- coverage: 6.4.8 | three_columns | The bare path has long ā in all strong nominatives of these three final members.
-- coverage: 8.2.7 | three_columns | After singular su loss only, the bare path loses final n.
theorem three_columns (h : Head) (n : Count) :
    localForms h n .bare = [StemAlternation.iast h.front.data ++ strongTail h n] ∧
    localForms h n .dap = [StemAlternation.iast h.front.data ++ Feminine.tail .tap .nom n] ∧
    localForms h n .ngip = h.weak.map (· ++ Feminine.tail .ngip .nom n) := by
  cases h <;> cases n <;> exact ⟨rfl, rfl, rfl⟩

/-- Text to the left is provided after any earlier joins. Use this
interface where no further junction with r, d or p is needed. -/
structure Compound where
  pre : String
  first : B064.Member
  middle : List B064.Member
  last : Head
  deriving Repr, DecidableEq

def routes (x : Compound) (u : Usage) :=
  B064.bahu (x.first :: x.middle) x.last.stem false u

def anForms (x : Compound) (u : Usage) (n : Count) : List (Route × String) :=
  (routes x u).flatMap fun r =>
    (localForms x.last n r).map fun w => (r, x.pre ++ w)

def perRoute (x : Compound) (u : Usage) (r : Route) : Prop :=
  match x.last with
  | .joint => r = .dap ∨ r = .bare
  | _ => r = .ngip ∨
    ((r = .dap ∨ r = .bare) ∧ u = .ordinary ∧
      ¬(x.last = .cord ∧ x.first = .numeral))

-- coverage: 4.1.27 | selection | Initial numerals uniquely force ṅīp on dāman in ordinary use, even with intervening members.
-- coverage: 4.1.28 | selection | On the ordinary rājan and nonnumeral dāman paths ṅīp joins the two alternatives. It is absent on parvan.
-- coverage: 4.1.29 | selection | Both proper names and Vedic use force ṅīp for loss-permitting members, leaving the cluster blocker intact.
theorem selection (x : Compound) (u : Usage) (r : Route) :
    r ∈ routes x u ↔ perRoute x u r := by
  rcases x with ⟨p,f,m,h⟩
  change r ∈ B064.bahu [f] h.stem false u ↔ perRoute ⟨"", f, [], h⟩ u r
  cases h <;> cases f <;> cases u <;> cases r <;> simp only [perRoute] <;> decide

def recover (xs : List (Route × String)) (w : String) : List Route :=
  (xs.filter (fun t => t.2 == w)).map Prod.fst

theorem recover_iff (xs : List (Route × String)) (r : Route) (w : String) :
    r ∈ recover xs w ↔ (r,w) ∈ xs := by
  simp only [recover, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨a,b⟩, ⟨h,rfl⟩, rfl⟩
    exact h
  · exact fun h => ⟨(r,w), ⟨h,rfl⟩, rfl⟩

-- connects: Panini.Batch.B064 | Panini.Derivation.StemAlternation | analyse_an | A recovered reading must pass both the compound conditions and the actual case realization, including shared spellings.
theorem analyse_an (x : Compound) (u : Usage) (n : Count) (r : Route) (w : String) :
    r ∈ recover (anForms x u n) w ↔
      perRoute x u r ∧ ∃ tail ∈ localForms x.last n r, x.pre ++ tail = w := by
  rw [recover_iff]
  simp [anForms, selection, and_assoc]
  constructor
  · rintro ⟨a, ha, s, hs, rfl, he⟩
    exact ⟨ha, s, hs, he⟩
  · rintro ⟨ha, s, hs, he⟩
    exact ⟨r, ha, s, hs, rfl, he⟩

def manyKings : Compound := ⟨"bahu", .other, [], .king⟩

theorem singular_and_dual :
    recover (anForms manyKings .ordinary .sg) "bahurājā" = [.dap, .bare] ∧
    recover (anForms manyKings .ordinary .du) "bahurāje" = [.dap] ∧
    recover (anForms manyKings .ordinary .du) "bahurājānau" = [.bare] ∧
    recover (anForms manyKings .ordinary .du) "bahurājñyau" = [.ngip] ∧
    recover (anForms manyKings .name .sg) "bahurājā" = [] := by decide

example :
    anForms ⟨"su", .indeclinable, [], .joint⟩ .ordinary .du =
      [(.dap,"suparve"), (.bare,"suparvāṇau")] ∧
    anForms ⟨"dvi", .numeral, [], .cord⟩ .ordinary .sg = [(.ngip,"dvidāmnī")] := by decide

/-- The shared singular and its loss under number change hold for
all three heads, without assuming both paths were licensed. -/
theorem coincidence (h : Head) (n : Count) :
    (localForms h n .dap = localForms h n .bare ↔ n = .sg) ∧
    localForms h n .ngip ≠ localForms h n .dap ∧
    localForms h n .ngip ≠ localForms h n .bare := by
  obtain ⟨a,b,c⟩ := three_columns h n
  rw [a,b,c]
  cases h <;> cases n <;> decide

theorem two_histories (x : Compound) (u : Usage) (n : Count) :
    (∃ w, Route.dap ∈ recover (anForms x u n) w ∧
          Route.bare ∈ recover (anForms x u n) w) ↔
      perRoute x u .dap ∧ n = .sg := by
  have same : perRoute x u .bare ↔ perRoute x u .dap := by
    cases hx : x.last <;> simp [perRoute, hx]
  obtain ⟨a,b,_⟩ := three_columns x.last n
  simp only [analyse_an, same, a, b, List.mem_singleton, exists_eq_left]
  constructor
  · rintro ⟨w, ⟨h, e⟩, _, e'⟩
    refine ⟨h, (coincidence x.last n).1.mp ?_⟩
    rw [a,b]
    have he := congrArg String.data (e.trans e'.symm)
    simp only [String.data_append] at he
    exact congrArg (fun t => [t]) (congrArg String.mk (List.append_cancel_left he))
  · rintro ⟨h,rfl⟩
    exact ⟨_, ⟨h,rfl⟩, h,rfl⟩

/-! ### ūdhas

B121 receives a single assembled left constituent. B064 separately sees
its internal history. Thus dvividha ends in a but starts with a numeral.
Only the listed joins are implemented. The replacement in B121 is checked
before the regular loss of the penult in ūdhan. The affix selection keeps
access to the original ūdhas. The nonfeminine control has no output here.
-/

inductive Left where
  | pot | bowl | two | three | beyond | twoKinds
  deriving Repr, DecidableEq

def Left.parts : Left → String × B064.Member × List B064.Member
  | .pot => ("ghaṭa", .other, [])
  | .bowl => ("kuṇḍa", .other, [])
  | .two => ("dvi", .numeral, [])
  | .three => ("tri", .numeral, [])
  | .beyond => ("ati", .indeclinable, [])
  | .twoKinds => ("dvividha", .numeral, [.other])

def Left.bodies (x : Left) (feminine : Bool) : List String :=
  (B121.endings [x.parts.1] .udhas {feminine}).flatMap fun last =>
    if last ≠ "ūdhan" then [] else
    let v := match x.parts.1.data.getLast? with | some 'i' => B127.V.i | _ => .a
    (StemAlternation.anWindow "UD" true false).flatMap fun w =>
      if w = "UDn" then VowelJunction.surfaces (x.parts.1.dropRight 1)
        .internal false v .uu "dhn"
      else []

def Left.body : Left → String
  | .pot => "ghaṭodhn" | .bowl => "kuṇḍodhn"
  | .two => "dvyūdhn" | .three => "tryūdhn" | .beyond => "atyūdhn"
  | .twoKinds => "dvividhodhn"

def udhas (x : Left) (feminine : Bool) (n : Count) : List (Route × String) :=
  (x.bodies feminine).flatMap fun body =>
    (B064.bahu (x.parts.2.1 :: x.parts.2.2) "ūdhas" false .ordinary).flatMap fun r =>
      (longCase body r n).map (r, ·)

-- connects: Panini.Batch.B121 | Panini.Grammar.VowelJunction | udhas_table | Only the feminine replacement proceeds to the internal a or i junction with ū.
-- connects: Panini.Batch.B064 | Panini.Batch.B121 | udhas_table | Retaining the original final member licenses the correct ī affix after replacement by ūdhan and loss of its a.
-- coverage: 5.4.131 | udhas_table | On these six left constituents only feminine ūdhas feeds the procedure through ūdhan.
-- coverage: 4.1.25 | udhas_table | Ghaṭa and kuṇḍa select ṅīṣ before inflection.
-- coverage: 4.1.26 | udhas_table | The numeral and indeclinable initials select ṅīp even in dvividhodhnī.
-- coverage: 6.1.87 | udhas_table | The three a-final left constituents give o before ū.
-- coverage: 6.1.77 | udhas_table | Dvi, tri and ati contribute y before ū in these compounds.
theorem udhas_table (x : Left) (f : Bool) (n : Count) :
    udhas x f n = if f then
      [(if x.parts.2.1 = .other then .ngis else .ngip, x.body ++ Feminine.tail .ngip .nom n)]
      else [] := by
  cases x <;> cases f <;> cases n <;> rfl

-- connects: Panini.Batch.B064 | Panini.Batch.B032 | udhas_accent | The high initial affix reading is recoverable from the initial class, despite shared nominal endings.
theorem udhas_accent (x : Left) (n : Count) :
    ((udhas x true n).map (fun z => initialPitch z.1) = [some .udatta] ↔
      x = .pot ∨ x = .bowl) ∧
    (udhas x true n).map Prod.snd = [x.body ++ Feminine.tail .ngip .nom n] := by
  rw [udhas_table]
  cases x <;> simp [Left.parts] <;> decide

/-! ### Short-a and short-i inputs, and n insertion

Here name means a name in ordinary speech. The supplementary discussion
of rātri with accusative endings and the independent ṅīṣ of rātryaḥ are
outside the two routes (bare or ṅīp) studied below. In 4.1.32 the inputs
already have -vat. The sense restriction selects the lexicalized uses.
Compound pati here is nonritual. An external left word is omitted from
the surface of the single noun. The simplex ritual argument specifies
participation or sharing the fruit.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.30.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.31.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.33.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.34.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.35.htm
-/

def shortI (body : String) (n : Count) : List String :=
  let slot := match n with | .sg => B176.Slot.nom | .du => .nomDual | .pl => .jas
  (B176.decline (.short body .i .fem) slot).flatMap fun f =>
    let tails := match f.last, f.ending with
      | "i", "s" => FeminineStems.su .i .neither
      | "i", "au" => (B128.nominal .i .short .au .fem .ordinary).map Integration.FirstVowel.render
      | "e", "as" => (VowelJunction.surfaces "" .internal false .e .a "").flatMap FeminineStems.pause
      | _, _ => []
    tails.map (f.base ++ ·)

def iTail : Count → String
  | .sg => "iḥ" | .du => "ī" | .pl => "ayaḥ"

-- connects: Panini.Batch.B176 | Panini.Grammar.VowelJunction | short_table | Plural e before as gives ay and subsequently ayaḥ at pause.
-- coverage: 7.3.109 | short_table | Only jas changes short i to e in these nominatives.
-- coverage: 6.1.78 | short_table | Guṇa e expands to ay before the a of jas.
-- coverage: 6.1.102 | short_table | The short-i bare branch merges with dual au to yield ī.
theorem short_table (body : String) (n : Count) :
    shortI body n = [body ++ iTail n] := by
  cases n <;> rfl

def decline (n : Count) (f : B065.Form) : List (Route × String) :=
  match f.suffix with
  | .none => if f.base.data.getLast? = some 'i' then
      (shortI (f.base.dropRight 1) n).map (Route.bare, ·) else []
  | .nip => (longCase f.base .ngip n).map (Route.ngip, ·)
  | .nis => (longCase f.base .ngis n).map (Route.ngis, ·)
  | .tap => (longCase f.base .tap n).map (Route.tap, ·)

inductive ShortA where
  | kevala | papa | bhesaja
  deriving Repr, DecidableEq

def ShortA.body : ShortA → String
  | .kevala => "keval" | .papa => "pāp" | .bhesaja => "bheṣaj"

inductive Lexeme where
  | listed (a : ShortA)
  | night
  | possessive (x : B065.Possessive) (meaning : B065.Possession)
  | simplex (participates sharesFruit : Bool)
  | separate (x : B065.PatiFirst)
  | compound (x : B065.PatiFirst)
  deriving Repr, DecidableEq

def lexical (u : Usage) (n : Count) (l : Lexeme) : List B065.Form :=
  let reg := if u = .vedic then B065.Register.vedic else .ordinary
  match l with
  | .listed a =>
    let s := a.body ++ "a"
    match B064.aChoice false .general u {stem := s} with
    | .ngip => [B065.nip (String.mk (B158.aiEdit .feminineI s.data))]
    | .tap => if Feminine.stem a.body .tap = a.body ++ "ā" then [B065.tap a.body] else []
    | _ => []
  | .night =>
    let forms := B065.night reg (u == .name) (n == .pl)
    if forms.isEmpty then [B065.bare "rātri"]
    else forms.filter fun f => f.base.data == B158.aiEdit .feminineI "rātri".data
  | .possessive x m => B065.vatForms reg x m
  | .simplex p s => B065.pati .absent p s
  | .separate x => B065.pati (.separate x) false false
  | .compound x => B065.pati (.member x) false false

def generate (u : Usage) (n : Count) (l : Lexeme) :=
  (lexical u n l).flatMap (decline n)

def readings (l : Lexeme) (w : String) : List (Usage × Count × Route) :=
  [Usage.ordinary, .name, .vedic].flatMap fun u =>
    [Count.sg, .du, .pl].flatMap fun n =>
      (recover (generate u n l) w).map (u, n, ·)

-- connects: Panini.Batch.B064 | Panini.Batch.B065 | readings_iff | The same inverse over usage, number and affix retains all listed a-stem and lexical i or vat routes.
theorem readings_iff (l : Lexeme) (w : String) (u : Usage) (n : Count) (r : Route) :
    (u,n,r) ∈ readings l w ↔
      ∃ f ∈ lexical u n l, (r,w) ∈ decline n f := by
  have hu : u ∈ [Usage.ordinary, .name, .vedic] := by cases u <;> decide
  have hn : n ∈ [Count.sg, .du, .pl] := by cases n <;> decide
  rw [← List.mem_flatMap]
  change _ ↔ (r,w) ∈ generate u n l
  unfold readings
  simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, _, _, h, rfl,rfl,rfl⟩
    exact (recover_iff _ _ _).mp h
  · exact fun h => ⟨u,hu,n,hn,r,(recover_iff _ _ _).mpr h,rfl,rfl,rfl⟩

def iiTail (n : Count) := Feminine.tail .ngip .nom n
def aaTail (n : Count) := Feminine.tail .tap .nom n

-- connects: Panini.Batch.B064 | Panini.Batch.B158 | listed_table | The name and Vedic selections on three listed stems feed a-loss before ī.
-- coverage: 4.1.30 | listed_table | Kevala, pāpa and bheṣaja have ṭāp in ordinary use and ṅīp in names and Vedic use.
-- coverage: 6.4.148 | listed_table | The short a of these inputs is lost before feminine ī in every projected cell.
theorem listed_table (a : ShortA) (u : Usage) (n : Count) :
    generate u n (.listed a) =
      if u = .ordinary then [(.tap, a.body ++ aaTail n)]
      else [(.ngip, a.body ++ iiTail n)] := by
  cases a <;> cases u <;> cases n <;> rfl

-- connects: Panini.Batch.B065 | Panini.Batch.B176 | night_table | The exclusion of jas leaves the bare short-i source for the plural guṇa operation.
-- coverage: 4.1.31 | night_table | In the nominatives, rātri takes this ṅīp in names or Vedic speech only outside jas.
theorem night_table (u : Usage) (n : Count) :
    generate u n .night =
      if u = .ordinary ∨ n = .pl then [(.bare, "rātr" ++ iTail n)]
      else [(.ngip, "rātr" ++ iiTail n)] := by
  cases u <;> cases n <;> rfl

-- connects: Panini.Batch.B128 | Panini.Batch.B065 | night_inverse | Ordinary dual and two special singular uses coincide, while jas fails to recover ṅīp even in the Veda.
theorem night_inverse :
    readings .night "rātrī" =
      [(.ordinary, .du, .bare), (.name, .sg, .ngip), (.vedic, .sg, .ngip)] ∧
    readings .night "rātrayaḥ" =
      [(.ordinary, .pl, .bare), (.name, .pl, .bare), (.vedic, .pl, .bare)] ∧
    readings .night "rātryaḥ" = [] := by decide

def matched : B065.Possessive → B065.Possession
  | .antar => .pregnancy
  | .pati => .livingHusband

-- connects: Panini.Batch.B065 | Panini.Derivation.Feminine | vat_table | A Vedic variant without the n augment continues through the same long-ī case machinery.
-- coverage: 4.1.32 | vat_table | Sense mismatches fail. In the licensed senses only Vedic use also allows absence of n.
theorem vat_table (u : Usage) (n : Count) (x : B065.Possessive) (m : B065.Possession) :
    generate u n (.possessive x m) =
      if m = matched x then
        (.ngip, x.word ++ "n" ++ iiTail n) ::
          (if u = .vedic then [(.ngip, x.word ++ iiTail n)] else [])
      else [] := by
  cases x <;> cases m <;> cases u <;> cases n <;> rfl

theorem only_vedic (x : B065.Possessive) (n : Count) :
    readings (.possessive x (matched x)) (x.word ++ iiTail n) = [(.vedic,n,.ngip)] := by
  cases x <;> cases n <;> rfl

-- connects: Panini.Batch.B065 | Panini.Batch.B126 | ritual | Ritual participation or receipt of fruit changes the host from i to feminine ī and reverses the fate of su.
-- coverage: 4.1.33 | ritual | Simplex ritual linkage changes pati to patn before the ṅī branch. Without either criterion, bare short i remains.
theorem ritual (u : Usage) (n : Count) (p s : Bool) :
    generate u n (.simplex p s) =
      if p ∨ s then [(.ngip, "patn" ++ iiTail n)]
      else [(.bare, "pat" ++ iTail n)] := by
  cases p <;> cases s <;> cases n <;> rfl

def adjusted (x : B065.PatiFirst) : String :=
  if x = .samana then "sa" else x.stem

-- connects: Panini.Batch.B065 | Panini.Batch.B128 | pati_table | The optional unchanged path alone permits the short i plus au merger.
-- coverage: 4.1.34 | pati_table | With nonritual vṛddha, sthūla or dṛḍha, the n path and unchanged path coexist only in compounds.
-- coverage: 4.1.35 | pati_table | The represented five obligatory initial members exclude bare pati, with samāna reduced to sa.
theorem pati_table (u : Usage) (n : Count) (x : B065.PatiFirst) :
    generate u n (.separate x) = [(.bare, "pat" ++ iTail n)] ∧
    generate u n (.compound x) =
      (.ngip, adjusted x ++ "patn" ++ iiTail n) ::
        (if x ∈ B065.fixedFirst then [] else [(.bare, x.stem ++ "pat" ++ iTail n)]) := by
  cases x <;> cases n <;> exact ⟨rfl, rfl⟩

theorem optionality_contrast :
    generate .ordinary .sg (.compound .vrddha) =
      [(.ngip, "vṛddhapatnī"), (.bare, "vṛddhapatiḥ")] ∧
    generate .ordinary .du (.compound .vrddha) =
      [(.ngip, "vṛddhapatnyau"), (.bare, "vṛddhapatī")] ∧
    generate .ordinary .du (.separate .vrddha) = [(.bare, "patī")] ∧
    readings (.compound .samana) "samānapatiḥ" = [] ∧
    readings (.possessive .pati .pregnancy) "pativatnī" = [] ∧
    readings (.listed .kevala) "kevalī" = [(.name,.sg,.ngip),(.vedic,.sg,.ngip)] := by
  decide

/-! ### Reconstructing the sense of a dvigu

The earlier Feminine inverse fixes the sense. Here the observations are
nominatives at possibly different numbers for one and the same lexical
analysis, allowing independent choices of optional suffix. The prefix
and the final constituent are fixed. Collective counts of constituents
are outside this test. Only the number of whole referents is at issue.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.24.htm
-/

def observed (pre : String) (h : Feminine.Head) (u : B064.DviguUse) (n : Count) :=
  (B064.dvigu h.tag u).flatMap fun r => longCase (h.body pre) r n

-- connects: Panini.Batch.B008 | Panini.Derivation.Feminine | observation_agreement | Erasing markers of all selected feminine affixes reproduces the earlier dvigu nominatives in order.
theorem observation_agreement (pre : String) (h : Feminine.Head) (u : B064.DviguUse)
    (n : Count) : observed pre h u n = Feminine.forms pre h u .nom n := by
  rw [Feminine.forms_eq]
  cases u with
  | collective => cases h <;> simp [observed, B064.dvigu, long_table] <;> rfl
  | luk s =>
    cases h <;> cases s <;>
      simp [observed, Feminine.Head.tag, B064.dvigu, long_table] <;> rfl

def senses (pre : String) (h : Feminine.Head) (samples : List (Count × String)) :=
  [B064.DviguUse.collective, .luk .purchase, .luk .plotLength, .luk .otherLength].filter
    fun u => samples.all fun nw => (observed pre h u nw.1).contains nw.2

theorem senses_iff (pre : String) (h : Feminine.Head) (samples : List (Count × String))
    (u : B064.DviguUse) :
    u ∈ senses pre h samples ↔
      ∀ nw ∈ samples, ∃ s, Feminine.Eligible h u s ∧
        h.body pre ++ Feminine.tail s .nom nw.1 = nw.2 := by
  have hu : u ∈ [B064.DviguUse.collective, .luk .purchase, .luk .plotLength,
      .luk .otherLength] := by
    cases u with
    | collective => decide
    | luk s => cases s <;> decide
  simp only [senses, List.mem_filter, hu, true_and, List.all_eq_true,
    List.contains_iff_mem, observation_agreement, Feminine.forms_iff]

theorem observation_iff (pre : String) (h : Feminine.Head) (n : Count)
    (u : B064.DviguUse) (s : B063.Stri) :
    h.body pre ++ Feminine.tail s .nom n ∈ observed pre h u n ↔ Feminine.Eligible h u s := by
  rw [observation_agreement, Feminine.forms_iff]
  constructor
  · rintro ⟨t, ht, he⟩
    exact ((Feminine.cells_eq_iff _ _ _ _ _ _ _).mp he).1 ▸ ht
  · exact fun hs => ⟨s,hs,rfl⟩

-- coverage: 4.1.23 | pair_of_observations | No single kāṇḍa sense allows an ā observation and an ī observation, even at different numbers.
-- coverage: 4.1.24 | pair_of_observations | Seeing both feminine choices identifies puruṣa used for length and excludes purchase and collection.
theorem pair_of_observations (pre : String) (h : Feminine.Head) (m n : Count) :
    senses pre h [(m, h.body pre ++ Feminine.tail .tap .nom m),
      (n, h.body pre ++ Feminine.tail .ngip .nom n)] =
      if h = .purusa then [.luk .plotLength, .luk .otherLength] else [] := by
  have pair (u : B064.DviguUse) :
      ((observed pre h u m).contains (h.body pre ++ Feminine.tail .tap .nom m) &&
       (observed pre h u n).contains (h.body pre ++ Feminine.tail .ngip .nom n)) =
        (h == .purusa && (u == .luk .plotLength || u == .luk .otherLength)) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, List.contains_iff_mem, List.contains_iff_mem,
      observation_iff, observation_iff]
    cases u with
    | collective => cases h <;> simp [Feminine.Eligible]
    | luk s => cases h <;> cases s <;> simp [Feminine.Eligible]
  simp only [senses, List.all_cons, List.all_nil, Bool.and_true, pair]
  cases h <;> decide

example :
    senses "dvi" .kanda [(.sg, "dvikāṇḍā")] = [.luk .plotLength] ∧
    senses "dvi" .purusa [(.sg,"dvipuruṣā"), (.du,"dvipuruṣyau")] =
      [.luk .plotLength, .luk .otherLength] ∧
    senses "dvi" .kanda [(.sg,"dvikāṇḍā"), (.du,"dvikāṇḍyau")] = [] := by decide

end Panini.Derivation.FeminineAlternatives
