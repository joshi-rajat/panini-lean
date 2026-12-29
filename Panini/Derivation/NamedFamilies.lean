import Panini.Batch.B008
import Panini.Batch.B030
import Panini.Batch.B070
import Panini.Batch.B071
import Panini.Batch.B132
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B173
import Panini.Batch.B196
import Panini.Batch.B197
import Panini.Derivation.AngaChange
import Panini.Grammar.Phonemes

/-!
# Named families, meanings and recoverability

Input segmentation, the lexicon of gotra stems, regional identity, attitude,
and the family data are supplied. We compute masculine singular nominatives
at pause. A separate accent experiment retains the pitch of the stem at
the stage before sentence deaccentuation. All inverse results concern the
specified readings and entries only.

Kāśikā on the successive rules, including the incompatible senses of
bhrātṛvya, the two Sauvīra restrictions, and the pairing discussion
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.141.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.144.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.145.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.147.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.148.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.149.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.150.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.185.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.198.htm
-/

namespace Panini.Derivation.NamedFamilies

open Batch Grammar
open B070 (Affix Meaning Pairing)
open B071 (Family Designation Tone)

/-- The input is the full IAST stem. Only the two final vowels needed here. -/
def decline (stem : String) : List String :=
  match stem.toList.reverse with
  | 'a' :: rest => Paradigm.forms (String.mk rest.reverse) .masc .nom .sg
  | 'i' :: rest => AngaChange.decline (String.mk rest.reverse) .masc .sg
  | _ => []

/-- Two marked citations with an identical overt remainder. -/
def citation (enemy : Bool) : List B008.Phone :=
  [.c .v, .c .y, B008.oral .a, .c (.stop .dental (if enemy then .nasal else .voiceless))]

def lost (e : Bool) :=
  (B008.analyse (.affix true false) (citation e)).flatMap B008.Piece.lost

def vya (e : Bool) : Option (List Char) :=
  if B008.surface (.affix true false) (citation e) = [.c .v, .c .y, B008.oral .a]
  then some "vya".toList else none

/-- Segmental assembly on the selected SLP bases. The local ṛ → r is
restricted to cha. Grade the base before deleting its final a or i.
Ṭh substitution consults the unshortened base. -/
def derive (w : String) (a : Affix) : Option String := do
  let m : B170.Marker := match a with
    | .anj | .khanj | .phinj | .inj => .nyit
    | .na | .an => .nit
    | .dhak | .thak | .phak => .kit
    | _ => .plain
  let graded := B170.strengthen (.taddhita m false) w.toList
  let base := B158.aiEdit (.tad .other) graded
  let left := if a == .cha && base.getLast? == some 'f' then base.dropLast ++ ['r'] else base
  let tail ← match a with
    | .kha | .khanj => some (B159.expandInitial "Ka".toList)
    | .dhak => some (B159.expandInitial "Qa".toList)
    | .cha => some (B159.expandInitial "Ca".toList)
    | .phak => some (B159.expandInitial "Pa".toList)
    | .phinj => some (B159.expandInitial "Pi".toList)
    | .thak => some (B173.thaSuffix w "" "Wa".toList)
    | .anj | .an | .na => some ['a']
    | .inj => some ['i']
    | .vyat => vya false
    | .vyan => vya true
    | _ => none
  Phonemes.slpToIAST? (String.mk (left ++ tail))

inductive Base where
  | maha | dus | sister | brother | revati | horse | door
  deriving DecidableEq, Repr

def Base.source : Base → String × B070.Left
  | .maha => ("kula", .member "mahā")
  | .dus => ("kula", .member "duṣ")
  | .sister => ("svasṛ", .bare)
  | .brother => ("bhrātṛ", .bare)
  | .revati => ("revatī", .bare)
  | .horse => ("aśvapālī", .bare)
  | .door => ("dvārapālī", .bare)

def Base.slp : Base → String
  | .maha => "mahAkula" | .dus => "duzkula" | .sister => "svasf"
  | .brother => "BrAtf" | .revati => "revatI" | .horse => "aSvapAlI"
  | .door => "dvArapAlI"

def stems (b : Base) (m : Meaning) : List (Affix × String) :=
  (B070.choices b.source.1 {meaning := m} b.source.2).filterMap fun a =>
    (derive b.slp a).map (a, ·)

def words (b : Base) (m : Meaning) := (stems b m).flatMap (decline ∘ Prod.snd)

-- coverage: 4.1.141 | complete_stems | Three choices on mahākula survive independent grade and suffix assembly.
-- coverage: 4.1.142 | complete_stems | Duṣkula keeps kha and ḍhak with different initial grades.
-- coverage: 4.1.143 | complete_stems | Svasṛ changes final ṛ to r before the expansion of cha.
-- coverage: 4.1.146 | complete_stems | The three selected revatyādi names lose ī and expand ṭh after a check of the original ending.
-- connects: Panini.Batch.B070 | Panini.Batch.B170 | complete_stems | The selected affixes agree with separate marker-driven vṛddhi and suffix substitution.
-- connects: Panini.Batch.B158 | Panini.Batch.B173 | complete_stems | For all three ī-final names deletion and the ik substitution give the listed forms.
theorem complete_stems (b : Base) (m : Meaning) :
    stems b m = B070.forms b.source.1 {meaning := m} b.source.2 := by
  cases b <;> cases m <;> decide

theorem compound_words :
    words .maha .descent = ["mahākulīnaḥ", "māhākulaḥ", "māhākulīnaḥ"] ∧
    words .dus .descent = ["duṣkulīnaḥ", "dauṣkuleyaḥ"] := by decide


/-- Recover the citation from actual marker loss, keeping unsupported
affixes outside the pitch experiment. -/
def pitch (voc : Bool) (a : Affix) : Option B132.Pattern := do
  let e ← match a with
    | .vyat => some false
    | .vyan => some true
    | _ => none
  let overt ← vya e
  let mark ← match lost e with
    | [.c (.stop .dental .voiceless)] => some 't'
    | [.c (.stop .dental .nasal)] => some 'n'
    | _ => none
  let prior := B132.byMarker (B132.nuclei Base.brother.slp - 1)
    (B132.nuclei (String.mk overt)) (String.mk (overt ++ [mark]))
  let next : B132.Next := if voc then .address .sg true else .sup .nom .sg true
  return B132.nominal .other next prior

/-- Restrict the observation to the common stem, excluding the independently
audible cha alternative. Output is stem and accent, before sentence rules. -/
def hear (m : Meaning) (voc : Bool) : List (String × B132.Pattern) :=
  (stems .brother m).filterMap fun (a, w) => (pitch voc a).map (w, ·)

-- coverage: 4.1.144 | brother_ambiguity | Bhrātṛvyaḥ and bhrātrīyaḥ in the descent sense retain the two marker histories.
-- coverage: 4.1.145 | brother_ambiguity | Only bhrātṛvyaḥ remains in the enemy sense, with a different hidden consonant.
-- connects: Panini.Batch.B008 | Panini.Grammar.Paradigm | brother_ambiguity | Losing distinct suffix-final consonants produces a shared masculine nominative.
theorem brother_ambiguity :
    words .brother .descent = ["bhrātṛvyaḥ", "bhrātrīyaḥ"] ∧
    words .brother .enemy = ["bhrātṛvyaḥ"] ∧
    words .brother .other = [] ∧ words .sister .enemy = [] ∧
    lost false ≠ lost true ∧ vya false = vya true := by decide

-- coverage: 6.1.185 | brother_pitch | Descent vyat gives svarita on the suffix.
-- coverage: 6.1.197 | brother_pitch | Enemy vyan gives an initial udātta.
-- connects: Panini.Batch.B008 | Panini.Batch.B132 | brother_pitch | Accent depends on precisely the deleted final marker.
theorem brother_pitch :
    hear .descent false = [("bhrātṛvya", [.low, .low, .svarita])] ∧
    hear .enemy false = [("bhrātṛvya", [.udatta, .low, .low])] ∧
    hear .descent true = [("bhrātṛvya", [.udatta, .low, .low])] := by decide

-- coverage: 6.1.198 | hear_iff | Direct address neutralizes the vyat and vyan distinction at the nominal accent stage.
theorem hear_iff (m n : Meaning) (voc : Bool) :
    hear m voc = hear n voc ↔ m = n ∨ (voc = true ∧ m ≠ .other ∧ n ≠ .other) := by
  cases m <;> cases n <;> cases voc <;> decide

/-! ## Regional choices

The Kāśikā takes both affixes with both names in 4.1.150. B070 also
offers the ordered alternative (SK 1174). We treat this as a supplied
interpretation. It is independent of the speaker's attitude.
https://www.premabase.com/siddhanta-kaumudi/p27/textbook/index.html -/

inductive Name where
  | gargi | bhagavitti | tarnabindava | akasapeya | phantahrti | mimata
  deriving DecidableEq, Repr

def Name.text : Name → String
  | .gargi => "gārgī" | .bhagavitti => "bhāgavitti"
  | .tarnabindava => "tārṇabindava" | .akasapeya => "ākaśāpeya"
  | .phantahrti => "phāṇṭāhṛti" | .mimata => "mimata"

def Name.slp : Name → String
  | .gargi => "gArgI" | .bhagavitti => "BAgavitti"
  | .tarnabindava => "tArRabindava" | .akasapeya => "AkaSApeya"
  | .phantahrti => "PARwAhfti" | .mimata => "mimata"

structure Policy where
  sauvira : Bool
  contempt : Bool
  pairing : Pairing
  deriving DecidableEq, Repr

def Policy.context (p : Policy) : B070.Context :=
  {sauvira := p.sauvira, contempt := p.contempt, pairing := p.pairing}

def regional (n : Name) (p : Policy) : List (Affix × String) :=
  (B070.choices n.text p.context).filterMap fun a => (derive n.slp a).map (a, ·)

def panel (p : Policy) (n : Name) := (regional n p).flatMap (decline ∘ Prod.snd)

theorem regional_complete (n : Name) (p : Policy) :
    regional n p = B070.forms n.text p.context := by
  rcases p with ⟨s,c,r⟩
  cases n <;> cases s <;> cases c <;> cases r <;> decide


-- coverage: 4.1.147 | garga_list | The feminine gotra input switches from -eyaḥ to the two contempt forms regardless of regional identity.
theorem garga_list (p : Policy) :
    panel p .gargi =
    (if p.contempt then ["gārgaḥ", "gārgikaḥ"] else ["gārgeyaḥ"]) := by
  rcases p with ⟨s,c,r⟩
  cases s <;> cases c <;> rfl

-- coverage: 4.1.148 | vrddha_list | Both gates license an extra ṭhak for each of three vṛddha gotra stems without removing the regular choice.
-- connects: Panini.Batch.B070 | Panini.Derivation.AngaChange | vrddha_list | The two retained iñ alternatives enter short-i inflection beside a-stem ṭhak.
theorem vrddha_list (p : Policy) :
    let special := p.sauvira && p.contempt
    panel p .bhagavitti =
      (if special then ["bhāgavittikaḥ", "bhāgavittāyanaḥ"] else ["bhāgavittāyanaḥ"]) ∧
    panel p .tarnabindava =
      (if special then ["tārṇabindavikaḥ", "tārṇabindaviḥ"] else ["tārṇabindaviḥ"]) ∧
    panel p .akasapeya =
      (if special then ["ākaśāpeyikaḥ", "ākaśāpeyiḥ"] else ["ākaśāpeyiḥ"]) := by
  rcases p with ⟨s,c,r⟩
  cases s <;> cases c <;> exact ⟨rfl,rfl,rfl⟩

-- coverage: 4.1.150 | pair_list | The regional input alone blocks phak, with both readings of the two-name assignment tested.
theorem pair_list (p : Policy) :
    panel p .phantahrti =
      (if p.sauvira then
        if p.pairing = .both then ["phāṇṭāhṛtaḥ", "phāṇṭāhṛtāyaniḥ"] else ["phāṇṭāhṛtaḥ"]
       else ["phāṇṭāhṛtāyanaḥ"]) ∧
    panel p .mimata =
      (if p.sauvira then
        if p.pairing = .both then ["maimataḥ", "maimatāyaniḥ"] else ["maimatāyaniḥ"]
       else ["maimatāyanaḥ"]) := by
  rcases p with ⟨s,c,r⟩
  cases s <;> cases r <;> exact ⟨rfl,rfl⟩

-- connects: Panini.Batch.B008 | Panini.Batch.B070 | ordered_only | Only one pairing interpretation matches equal-count ordered assignment in the regional domain.
theorem ordered_only (p : Policy) :
    B008.assign [Name.phantahrti.text, Name.mimata.text] [Affix.na, .phinj] =
      some ([Name.phantahrti, Name.mimata].flatMap fun n =>
        (regional n p).map fun (a, _) => (n.text, a)) ↔
    p.sauvira = true ∧ p.pairing = .inOrder := by
  rcases p with ⟨s,c,r⟩
  cases s <;> cases r <;> cases c <;> decide

/-- Two nominative lists suffice to recover all observable controls.
Region and attitude are recoverable separately. Pairing is hidden outside
the regional reading, even with the entire six-name panel. -/
theorem panel_eq_iff (p q : Policy) :
    panel p = panel q ↔ p.contempt = q.contempt ∧ p.sauvira = q.sauvira ∧
    (p.sauvira = true → p.pairing = q.pairing) := by
  constructor
  · intro h
    have g := congrFun h .gargi
    have m := congrFun h .mimata
    rw [garga_list, garga_list] at g
    rw [(pair_list p).2, (pair_list q).2] at m
    constructor
    · revert g
      cases p.contempt <;> cases q.contempt <;> decide
    · revert m
      cases p.sauvira <;> cases q.sauvira <;> cases p.pairing <;> cases q.pairing <;> decide
  · rcases p with ⟨s,c,r⟩
    rcases q with ⟨t,d,u⟩
    simp only
    rintro ⟨rfl,rfl,h⟩
    cases s with
    | true => rw [h rfl]
    | false => funext n; cases n <;> rfl


/-! ## Three levels of derivation at Yāmundāyani

We take Yamunda as the founder. Use the imported genealogy conventions
at depths two and above. We supply one and the same attitude to both
the designation choice and the affix choice. Under censure, retreat from
yuvan to gotra is one separate path. The two audible outer suffixes
belong only to the path on which yuvan is actually selected.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.154.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.167.htm
-/

def inner : List String :=
  (B071.personal "yamunda" .ordinary).filterMap fun a =>
    if a.affix = .«phiñ» then derive a.base .phinj else none

inductive Route where
  | inherited | elided | extra (a : Affix)
  deriving DecidableEq, Repr

/-- Focus on the residual phiñ after the outer aṇ is removed.
The default applies on the yuvan branch without a regional exception. -/
def outer (w : String) (s : Bool) (t : Tone) (d : Designation) : List (Route × String) :=
  match d with
  | .gotra => [(.inherited, w)]
  | .yuvan =>
    let extra := B070.choices w {sauvira := s, contempt := t == .censure}
    if extra.isEmpty then
      if B030.afterGotra ⟨w, .phiJ, .other, .other⟩ .young .aN [] = [.phiJ]
      then [(.elided, w)] else []
    else extra.flatMap fun a =>
      (Phonemes.iastToSLP w).filterMap fun x =>
        (derive x a).map (.extra a, ·)

def output (s : Bool) (t : Tone) (d : Designation) : List (Route × String) :=
  inner.flatMap fun w => (outer w s t d).flatMap fun (r, stem) =>
    (decline stem).map (r, ·)

def histories (f : Family) (s : Bool) (t : Tone) :=
  (B071.address f t).flatMap (output s t)

def audible (f : Family) (s : Bool) (t : Tone) :=
  ((histories f s t).map Prod.snd).eraseDups

-- coverage: 4.1.154 | yamunda_inner | Yamunda as a tikādi input reaches phiñ and the independently expanded gotra stem.
-- connects: Panini.Batch.B071 | Panini.Batch.B159 | yamunda_inner | Phiñ in the inner layer undergoes the full ph expansion.
theorem yamunda_inner : inner = ["yāmundāyani"] ∧
    B070.profile "yāmundāyani" = {gotra := true, earlier := some .phinj} := by decide

-- coverage: 2.4.58 | outer_result | Outside the combined exception, aṇ is lost after phiñ in the yuvan path.
-- coverage: 4.1.149 | outer_result | On the selected yuvan path the two distinct suffixes surface exactly under regional censure.
-- connects: Panini.Batch.B030 | Panini.Batch.B070 | outer_result | The ordinary outer affix undergoes luk when the two regional affixes are unavailable.
-- connects: Panini.Batch.B071 | Panini.Derivation.AngaChange | outer_result | The inherited and luk paths share the short-i masculine nominative.
theorem outer_result (s : Bool) (t : Tone) :
    output s t .gotra = [(.inherited, "yāmundāyaniḥ")] ∧
    output s t .yuvan = (if s = true ∧ t = .censure then
      [(.extra .cha, "yāmundāyanīyaḥ"), (.extra .thak, "yāmundāyanikaḥ")]
      else [(.elided, "yāmundāyaniḥ")]) := by
  cases s <;> cases t <;> decide


def senior (f : Family) := f.livingAncestor || f.elderBrother || f.seniorKin

/-- Exact observable support, merging identical spellings but retaining
both provenance records in histories. -/
-- coverage: 4.1.167 | audible_table | The alternative gotra designation under censure makes the inherited form available alongside the two yuvan forms.
-- connects: Panini.Batch.B071 | Panini.Batch.B070 | audible_table | An eligible family and a shared attitude feed both the designation and regional affix functions.
theorem audible_table (f : Family) (s : Bool) (t : Tone) :
    audible f s t =
      (if f.depth < 2 then []
       else if 3 ≤ f.depth ∧ senior f = true ∧ s = true ∧ t = .censure then
         ["yāmundāyaniḥ", "yāmundāyanīyaḥ", "yāmundāyanikaḥ"]
       else ["yāmundāyaniḥ"]) := by
  unfold audible histories B071.address B071.ordinary
  by_cases h : f.depth < 2
  · rw [if_pos h, if_pos h]
    cases t <;> rfl
  rw [if_neg h, if_neg h]
  by_cases h3 : f.depth < 3
  · rw [if_pos h3, if_neg (by omega : ¬ (3 ≤ f.depth ∧ senior f = true ∧ s = true ∧ t = .censure))]
    cases s <;> cases t <;>
      simp only [List.flatMap_cons, List.flatMap_nil, outer_result] <;> rfl
  rw [if_neg h3]
  have hd : 3 ≤ f.depth := Nat.le_of_not_gt h3
  simp only [senior, hd, true_and]
  cases (f.livingAncestor || f.elderBrother) <;> cases f.seniorKin <;>
    cases s <;> cases t <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
      outer_result] <;> rfl


theorem audible_inverse (f : Family) (s : Bool) (t : Tone) :
    ("yāmundāyaniḥ" ∈ audible f s t ↔ 2 ≤ f.depth) ∧
    ("yāmundāyanīyaḥ" ∈ audible f s t ↔ "yāmundāyanikaḥ" ∈ audible f s t) ∧
    ("yāmundāyanikaḥ" ∈ audible f s t ↔
      3 ≤ f.depth ∧ senior f = true ∧ s = true ∧ t = .censure) := by
  rw [audible_table]
  split
  · rename_i h
    simp [Nat.not_le_of_lt h, show ¬ 3 ≤ f.depth by omega]
  · rename_i h
    split
    · rename_i hs
      simp [Nat.le_of_not_gt h, hs]
    · rename_i hs
      simp [Nat.le_of_not_gt h, hs]

-- coverage: 4.1.166 | respectful_ambiguity | Under respect, both histories give exactly one unaccented word for a grandson.
theorem respectful_ambiguity (f : Family) (s : Bool) (h : f.depth = 2) :
    histories f s .respect =
      [(.inherited, "yāmundāyaniḥ"), (.elided, "yāmundāyaniḥ")] ∧
    audible f s .respect = audible f s .neutral := by
  constructor
  · rw [histories, (B071.respectfulChoice f ((B071.grandsonThreshold f).2 h)).1]
    cases s <;> rfl
  · simp [audible_table, h]

def withElder : Family :=
  { subject := ⟨90, true⟩, ancestors := [⟨62, false⟩, ⟨27, false⟩, ⟨0, false⟩],
    brothers := [⟨87, true⟩] }

theorem elder_contrast :
    audible withElder true .censure =
      ["yāmundāyaniḥ", "yāmundāyanīyaḥ", "yāmundāyanikaḥ"] ∧
    audible {withElder with brothers := [⟨93, true⟩]} true .censure =
      ["yāmundāyaniḥ"] ∧
    histories withElder true .neutral = [(.elided, "yāmundāyaniḥ")] := by
  rw [audible_table, audible_table]
  decide


/-! ## The two readings of rathakāra

Keep the ordinary and northern alternatives together, as in B071. The
jāti is the lexical reading for rathakāra. Only the other reading of this
base supplies the occupation. We include the exact name lakṣaṇa, a potter,
and the proper name hari + sena. The last compound is segmented before
retroflexion. Its four-letter first member keeps that length after initial
vṛddhi, and its second member has the only dental n targeted here.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.151.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.152.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.153.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.99.htm
-/

inductive Reading where
  | jati | chariotMaker | potter | laksana | harisena
  deriving DecidableEq, Repr

def Reading.source : Reading → String × B071.Use
  | .jati => ("raTakAra", .ordinary)
  | .chariotMaker => ("raTakAra", .artisan)
  | .potter => ("kumBakAra", .artisan)
  | .laksana => ("lakzaRa", .ordinary)
  | .harisena => ("harisena", .ordinary)

def Reading.steps (r : Reading) := B071.personal r.source.1 r.source.2

def dentalSite (w : String) : Option String :=
  let left := w.toList.takeWhile (· != 'n')
  match w.toList.drop left.length with
  | 'n' :: tail => Phonemes.slpToIAST? (String.mk (left ++ B197.inPada left :: tail))
  | _ => none

def properName (w : String) : List String :=
  let l := String.mk (w.toList.take 4)
  let r := String.mk (w.toList.drop 4)
  ((B196.compound l r .proper).flatMap Phonemes.iastToSLP).filterMap dentalSite

def beforeRetroflexion (a : B071.Step) : Option String := do
  let (m, tail) ← match a.affix with
    | .«ṇya» => some (B170.Marker.nit, ['y', 'a'])
    | .«iñ» => some (B170.Marker.nyit, ['i'])
    | _ => none
  let graded := B170.strengthen (.taddhita m false) a.base.toList
  Phonemes.slpToIAST? (String.mk (B158.aiEdit (.tad .other) graded ++ tail))

def nominatives (r : Reading) : List String :=
  (r.steps.filterMap beforeRetroflexion).flatMap fun w =>
    (if r = .harisena then properName w else [w]).flatMap decline

-- coverage: 4.1.151 | chariot_lists | The lexical rathakāra enters ṇya only.
-- coverage: 4.1.152 | chariot_lists | Occupational rathakāra reaches ṇya through the artisan class.
-- coverage: 4.1.153 | chariot_lists | The northern iñ alternative adds a short-i nominative in the occupational reading.
-- connects: Panini.Batch.B071 | Panini.Grammar.Paradigm | chariot_lists | Two separate grounds for ṇya give the same raised a-stem nominative.
theorem chariot_lists :
    nominatives .jati = ["rāthakāryaḥ"] ∧
    nominatives .chariotMaker = ["rāthakāryaḥ", "rāthakāriḥ"] ∧
    nominatives .potter = ["kaumbhakāryaḥ", "kaumbhakāriḥ"] ∧
    nominatives .laksana = ["lākṣaṇyaḥ", "lākṣaṇiḥ"] := by decide

-- coverage: 4.1.152 | sena_order | The lexical sena test precedes retroflexion, and does not match an already retroflexed string.
-- coverage: 8.3.99 | sena_order | The two derivatives of hari + sena get ṣ before the later ṇ.
-- connects: Panini.Batch.B196 | Panini.Batch.B197 | sena_order | Ṣ from the proper-name junction triggers ṇ across e in the derivative.
-- connects: Panini.Batch.B071 | Panini.Batch.B196 | sena_order | Both affix choices are made on the original dental final member.
theorem sena_order :
    Reading.harisena.steps.filterMap beforeRetroflexion = ["hārisenya", "hāriseni"] ∧
    nominatives .harisena = ["hāriṣeṇyaḥ", "hāriṣeṇiḥ"] ∧
    B071.extended "harizeRa" .ordinary = false ∧
    B071.extended "sulakzaRa" .ordinary = false ∧
    B071.extended "kumBakAra" .ordinary = false := by decide


/-- All candidate readings, including both sources of the shared ṇya form. -/
def recover (w : String) : List Reading :=
  [Reading.jati, .chariotMaker, .potter, .laksana, .harisena].filter fun r =>
    (nominatives r).contains w

theorem recover_iff (r : Reading) (w : String) :
    r ∈ recover w ↔ w ∈ nominatives r := by
  have h : r ∈ [Reading.jati, .chariotMaker, .potter, .laksana, .harisena] := by
    cases r <;> decide
  simp only [recover, List.mem_filter, h, true_and, List.contains_iff_mem]

/-- Exactly one spelling loses the distinction between two readings.
In particular the northern form identifies the occupational reading. -/
theorem recover_generated (r : Reading) (w : String) (h : w ∈ nominatives r) :
    recover w = (if w = "rāthakāryaḥ" then [.jati, .chariotMaker] else [r]) := by
  cases r <;>
    simp only [chariot_lists.1, chariot_lists.2.1, chariot_lists.2.2.1,
      chariot_lists.2.2.2, sena_order.2.1, List.mem_cons, List.not_mem_nil,
      or_false] at h
  · subst w; decide
  all_goals rcases h with rfl | rfl <;> decide

theorem reject_unknown (w : String) :
    recover w = [] ↔ ∀ r, w ∉ nominatives r := by
  constructor
  · intro h r hr
    have ha := (recover_iff r w).2 hr
    rw [h] at ha
    contradiction
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    exact h r ((recover_iff r w).1 hr)

example : recover "hārisenyaḥ" = [] ∧ recover "rāthakāriḥ" = [.chariotMaker] := by decide

end Panini.Derivation.NamedFamilies
