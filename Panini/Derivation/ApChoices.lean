import Panini.Batch.B032
import Panini.Batch.B141
import Panini.Batch.B150
import Panini.Batch.B175
import Panini.Derivation.Nominalizer
import Panini.Derivation.StemReplacements
import Panini.Grammar.Visarga

/-!
# From ap and its competitors to recoverable words

A closed sample of action nouns and conventional non-agent names
under 3.3.51–61. The optional grade of grah, vṛñ and bhū is compared
with regular vowel-final verbs, lexical ap, and a change of base
before two suffixes on ad. The stems feed masculine short-a
inflection. The separate accent comparison is confined to ci and
nis + ci before inflection. No prediction is made for pervasion,
Vedic variants, picking by hand, unrelated meanings, or a general
class of preverbs with optional length.

The lexical pairs follow the Kāśikā on 3.3.51–61. Especially important
are the Tattvabodhinī's reference to 6.3.122 for prāvāra, the Nyāsa's
distinction of vṛñ and vṛṅ, and its explanation of medial accent on
niścaya. Numbering below follows the repository's sūtrapāṭha.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.54.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.122.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.4.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.2.144.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.40.htm
-/

namespace Panini.Derivation.ApChoices

open Batch Grammar
open B051 (Affix)
open B063 (Case Count)

/-- Reuse the taught ap and ghañ. The fourth citation is retroflex
ṇa. Inuṇ falls outside the sample and has no transcription here. -/
def taught : Affix → List B008.Phone
  | .ap => Nominalizer.Suffix.ap.phones
  | .ghan => Nominalizer.Suffix.ghan.phones
  | .ac => [B008.oral .a, .c (.stop .palatal .voiceless)]
  | .na => [.c (.stop .retroflex .nasal), B008.oral .a]
  | .inun => []

def markers (a : Affix) :=
  (B008.analyse (.affix false false) (taught a)).flatMap B008.Piece.lost

def overt (a : Affix) := B008.surface (.affix false false) (taught a)
def pit (a : Affix) := (markers a).contains (.c (.stop .labial .voiceless))

def grade (a : Affix) : B170.Marker :=
  if (markers a).contains (.c (.stop .palatal .nasal)) then .nyit
  else if (markers a).contains (.c (.stop .retroflex .nasal)) then .nit
  else .plain

def pitch (a : Affix) := B032.pitch false (pit a)

-- coverage: 3.1.3 | exponents | Initial suffix accent on ac before later lexical and compound rules.
-- coverage: 3.1.4 | exponents | Exactly ap bears the p that gives a low suffix in this inventory.
-- connects: Panini.Batch.B008 | Panini.Batch.B032 | exponents | Recover the accent condition from the markers lost in each of four taught forms.
-- connects: Panini.Batch.B008 | Panini.Batch.B170 | exponents | The two nasal indicators select strengthening despite identical vowel residue.
theorem exponents (a : Affix) (ha : a ≠ .inun) :
    overt a = [B008.oral .a] ∧
    (pitch a = .anudatta ↔ a = .ap) ∧
    (grade a = .nyit ↔ a = .ghan) ∧ (grade a = .nit ↔ a = .na) := by
  cases a <;> first | contradiction | decide

/-- SLP1 at the grade calculation. Only e, o and au occur as diphthong
outputs here. Carry the vowel contact through the internal junction
procedure. In the remaining cases the last sound is a consonant. -/
def write (w : List Char) :=
  StemReplacements.spell (w.flatMap fun x => if x = 'B' then ['b','h'] else [x])

def joinA (w : List Char) : List String :=
  match w.reverse with
  | 'e' :: l => (VowelJunction.primary .internal .e .a).map (·.surface (write l.reverse) "")
  | 'o' :: l => (VowelJunction.primary .internal .o .a).map (·.surface (write l.reverse) "")
  | 'O' :: l => (VowelJunction.primary .internal .au .a).map (·.surface (write l.reverse) "")
  | _ => [write w ++ "a"]

def strengthen (word : String) (a : Affix) : List Char :=
  if (grade a).isNasal then B170.strengthen (.ordinary (grade a)) word.toList
  else B175.regular word.toList .simple {kind := .ardha, first := 'a', pit := pit a}

def member (word : String) (a : Affix) : List String :=
  if overt a = [B008.oral .a] then joinA (strengthen word a) else []

-- coverage: 7.2.115 | dual_grade | Ghañ acts on final ṛ and ū of vṛ and bhū. The plain ap path takes guṇa instead.
-- coverage: 7.3.84 | dual_grade | Short and long i and u sample roots take guṇa before their unmarked suffix vowel.
-- coverage: 6.1.78 | dual_grade | The grades e, o and au yield ay, av and āv before the same a.
-- connects: Panini.Batch.B175 | Panini.Grammar.VowelJunction | dual_grade | The guṇa outputs e and o feed the internal vowel junction.
-- connects: Panini.Batch.B170 | Panini.Grammar.VowelJunction | dual_grade | The stronger au before a yields the long counterpart of ava.
theorem dual_grade :
    strengthen "vf" .ap = "var".toList ∧ strengthen "vf" .ghan = "vAr".toList ∧
    strengthen "BU" .ap = "Bo".toList ∧ strengthen "BU" .ghan = "BO".toList ∧
    member "BU" .ap = ["bhava"] ∧ member "BU" .ghan = ["bhāva"] ∧
    member "ji" .ac = ["jaya"] ∧ member "nI" .ac = ["naya"] ∧
    member "yu" .ap = ["yava"] ∧ member "pU" .ap = ["pava"] := by decide

/-! ## The accent-bearing exception at nis + ci

We begin with the intermediate dental s at the seam. The full earlier
visarga history is immaterial to the local palatal assimilation. Record
one Boolean per vowel, true only for the independent udātta. The root
is monosyllabic with a high vowel. A high suffix displaces that high.
The hypothetical ac analysis is retained only for comparison.
-/

def ciStem (nis : Bool) (a : Affix) : List String :=
  (member "ci" a).filterMap fun s =>
    if nis then
      match s.toList with
      | 'c' :: rest =>
        let pair := B199.contact .internal .dental .sib .palatal (.stop .first)
        some ("ni" ++ Visarga.iast pair.1 ++ Visarga.iast pair.2 ++ String.mk rest)
      | _ => none
    else some s

def ciRight (a : Affix) : B141.Accent :=
  let low := decide (pitch a = .anudatta)
  ⟨low, [!low]⟩

def regularCi (a : Affix) : Option (List Bool) :=
  B141.krtAccent ⟨"nis", "caya", .gati, if a = .ac then .ac else .ap, .action, .ordinary⟩
    ⟨true, []⟩ (ciRight a)

/-- In this one ap entry the explicit accent purpose of niści
prevents the generic final accent from superseding retention. -/
def ciAccent (nis : Bool) (a : Affix) : Option (List Bool) :=
  if !nis then some (ciRight a).slots
  else if a = .ap then some (B141.keepRight ⟨true, []⟩ (ciRight a))
  else regularCi a

def ciReadings (nis : Bool) :=
  (B051.choices .ci (if nis then .nis else .bare) .ordinary).flatMap fun a =>
    (ciStem nis a).map fun stem => (stem, a, ciAccent nis a)

-- coverage: 3.3.56 | ci_contrast | Bare ci gives ac and final acute in caya.
-- coverage: 3.3.58 | ci_contrast | Explicit niści selects ap and prevents the final accent of the hypothetical ac analysis.
-- coverage: 8.4.40 | ci_contrast | Dental s immediately before c becomes ś in the resulting niścaya.
-- connects: Panini.Batch.B051 | Panini.Batch.B199 | ci_contrast | The niści exception and the regular suffix give the same letters after palatal assimilation.
-- connects: Panini.Batch.B032 | Panini.Batch.B141 | ci_contrast | Low ap and right-member retention give a medial high while the generic gati rule alone would give a final high.
theorem ci_contrast :
    ciReadings false = [("caya", .ac, some [false, true])] ∧
    ciReadings true = [("niścaya", .ap, some [false, true, false])] ∧
    ciStem true .ac = ciStem true .ap ∧
    ciAccent true .ac = some [false, false, true] ∧
    regularCi .ap = ciAccent true .ac ∧ regularCi .ap ≠ ciAccent true .ap := by decide

/-! ## One vocabulary with optional and mandatory paths

In the grah entries the request is for a particular lexical reading.
A rain event not meeting the definition of obstruction and a generic
cord are therefore rejected. They do not silently become requests for
the ordinary action. Likewise the name of the cloak requires vṛñ. In
the two vṛ control actions either root is allowed. The preverb before
nī is vi. Bare vyadh is included, with jap also tested after upa.
-/

inductive Cover where
  | vrNy | vrNg
  deriving DecidableEq, Repr

def Cover.root : Cover → B051.Root
  | .vrNy => .vrNy | .vrNg => .vrNg

inductive Plain where
  | ji | nii | yu | puu | dr | gam | vyadh
  deriving DecidableEq, Repr

def Plain.root : Plain → B051.Root
  | .ji => .ji | .nii => .nii | .yu => .yu | .puu => .puu
  | .dr => .dr | .gam => .gam | .vyadh => .vyadh

def Plain.text : Plain → String
  | .ji => "ji" | .nii => "nI" | .yu => "yu" | .puu => "pU"
  | .dr => "df" | .gam => "gam" | .vyadh => "vyaD"

inductive AdPrefix where
  | bare | pra | ni
  deriving DecidableEq, Repr

def AdPrefix.preverb : AdPrefix → B051.Preverb
  | .bare => .bare | .pra => .pra | .ni => .ni

inductive Frame where
  | rain (due fell : Bool)
  | cord (use : B051.CordUse) (merchant : Bool)
  | cover (root : Cover) (cloak : Bool)
  | being (contempt : Bool)
  | pile (nis : Bool)
  | simple (r : Plain)
  | eat (p : AdPrefix)
  | mutter (upa : Bool)
  deriving DecidableEq, Repr

def Frame.suffixes : Frame → List Affix
  | .rain d f => (Nominalizer.choices .ava (.rain d f) B053.action).map (·.affix)
  | .cord u m => (Nominalizer.choices .pra (.cord u m) Nominalizer.instrument).map (·.affix)
  | .cover r c =>
      if c && r != .vrNy then []
      else B051.choices r.root .pra (if c then .cloak else .ordinary)
  | .being c => B051.choices .bhuu .pari (if c then .contempt else .ordinary)
  | .pile b => B051.choices .ci (if b then .nis else .bare) .ordinary
  | .simple r => B051.choices r.root (if r = .nii then .vi else .bare) .ordinary
  | .eat p => (StemReplacements.nouns p.preverb).map (·.suffix)
  | .mutter b => B051.choices .jap (if b then .upa else .bare) .ordinary

/-- The lengthening repertoire of B150 is a sample. Extend it by
the cloak example from the commentary on 3.3.54. The occurrence
of long ā inside vāra is independent of this boundary operation. -/
def coverPrefix (a : Affix) (cloak : Bool) :=
  if a = .ghan && cloak then B150.lengthen "pra" else "pra"

/-- Calculate the full stem before case endings. For ad, keep the
base selected by the suffix and recheck its grade against our actual
marker analysis before joining to the preverb. -/
def build (f : Frame) (a : Affix) : List String :=
  match f with
  | .rain .. => (member "grah" a).map ("ava" ++ ·)
  | .cord .. => (member "grah" a).map ("pra" ++ ·)
  | .cover _ c => (member "vf" a).map (write (coverPrefix a c).toList ++ ·)
  | .being _ => (member "BU" a).map ("pari" ++ ·)
  | .pile nis => ciStem nis a
  | .simple r => (member r.text a).map ((if r = .nii then "vi" else "") ++ ·)
  | .eat p =>
    (StemReplacements.nouns p.preverb).flatMap fun x =>
      if x.suffix = a ∧ write (strengthen (String.mk (StemReplacements.slp x.base)) a) = x.graded
      then (StemReplacements.attach p.preverb x.graded).map (· ++ "a")
      else []
  | .mutter b => (member "jap" a).map ((if b then "upa" else "") ++ ·)

def stems (f : Frame) : List (Affix × String) :=
  f.suffixes.flatMap fun a => (build f a).map (a, ·)

def bases (f : Frame) : List (Affix × String) :=
  (stems f).filterMap fun (a, s) => (Integration.Retroflex.base? s).map (a, ·)

-- coverage: 3.3.51 | grah_paths | Only the obstruction of expected rain licenses the two requested rain entries.
-- coverage: 3.3.52 | grah_paths | A balance cord gives the two grah grades independent of the user's occupation.
-- coverage: 3.3.53 | grah_paths | A rein shares both grades and neither is proposed for the unclassified cord.
-- connects: Panini.Derivation.Nominalizer | Panini.Batch.B175 | grah_paths | The earlier lexical eligibility test feeds a separate generation and comparison of the complete stem list.
theorem grah_paths (d f m : Bool) (u : B051.CordUse) :
    stems (.rain d f) = (if d = true ∧ f = false then
      [(.ap, "avagraha"), (.ghan, "avagrāha")] else []) ∧
    stems (.cord u m) = (if u = .other then [] else
      [(.ap, "pragraha"), (.ghan, "pragrāha")]) ∧
    (stems (.rain d f)).map Prod.snd =
      Nominalizer.derive .ava (.rain d f) B053.action ∧
    (stems (.cord u m)).map Prod.snd =
      Nominalizer.derive .pra (.cord u m) Nominalizer.instrument := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases d <;> cases f <;> rfl
  · cases u <;> cases m <;> rfl
  · cases d <;> cases f <;> rfl
  · cases u <;> cases m <;> rfl

-- coverage: 3.3.54 | cloak_paths | Only vṛñ in the cloak reading allows prāvāra beside pravara.
-- coverage: 6.3.122 | cloak_paths | Apply the attested prefix lengthening for the nonhuman cloak before the ghañ form alone.
-- connects: Panini.Batch.B051 | Panini.Batch.B150 | cloak_paths | The lexical ghañ option supplies a further example of preverb lengthening beyond B150's short list.
theorem cloak_paths (r : Cover) (c : Bool) :
    stems (.cover r c) =
      (if c then if r = .vrNy then [(.ap, "pravara"), (.ghan, "prāvāra")] else []
       else [(.ap, "pravara")]) ∧
    B150.forms "pra" (.ghan "vAra") B150.preverb = ["pra"] ∧
    coverPrefix .ghan true = "prA" ∧ coverPrefix .ap true = "pra" := by
  cases r <;> cases c <;> decide

-- coverage: 3.3.55 | contempt_paths | Paribhava has both readings. Only contempt admits paribhāva.
-- connects: Panini.Batch.B051 | Panini.Grammar.VowelJunction | contempt_paths | The optional suffix decides between two diphthongs and hence two grades of the realized stem.
theorem contempt_paths (c : Bool) :
    stems (.being c) = (if c then [(.ap, "paribhava"), (.ghan, "paribhāva")]
      else [(.ap, "paribhava")]) := by cases c <;> rfl

-- coverage: 3.3.56 | ordinary_paths | Bare ji and vi + nī take ac with both lengths of i represented.
-- coverage: 3.3.57 | ordinary_paths | The two u-vowel examples yu and pū take ap.
-- coverage: 3.3.58 | ordinary_paths | Dṛṅ and gam select lexical ap.
-- coverage: 3.3.61 | ordinary_paths | Bare vyadh and jap take ap while upa plus jap takes ghañ.
theorem ordinary_paths (r : Plain) (u : Bool) :
    stems (.simple r) = [(match r with
      | .ji => (.ac, "jaya") | .nii => (.ac, "vinaya")
      | .yu => (.ap, "yava") | .puu => (.ap, "pava")
      | .dr => (.ap, "dara") | .gam => (.ap, "gama") | .vyadh => (.ap, "vyadha"))] ∧
    stems (.mutter u) = (if u then [(.ghan, "upajāpa")] else [(.ap, "japa")]) := by
  constructor
  · cases r <;> rfl
  · cases u <;> rfl

-- coverage: 3.3.59 | ad_paths | Pra and ni supply ap with ghas, contrasted with unprefixed ghañ.
-- coverage: 3.3.60 | ad_paths | Only ni has a second path where ṇa leaves ad and yields nyāda.
-- connects: Panini.Derivation.StemReplacements | Panini.Batch.B008 | ad_paths | The grade recovered from actual suffix markers agrees with the substitution analysis before preverb contact.
theorem ad_paths (p : AdPrefix) :
    stems (.eat p) = match p with
      | .bare => [(.ghan, "ghāsa")]
      | .pra => [(.ap, "praghasa")]
      | .ni => [(.ap, "nighasa"), (.na, "nyāda")] := by cases p <;> rfl

/-! ## Inverting the inflected forms

The lexicon lists the feature combinations, including failed requests.
Every successful base is computed from the preceding derivation. Even
when two requests have a common form, the inventory of short-a bases
is prefix-free after identifying equal pairs (suffix, base). This allows
the inverse to determine number across different readings and roots.
-/

def frames : List Frame :=
  [.rain false false, .rain false true, .rain true false, .rain true true,
   .cord .suspendBalance false, .cord .suspendBalance true,
   .cord .controlHorses false, .cord .controlHorses true,
   .cord .other false, .cord .other true,
   .cover .vrNy false, .cover .vrNy true, .cover .vrNg false, .cover .vrNg true,
   .being false, .being true, .pile false, .pile true,
   .simple .ji, .simple .nii, .simple .yu, .simple .puu, .simple .dr, .simple .gam,
   .simple .vyadh, .eat .bare, .eat .pra, .eat .ni, .mutter false, .mutter true]

theorem all_frames (f : Frame) : f ∈ frames := by
  cases f with
  | rain x y | cord x y | cover x y => cases x <;> cases y <;> decide
  | being x | pile x | simple x | eat x | mutter x => cases x <;> decide

/-- Neither a hidden rejection by the alphabet parser nor duplication
of one suffix is responsible for the different counts here. -/
theorem complete (f : Frame) :
    (bases f).map Prod.fst = f.suffixes ∧
    (bases f).map (fun x => (x.1, x.2 ++ "a")) = stems f ∧
    f.suffixes.Nodup := by
  cases f with
  | rain x y | cord x y | cover x y => cases x <;> cases y <;> decide +kernel
  | being x | pile x | simple x | eat x | mutter x => cases x <;> decide +kernel

def inventory := frames.flatMap bases

theorem inventory_iff (a : Affix) (b : String) :
    (a,b) ∈ inventory ↔ ∃ f, (a,b) ∈ bases f := by
  simp [inventory, List.mem_flatMap, all_frames]

set_option maxHeartbeats 1600000 in
theorem prefix_free : ∀ x ∈ inventory, ∀ y ∈ inventory,
    x.2.toList <+: y.2.toList → x = y := by decide +kernel

def words (f : Frame) (c : Case) (n : Count) : List String :=
  (bases f).flatMap fun x => Paradigm.forms x.2 .masc c n

structure Reading where
  frame : Frame
  suffix : Affix
  base : String
  cas : Case
  number : Count
  deriving DecidableEq

/-- Eliminate candidates that lack the complete uninflected base
before expanding the shorter list of candidate paradigms. -/
def analyse (w : String) : List Reading :=
  frames.flatMap fun f =>
    (bases f).flatMap fun (a,b) =>
      if b.toList <+: w.toList then
        (Paradigm.search b .masc w).map fun cn => ⟨f, a, b, cn.1, cn.2⟩
      else []

theorem starts {b w : String} {c : Case} {n : Count}
    (h : w ∈ Paradigm.forms b .masc c n) : b.toList <+: w.toList := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp h
  exact ⟨t.toList, rfl⟩

-- connects: Panini.Integration.Retroflex | Panini.Grammar.Paradigm | analyse_iff | A suffix and parsed base survive inversion exactly with a matching inflection, including both ablative spellings.
theorem analyse_iff (w : String) (f : Frame) (a : Affix) (b : String) (c : Case) (n : Count) :
    ⟨f,a,b,c,n⟩ ∈ analyse w ↔ (a,b) ∈ bases f ∧ w ∈ Paradigm.forms b .masc c n := by
  simp only [analyse, List.mem_flatMap]
  constructor
  · rintro ⟨f', _, ⟨a',b'⟩, hb, hw⟩
    split at hw
    · obtain ⟨⟨c',n'⟩, he, eq⟩ := List.mem_map.mp hw
      cases eq
      exact ⟨hb, (Paradigm.mem_search_iff _ _ _ _ _).mp he⟩
    · contradiction
  · rintro ⟨hb, hw⟩
    refine ⟨f, all_frames f, (a,b), hb, ?_⟩
    rw [if_pos (starts hw)]
    exact List.mem_map.mpr ⟨(c,n), (Paradigm.mem_search_iff _ _ _ _ _).mpr hw, rfl⟩

theorem words_iff (w : String) (f : Frame) (c : Case) (n : Count) :
    w ∈ words f c n ↔ ∃ a b, ⟨f,a,b,c,n⟩ ∈ analyse w := by
  simp [words, List.mem_flatMap, Prod.exists, analyse_iff]

theorem same_word {w : String} {x y : Reading} (hx₀ : x ∈ analyse w) (hy₀ : y ∈ analyse w) :
    x.suffix = y.suffix ∧ x.base = y.base ∧ x.number = y.number ∧
      (y.cas, y.number) ∈ Paradigm.readings .masc x.cas x.number := by
  obtain ⟨f,a,b,c,n⟩ := x
  obtain ⟨f',a',b',c',n'⟩ := y
  obtain ⟨h₁,hx⟩ := (analyse_iff ..).mp hx₀
  obtain ⟨h₂,hy⟩ := (analyse_iff ..).mp hy₀
  have i := (inventory_iff ..).mpr ⟨f, h₁⟩
  have j := (inventory_iff ..).mpr ⟨f', h₂⟩
  have h : (a,b) = (a',b') := by
    rcases List.prefix_or_prefix_of_prefix (starts hx) (starts hy) with h | h
    · exact prefix_free _ i _ j h
    · exact (prefix_free _ j _ i h).symm
  cases h
  exact ⟨rfl, rfl, Paradigm.masculine_number hx hy,
    (Paradigm.syncretism_iff ..).mp ⟨w,hx,hy⟩⟩

/-- Once one reading has been found, all further ambiguity factors
into two tests. A different lexical input must yield that very same
suffix and base. The requested cell must be one of the syncretic cells
of the known analysis. The tests work in both directions. -/
theorem alternatives_iff {w : String} {x : Reading} (hx : x ∈ analyse w) (y : Reading) :
    y ∈ analyse w ↔
      y.suffix = x.suffix ∧ y.base = x.base ∧
      (x.suffix, x.base) ∈ bases y.frame ∧
      (y.cas, y.number) ∈ Paradigm.readings .masc x.cas x.number := by
  obtain ⟨f,a,b,c,n⟩ := x
  obtain ⟨f',a',b',c',n'⟩ := y
  constructor
  · intro hy
    obtain ⟨hs,hb,_,hr⟩ := same_word hx hy
    exact ⟨hs.symm, hb.symm, by
      change (a,b) ∈ bases f'
      change a = a' at hs
      change b = b' at hb
      rw [hs, hb]
      exact ((analyse_iff ..).mp hy).1, hr⟩
  · change a' = a ∧ b' = b ∧ (a,b) ∈ bases f' ∧
      (c',n') ∈ Paradigm.readings .masc c n → _
    rintro ⟨rfl, rfl, hb, hr⟩
    rw [← Paradigm.search_exact ((analyse_iff ..).mp hx).2] at hr
    exact (analyse_iff ..).mpr ⟨hb, (Paradigm.mem_search_iff ..).mp hr⟩

/-- Distinguish the two sources of multiple outputs, suffix choice
and the two alternative final dentals in the ablative singular. -/
theorem output_count (f : Frame) (c : Case) (n : Count) :
    (words f c n).length = f.suffixes.length * (if c = .abl ∧ n = .sg then 2 else 1) := by
  rw [words, ← (complete f).1, List.length_map]
  generalize bases f = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, Paradigm.alternatives, ih,
      List.length_cons, Nat.add_mul, Nat.one_mul]
    exact Nat.add_comm _ _

-- connects: Panini.Derivation.Nominalizer | Panini.Grammar.Paradigm | balance_and_rein | Both instrument readings survive as the same two singular instrumentals with retroflex ṇ.
theorem balance_and_rein (merchant : Bool) :
    (words (.cord .suspendBalance merchant) .instr .sg).map ("tulā" ++ ·) =
      ["tulāpragraheṇa", "tulāpragrāheṇa"] ∧
    words (.cord .controlHorses merchant) .instr .sg = ["pragraheṇa", "pragrāheṇa"] ∧
    words (.cord .other merchant) .instr .sg = [] := by
  cases merchant <;> exact ⟨rfl, rfl, rfl⟩

-- connects: Panini.Derivation.StemReplacements | Panini.Grammar.Paradigm | eat_inflection | Independent parsing of each a-stem after attested prefix contact preserves the entire inflected output in all three ad frames.
theorem eat_inflection (p : AdPrefix) (c : Case) (n : Count) :
    words (.eat p) c n = StemReplacements.nounForms p.preverb c n := by
  have hb : bases (.eat p) = (StemReplacements.nouns p.preverb).flatMap fun x =>
      (StemReplacements.attach p.preverb x.graded).map (x.suffix, ·) := by
    cases p <;> rfl
  simp [words, hb, List.flatMap_assoc, List.flatMap_map, StemReplacements.nounForms, Function.comp_def]

theorem observed :
    words (.cover .vrNy true) .nom .sg = ["pravaraḥ","prāvāraḥ"] ∧
    words (.cover .vrNg true) .nom .sg = [] ∧
    words (.being true) .nom .sg = ["paribhavaḥ", "paribhāvaḥ"] ∧
    words (.pile true) .nom .sg = ["niścayaḥ"] ∧
    words (.mutter true) .nom .sg = ["upajāpaḥ"] ∧
    words (.eat .ni) .nom .sg = ["nighasaḥ","nyādaḥ"] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The unlengthened prefix followed by the strengthened vāra
is not an intermediate spelling accepted by the word inverse. -/
example : analyse "pravāraḥ" = [] ∧
    analyse "prāvāraḥ" = [⟨.cover .vrNy true, .ghan, "prāvār", .nom, .sg⟩] ∧
    analyse "nyādaḥ" = [⟨.eat .ni, .na, "nyād", .nom, .sg⟩] := by
  exact ⟨rfl, rfl, rfl⟩

example : analyse "paribhavau" =
    [⟨.being false, .ap, "paribhav", .nom, .du⟩,
     ⟨.being false, .ap, "paribhav", .acc, .du⟩,
     ⟨.being true, .ap, "paribhav", .nom, .du⟩,
     ⟨.being true, .ap, "paribhav", .acc, .du⟩] ∧
    analyse "paribhāvau" =
    [⟨.being true, .ghan, "paribhāv", .nom, .du⟩,
     ⟨.being true, .ghan, "paribhāv", .acc, .du⟩] := by
  exact ⟨rfl, rfl⟩

end Panini.Derivation.ApChoices
