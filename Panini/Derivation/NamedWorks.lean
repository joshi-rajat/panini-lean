import Panini.Derivation.Provenance
import Panini.Derivation.WordAccent
import Panini.Derivation.Feminine
import Panini.Grammar.Paradigm
import Panini.Batch.B007
import Panini.Batch.B013
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B185

/-!
# Direction, discovery and production under the instrumental, 4.3.112–119

The Kāśikā supplies the sample citations, including the two different
treatments of Sudāman, Vararuci's verses, honey names and the kulālādi list.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
* [Nyāsa on preservation of -an](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.112.htm)
* [Tasi with indeclinable force](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.113.htm)
* [Uras keeps tasi](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.114.htm)
* [Kulālādi](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.118.htm)
* [Nyāsa on the accent of añ versus aṇ](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.119.htm)

Assume a choice to form the derivative and the semantic facts supplied
to B085. A conventional product name is a separate fact from production.
Discovery concerns something independently understood, composition a new
work. This is the B085 sample, including the narrower honey interpretation
there for kṣudrā and bhramara. Treat the maker names as single bases for
initial strengthening. The additional kulālādi examples beyond kulāla
are model predictions on listed makers. Witness cells are citation choices, without a claim
that a derivative is confined to one gender, case or number.
-/

namespace Panini.Derivation.NamedWorks

open Batch Grammar
open B085 (Affix Vibhakti Landmark Scholar Learning Maker Product Usage)

/-- The two direction numbers identify classes. Equality alone matters. -/
inductive Query where
  | sameWay (l : Landmark) (x y : Nat)
  | discovery (s : Scholar) (mode : Learning)
  | made (m : Maker) (p : Product) (u : Usage)
  deriving DecidableEq, Repr

def Query.reading : Query → B085.Reading
  | .sameWay l x y => .direction l x y
  | .discovery s h => .discovery s h
  | .made m p u => .making m p u

def plans (c : Vibhakti) (q : Query) := B085.select c q.reading

theorem instrumental (c : Vibhakti) (q : Query) (a : Affix) :
    a ∈ plans c q ↔ c = .instrumental ∧ a ∈ B085.options q.reading := by
  rw [plans, B085.mem_select]
  cases q <;> rfl

def makerName : Maker → String
  | .vararuci => "vararuci" | .«takṣan» => "takzan" | .«makṣikā» => "makzikA"
  | .«kulāla» => "kulAla" | .«caṇḍāla» => "caRqAla" | .«niṣāda» => "nizAda"
  | .«kumbhakāra» => "kumBakAra" | .«śvapāka» => "SvapAka"
  | .«kṣudrā» => "kzudrA" | .bhramara => "Bramara"
  | .«vaṭara» => "vawara" | .«pādapa» => "pAdapa"

def Query.raw : Query → String
  | .sameWay .«sudāman» .. => "sudAman"
  | .sameWay .himavat .. => "himavat"
  | .sameWay .uras .. => "uras"
  | .discovery .«pāṇini» _ => "pARini"
  | .discovery .«āpiśali» _ => "ApiSali"
  | .made m .. => makerName m

/-- Isolate the n edge to avoid encoding long ā as the short table
representative. The preceding material remains in SLP1. -/
def beforeTas (s : String) : List Char :=
  match s.toList.reverse with
  | 'n' :: rest =>
    let st := B013.svadiStatus s ⟨.t, none, false⟩
    let n := B185.nLopa ⟨[],.n⟩ (B007.isStem .simple) (st == .pada) .other
    rest.reverse ++ n.map B175.code
  | _ => s.toList

def marker : Affix → B170.Marker
  | .«aṇ» => .nit
  | .«añ» | .«vuñ» => .nyit
  | _ => .plain

def front (q : Query) (a : Affix) : List Char :=
  let xs := match q, a with
    | .sameWay .«sudāman» .., .«aṇ» =>
      (B159.nBases (.a "sudAm".toList) (.an .other)).headD []
    | _, .tasi => beforeTas q.raw
    | _, _ => B158.aiEdit (.tad .other) q.raw.toList
  B170.strengthen (.taddhita (marker a) false) xs

def suffix? : Affix → Option (List Char)
  | .«aṇ» | .«añ» => some ['a']
  | .«vuñ» => some (B159.glideAffix true ['v','u'])
  | .cha => some (B159.expandInitial ['C','a'])
  | .tasi => some ['t','a','s']
  | .yat => some ['y','a']
  | _ => none

def make? (q : Query) (a : Affix) : Option String := do
  let ending ← suffix? a
  Phonemes.slpToIAST? (String.mk (front q a ++ ending))

def stems (c : Vibhakti) (q : Query) :=
  (plans c q).filterMap fun a => (make? q a).map (a, ·)

theorem stem_iff (c : Vibhakti) (q : Query) (a : Affix) (w : String) :
    (a,w) ∈ stems c q ↔
      c = .instrumental ∧ a ∈ B085.options q.reading ∧ make? q a = some w := by
  simp [stems, List.mem_filterMap, Prod.mk.injEq, instrumental, and_assoc]

-- coverage: 6.4.167 | two_edges | -an remains before non-patronymic aṇ on Sudāman, in contrast to the provisional ṭi operation.
-- coverage: 8.2.7 | two_edges | The same Sudāman loses only final n at the pada edge before the t of tasi.
-- connects: Panini.Batch.B159 | Panini.Batch.B185 | two_edges | One landmark keeps -an before aṇ and loses n before tasi.
-- connects: Panini.Batch.B013 | Panini.Batch.B185 | two_edges | The svādi status of the base before t supplies the actual pada test for n loss.
theorem two_edges (x : Nat) :
    B158.nEdit (.tad .other) "sudAman".toList = "sudAm".toList ∧
    front (.sameWay .«sudāman» x x) .«aṇ» = "sOdAman".toList ∧
    front (.sameWay .«sudāman» x x) .tasi = "sudAma".toList ∧
    stems .instrumental (.sameWay .«sudāman» x x) =
      [(.«aṇ»,"saudāmana"),(.tasi,"sudāmatas")] := by
  simp only [stems,plans,Query.reading,B085.select,B085.governing,B085.options,
    B085.directional,if_true]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-! ### Stem comparison and the exemplar cells -/

/-- This records availability of the earlier *renderer*. It says
nothing about whether the intended construction is grammatical. -/
def overlap : Query → Bool
  | .sameWay l .. => l == .uras
  | .discovery .. => true
  | .made m .. =>
    [Maker.vararuci,.«makṣikā»,.«kulāla»,.«kṣudrā»,.bhramara,.«vaṭara»,.«pādapa»].contains m

-- connects: Panini.Batch.B085 | Panini.Batch.B170 | agrees | Exact list comparison with the IAST renderer after marked taddhita strengthening, including a separate outcome for each previously unsupported spelling.
-- connects: Panini.Batch.B085 | Panini.Grammar.Phonemes | agrees | The shared examples agree after the SLP1 sound list is read and transcribed, including rejection under a wrong case.
theorem agrees (q : Query) (c : Vibhakti) :
    B085.stems c q.reading =
      if overlap q then some ((stems c q).map Prod.snd) else none := by
  cases q with
  | sameWay l x y =>
    cases l <;> cases c <;> first | rfl | (
      by_cases h : x = y <;>
      simp only [B085.stems,stems,plans,Query.reading,B085.select,
        B085.governing,B085.options,B085.directional,h,if_true,if_false] <;> rfl)
  | discovery s h => cases c <;> cases s <;> cases h <;> rfl
  | made m p u =>
    cases c <;> cases m <;>
      first | rfl | (cases p <;> first | rfl | (cases u <;> rfl))

def atPause (s : String) : List String :=
  match s.toList.reverse with
  | 's' :: rest =>
    let body := String.mk rest.reverse
    if Visarga.atSite body true Visarga.nominal .pause = [.visarga]
    then [body ++ "ḥ"] else []
  | _ => []

def feminine (s : String) (d : B160.Direct) (n : B160.Count) : List String :=
  let stage : B064.AStem := {stem := s, suffixName := "aṇ"}
  if B064.aChoice false .general .ordinary stage = .ngip then
    match s.toList.reverse with
    | 'a' :: rest => Feminine.inflect (String.mk rest.reverse) .ngip d n
    | _ => []
  else []

def cite (q : Query) (a : Affix) (s : String) : List String :=
  match q, a with
  | .sameWay .., .tasi => atPause s
  | .sameWay .., .«aṇ» => feminine s .nom .sg
  | .sameWay .., .yat => (Paradigm.derive? s .masc .nom 1).getD []
  | .made _ .verses _, _ => (Paradigm.derive? s .masc .nom 3).getD []
  | .made _ .treatise _, _ => (Paradigm.derive? s .masc .nom 1).getD []
  | _, _ => (Paradigm.derive? s .neuter .nom 1).getD []

def citations (c : Vibhakti) (q : Query) :=
  (stems c q).flatMap fun x => (cite q x.1 x.2).map (x.1, ·)

theorem citation_iff (c : Vibhakti) (q : Query) (a : Affix) (w : String) :
    (a,w) ∈ citations c q ↔
    c = .instrumental ∧ a ∈ B085.options q.reading ∧
    ∃ s, make? q a = some s ∧ w ∈ cite q a s := by
  unfold citations
  rw [List.mem_flatMap]
  simp only [List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨b,s⟩,h,_,hw,rfl,rfl⟩
    obtain ⟨hc,ha,hs⟩ := (stem_iff ..).mp h
    exact ⟨hc,ha,s,hs,hw⟩
  · rintro ⟨hc,ha,s,hs,hw⟩
    exact ⟨(a,s),(stem_iff ..).mpr ⟨hc,ha,hs⟩,w,hw,rfl,rfl⟩

def directionWords : Landmark → List (Affix × String)
  | .«sudāman» => [(.«aṇ»,"saudāmanī"),(.tasi,"sudāmataḥ")]
  | .himavat => [(.«aṇ»,"haimavatī"),(.tasi,"himavattaḥ")]
  | .uras => [(.yat,"urasyaḥ"),(.tasi,"urastaḥ")]

-- coverage: 4.3.112 | same_direction | Exactly matching direction identifiers in an instrumental query yield the ordinary Sudāman and Himavat adjectives in feminine citation.
-- coverage: 4.3.113 | same_direction | The additional indeclinable forms at pause survive on each of the three landmarks with equal direction identifiers.
-- coverage: 4.3.114 | same_direction | Uras substitutes yat for the ordinary aṇ and keeps tasi, giving urasyaḥ and urastaḥ.
-- coverage: 4.1.15 | same_direction | The aṇ adjectives take ṅīp through ordinary principal suffix selection before feminine nominative singular.
-- connects: Panini.Batch.B085 | Panini.Batch.B064 | same_direction | The chosen aṇ licenses the feminine ending after initial strengthening on two landmarks.
-- connects: Panini.Batch.B085 | Panini.Grammar.Visarga | same_direction | The added tasi is evaluated as an indeclinable with s at pause, without nominal inflection.
theorem same_direction (l : Landmark) (x y : Nat) (c : Vibhakti) :
    citations c (.sameWay l x y) =
      if c = .instrumental ∧ x = y then directionWords l else [] := by
  by_cases he : x = y <;>
    simp only [citations,stems,plans,Query.reading,B085.select,B085.governing,
      B085.options,B085.directional,he,if_true,if_false] <;>
    cases c <;> cases l <;> rfl

def directionAt (l : Landmark) (x : Nat) (d : B160.Direct) (n : B160.Count) :=
  (stems .instrumental (.sameWay l x x)).flatMap fun z =>
    if z.1 = .«aṇ» then feminine z.2 d n else []

-- connects: Panini.Batch.B085 | Panini.Derivation.Feminine | direction_cells | The two aṇ stems supply all six direct feminine cells using the independent ī-stem ending table.
theorem direction_cells (x : Nat) (d : B160.Direct) (n : B160.Count) :
    directionAt .«sudāman» x d n = ["saudāman" ++ Feminine.tail .ngip d n] ∧
    directionAt .himavat x d n = ["haimavat" ++ Feminine.tail .ngip d n] ∧
    directionAt .uras x d n = [] := by
  simp only [directionAt,stems,plans,Query.reading,B085.select,B085.governing,
    B085.options,B085.directional,if_true]
  change Feminine.inflect "saudāman" .ngip d n ++ [] = _ ∧
    Feminine.inflect "haimavat" .ngip d n ++ [] = _ ∧ _
  rw [List.append_nil,List.append_nil,Feminine.inflect_eq,Feminine.inflect_eq]
  exact ⟨rfl,rfl,rfl⟩

/-!
### What a grammar title can identify

Compare the two discoveries with the grammars and student names of
Provenance. Use the neuter nominative singular for the grammar and the
masculine nominative singular for a student. The instrumental names the
source scholar. An agent additionally requires the accusative of the work
and the specified study relation. There is no historical inference.
-/

def sourceCase : B084.Case → Vibhakti
  | .instr => .instrumental
  | .gen => .genitive
  | _ => .other

inductive Role where
  | discovery (mode : Learning) | promulgation | mereRecitation | student
  deriving DecidableEq, Repr

def taughtAs (s : Scholar) (c : B084.Case) (a : B084.Activity) (p : B075.Purpose)
    (gender : Paradigm.Gender) :=
  (Provenance.teaching (.grammar s) c a p).toList.flatMap fun t =>
    (Paradigm.derive? t.text.stem gender .nom 1).getD []

def word (s : Scholar) (c : B084.Case) : Role → List String
  | .discovery h => (citations (sourceCase c) (.discovery s h)).map Prod.snd
  | .promulgation => taughtAs s c .promulgate .alone .neuter
  | .mereRecitation => taughtAs s c .recite .alone .neuter
  | .student => taughtAs s c .promulgate (.agent .acc true false) .masc

def roles : List Role :=
  [.discovery .independently,.discovery .byInstruction,.promulgation,.mereRecitation,.student]

def readings (s : Scholar) (c : B084.Case) (w : String) :=
  roles.filter fun r => (word s c r).contains w

theorem readings_iff (s : Scholar) (c : B084.Case) (w : String) (r : Role) :
    r ∈ readings s c w ↔ w ∈ word s c r := by
  have h : r ∈ roles := by
    cases r with
    | discovery h => cases h <;> decide
    | _ => decide
  simp [readings,h]

def title : Scholar → String
  | .«pāṇini» => "pāṇinīyam"
  | .«āpiśali» => "āpiśalam"

def pupil : Scholar → String
  | .«pāṇini» => "pāṇinīyaḥ"
  | .«āpiśali» => "āpiśalaḥ"

-- coverage: 4.3.115 | discovery_words | Independent discovery and promulgation are indistinguishable in the two neuter titles. Instruction and mere recitation supply no such derivation.
-- connects: Panini.Derivation.Provenance | Panini.Grammar.Paradigm | discovery_words | Two independent derivations meet at the same neuter form, distinct from the pupil with an elided outer ending.
-- connects: Panini.Batch.B085 | Panini.Derivation.Provenance | discovery_words | Compare separate discovery and promulgation tests after noun inflection, with complete inverse lists in the five-role sample.
theorem discovery_words (s : Scholar) (c : B084.Case) :
    word s c (.discovery .independently) = word s c .promulgation ∧
    word s c (.discovery .byInstruction) = [] ∧ word s c .mereRecitation = [] ∧
    readings s c (title s) =
      (if c = .instr then [.discovery .independently,.promulgation] else []) ∧
    readings s c (pupil s) = (if c = .instr then [.student] else []) := by
  cases s <;> cases c <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-! ### Books and conventional product names -/

/-- Suffix labels survive all the way to the citation in the selected
cell. In particular a wrong case cannot produce a surface accidentally
through any of the auxiliary renderers. -/
-- connects: Panini.Batch.B085 | Panini.Grammar.Paradigm | product_paths | All and only the selected production affixes reach the chosen nominal cell, preserving order and multiplicity.
theorem product_paths (m : Maker) (p : Product) (u : Usage) (c : Vibhakti) :
    (citations c (.made m p u)).map Prod.fst = plans c (.made m p u) := by
  cases c <;> first | rfl | (cases p <;> cases m <;> first | rfl | (cases u <;> rfl))

-- coverage: 4.3.116 | authored | Vararuci's verses and treatise qualify even in ordinary description. A carpenter's palace fails the book test.
theorem authored (u : Usage) :
    citations .instrumental (.made .vararuci .verses u) = [(.«aṇ»,"vārarucāḥ")] ∧
    citations .instrumental (.made .vararuci .treatise u) = [(.«aṇ»,"vārarucaḥ")] ∧
    citations .instrumental (.made .«takṣan» .palace u) = [] := by
  exact ⟨rfl,rfl,rfl⟩

def name (m : Maker) (p : Product) := citations .instrumental (.made m p .establishedName)

-- coverage: 4.3.117 | honey | A conventional honey name is required to get mākṣikam from makṣikā in the instrumental.
-- coverage: 4.3.119 | honey | Named honey from kṣudrā or bhramara selects añ. Vaṭara and pādapa use the separate product class in the sample.
theorem honey :
    name .«makṣikā» .honey = [(.«aṇ»,"mākṣikam")] ∧
    citations .instrumental (.made .«makṣikā» .honey .description) = [] ∧
    name .«kṣudrā» .honey = [(.«añ»,"kṣaudram")] ∧
    name .bhramara .honey = [(.«añ»,"bhrāmaram")] ∧
    name .«vaṭara» .otherProduct = [(.«añ»,"vāṭaram")] ∧
    name .«pādapa» .otherProduct = [(.«añ»,"pādapam")] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def artisans : List Maker :=
  [.«kulāla»,.«caṇḍāla»,.«niṣāda»,.«kumbhakāra»,.«śvapāka»]

-- coverage: 4.3.118 | crafts | The five sampled kulālādi makers have exactly the conventional artifact reading for vuñ, with the resulting neuter citations.
-- connects: Panini.Batch.B085 | Panini.Batch.B159 | crafts | Vuñ selected for the five makers expands to aka before neuter inflection, including four bases omitted from the earlier renderer.
theorem crafts (m : Maker) (c : Vibhakti) (u : Usage) :
    (Affix.«vuñ» ∈ (citations c (.made m .artifact u)).map Prod.fst ↔
     c = .instrumental ∧ u = .establishedName ∧ m ∈ artisans) ∧
    artisans.flatMap (fun k => name k .artifact) =
      [(.«vuñ»,"kaulālakam"),(.«vuñ»,"cāṇḍālakam"),(.«vuñ»,"naiṣādakam"),
       (.«vuñ»,"kaumbhakārakam"),(.«vuñ»,"śvāpākakam")] := by
  constructor
  · rw [product_paths]
    exact B085.kulaladi_name c u m
  · rfl

/-!
### An audible distinction in 4.3.119

Apply the Nyāsa's minimal comparison at the derived stem, before sup.
Ordinary aṇ would put the acute on the suffix. With overt añ it is
initial. This is the independent accent pass of WordAccent, ignoring
dependent tones and sentence context. Only these two competing analyses
are compared. The alternative aṇ for kṣudrā etc. is a counterfactual.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.119.htm
-/

open WordAccent (Reading width erase contour aligned)
open B163 (Stem)
open B132 (Pattern acute)

inductive Ending where | ordinary | exceptionAnj
  deriving DecidableEq, Repr

def Ending.label : Ending → Affix
  | .ordinary => .«aṇ»
  | .exceptionAnj => .«añ»

def Ending.marked : Ending → String
  | .ordinary => "aR"
  | .exceptionAnj => "aY"

/-- Same visible suffix, same base strengthening on any production
input. No assertion here that both affixes are licensed. -/
-- connects: Panini.Batch.B085 | Panini.Batch.B170 | segment_merger | The distinct ṇ and ñ markers agree in grade and overt spelling on every B085 production query.
theorem segment_merger (m : Maker) (p : Product) (u : Usage) :
    front (.made m p u) .«aṇ» = front (.made m p u) .«añ» ∧
    make? (.made m p u) .«aṇ» = make? (.made m p u) .«añ» := by
  exact ⟨rfl,rfl⟩

def contourFor (xs : Stem) (e : Ending) :=
  B132.byMarker (width xs - 1) 1 e.marked

def accent (xs : Stem) (e : Ending) :=
  WordAccent.attach (xs ++ [.listed .a]) (contourFor xs e)

/-- Invert the accent independently of knowledge about the product.
This tests the entire segmented reading, including all its consonants. -/
def recognize (xs : Stem) (w : Reading) :=
  [Ending.ordinary,.exceptionAnj].filter fun e => accent xs e == some w

theorem patterns (xs : Stem) (k : Nat) (h : width xs = k+1) :
    contourFor xs .ordinary = acute (k+1) 0 ∧
    contourFor xs .exceptionAnj = acute 0 (k+1) := by
  unfold contourFor
  rw [h]
  exact ⟨rfl,rfl⟩

theorem accent_exists (xs : Stem) (e : Ending) (h : 0 < width xs) :
    ∃ w, accent xs e = some w := by
  unfold accent
  rw [WordAccent.attach_domain,WordAccent.width_append]
  obtain ⟨k,hk⟩ : ∃ k, width xs = k + 1 := ⟨width xs - 1, by omega⟩
  have hw : width [.listed .a] = 1 := rfl
  cases e <;> rw [hw,hk]
  · rw [(patterns xs k hk).1, (B132.one_peak ..).1]
  · rw [(patterns xs k hk).2, (B132.one_peak ..).1, Nat.zero_add]

-- coverage: 6.1.197 | recover_marker | For any base with a surviving vowel, the overt ñ marker of añ makes the initial vowel acute, distinguishing the reading from the suffix accent of aṇ.
-- connects: Panini.Batch.B132 | Panini.Derivation.WordAccent | recover_marker | Reconstruct exactly one of the two affix labels from the tones on a fixed sequence of phones of arbitrary length.
theorem recover_marker (xs : Stem) (e : Ending) (h : 0 < width xs) :
    ∃ w, accent xs e = some w ∧ erase w = xs ++ [.listed .a] ∧
      aligned w ∧ contour w = contourFor xs e ∧ recognize xs w = [e] := by
  obtain ⟨w,hw⟩ := accent_exists xs e h
  obtain ⟨he,hc,ha⟩ := (WordAccent.attach_iff ..).mp hw
  refine ⟨w,hw,he,ha,hc,?_⟩
  obtain ⟨k,hk⟩ : ∃ k, width xs = k + 1 := ⟨width xs - 1, by omega⟩
  have diff : contourFor xs .ordinary ≠ contourFor xs .exceptionAnj := by
    rw [(patterns xs k hk).1,(patterns xs k hk).2]
    exact B132.different_sites (Nat.succ_ne_zero _)
  cases e <;> simp [recognize,accent,WordAccent.attach_iff,he,hc,ha,diff,Ne.symm diff]

/-- Projection to the sounds before the suffix is independent of
the product and usage. Representative fields are ignored by front. -/
def core (m : Maker) :=
  (Phonemes.readSLP? (String.mk (front (.made m .honey .establishedName) .«aṇ»))).getD []

theorem audible_base (m : Maker) : 0 < width (core m) := by
  cases m <;> decide

-- connects: Panini.Grammar.Phonemes | Panini.Batch.B085 | same_phones | The sounds in the two candidate suffix derivations independently reconstruct the same IAST production stem.
theorem same_phones (m : Maker) (p : Product) (u : Usage) (e : Ending) :
    make? (.made m p u) e.label =
      some (Integration.Nasal.spell (core m ++ [.listed .a])) := by
  cases e <;> cases m <;> rfl

def selected (c : Vibhakti) (m : Maker) (p : Product) (u : Usage) :=
  [Ending.ordinary,.exceptionAnj].filter fun e =>
    (plans c (.made m p u)).contains e.label

/-- Only the aṇ and añ alternatives are accentuated here. In
particular vuñ still has an ordinary citation, outside this comparison. -/
def tones (c : Vibhakti) (m : Maker) (p : Product) (u : Usage) :=
  (selected c m p u).filterMap fun e => (accent (core m) e).map (e, ·)

theorem tones_iff (c : Vibhakti) (m : Maker) (p : Product) (u : Usage)
    (e : Ending) (w : Reading) :
    (e,w) ∈ tones c m p u ↔ c = .instrumental ∧
      e.label ∈ B085.produced m p u ∧ accent (core m) e = some w := by
  cases e <;> simp [tones,selected,List.mem_filterMap,Prod.mk.injEq,instrumental,
    Query.reading,B085.options,and_assoc]

/-- Soundness and completeness at the level of a marked stem. A
successful derivation returns the same unaccented stem as before
and determines which of the otherwise segmentally identical suffixes
was used. The independent recognizer has no access to the maker class,
case of the source, product or naming flag. -/
-- coverage: 4.3.119 | marked_product | Every licensed añ product has an aligned accent reading that recovers añ alone, distinguished from any competing ordinary aṇ.
-- connects: Panini.Batch.B085 | Panini.Derivation.WordAccent | marked_product | Actual case and production selection is equivalent to a well-aligned accent reading with the recorded stem and a unique independently recovered suffix.
theorem marked_product (c : Vibhakti) (m : Maker) (p : Product) (u : Usage)
    (e : Ending) :
    (∃ w, (e,w) ∈ tones c m p u ∧ aligned w ∧ recognize (core m) w = [e] ∧
      (e.label,Integration.Nasal.spell (erase w)) ∈ stems c (.made m p u)) ↔
      c = .instrumental ∧ e.label ∈ B085.produced m p u := by
  constructor
  · rintro ⟨w,hw,_⟩
    obtain ⟨hc,he,_⟩ := (tones_iff ..).mp hw
    exact ⟨hc,he⟩
  · rintro ⟨hc,he⟩
    obtain ⟨w,hw,herase,haligned,_,hr⟩ := recover_marker (core m) e (audible_base m)
    refine ⟨w,(tones_iff ..).mpr ⟨hc,he,hw⟩,haligned,hr,(stem_iff ..).mpr ⟨hc,he,?_⟩⟩
    rw [herase,same_phones]

def inspect (m : Maker) (p : Product) :=
  (tones .instrumental m p .establishedName).map fun x =>
    (x.1.label, Integration.Nasal.spell (erase x.2), contour x.2)

-- coverage: 3.1.3 | peak_examples | In mākṣika the overt aṇ carries the high vowel. This is the ordinary suffix accent compared with the four añ examples.
-- coverage: 6.1.197 | peak_examples | All four selected añ product stems have a high first vowel, counting the au of kṣaudra as one nucleus.
theorem peak_examples :
    inspect .«makṣikā» .honey = [(.«aṇ»,"mākṣika",[.low,.low,.udatta])] ∧
    inspect .«kṣudrā» .honey = [(.«añ»,"kṣaudra",[.udatta,.low])] ∧
    inspect .bhramara .honey = [(.«añ»,"bhrāmara",[.udatta,.low,.low])] ∧
    inspect .«vaṭara» .otherProduct = [(.«añ»,"vāṭara",[.udatta,.low,.low])] ∧
    inspect .«pādapa» .otherProduct = [(.«añ»,"pādapa",[.udatta,.low,.low])] ∧
    selected .instrumental .«kṣudrā» .honey .description = [] ∧
    selected .instrumental .«kṣudrā» .honey .establishedName = [.exceptionAnj] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ### An inverse for the inflected production citations -/

def makers : List Maker :=
  [.vararuci,.«takṣan»,.«makṣikā»] ++ artisans ++
    [.«kṣudrā»,.bhramara,.«vaṭara»,.«pādapa»]

def recover (c : Vibhakti) (p : Product) (u : Usage) (wordForm : String) :=
  makers.flatMap fun m =>
    ((citations c (.made m p u)).filter (fun x => x.2 == wordForm)).map (fun x => (m,x.1))

-- connects: Panini.Batch.B085 | Panini.Grammar.Paradigm | recover_iff | Recover the maker and overt affix exactly when production is licensed and its stem leads to the observed inflected form.
theorem recover_iff (m : Maker) (c : Vibhakti) (p : Product) (u : Usage)
    (w : String) (a : Affix) :
    (m,a) ∈ recover c p u w ↔ c = .instrumental ∧ a ∈ B085.produced m p u ∧
      ∃ s, make? (.made m p u) a = some s ∧ w ∈ cite (.made m p u) a s := by
  have h : m ∈ makers := by cases m <;> decide
  change _ ↔ c = .instrumental ∧ a ∈ B085.options (Query.made m p u).reading ∧ _
  rw [← citation_iff, recover, List.mem_flatMap]
  simp only [List.mem_map,List.mem_filter,Prod.mk.injEq,beq_iff_eq]
  constructor
  · rintro ⟨_,_,⟨_,_⟩,⟨hw,rfl⟩,rfl,rfl⟩
    exact hw
  · exact fun hw => ⟨_,h,(a,w),⟨hw,rfl⟩,rfl,rfl⟩

theorem inverse_examples :
    recover .instrumental .verses .description "vārarucāḥ" = [(.vararuci,.«aṇ»)] ∧
    recover .instrumental .treatise .description "vārarucāḥ" = [] ∧
    recover .instrumental .honey .establishedName "kṣaudram" = [(.«kṣudrā»,.«añ»)] ∧
    recover .instrumental .honey .description "kṣaudram" = [] ∧
    recover .genitive .honey .establishedName "kṣaudram" = [] ∧
    recover .instrumental .artifact .establishedName "kaulālakam" = [(.«kulāla»,.«vuñ»)] ∧
    recover .instrumental .artifact .establishedName "kaulālam" = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Derivation.NamedWorks
