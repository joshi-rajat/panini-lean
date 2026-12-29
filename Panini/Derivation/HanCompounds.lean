import Panini.Derivation.VerbalCompound
import Panini.Grammar.Paradigm
import Panini.Batch.B036
import Panini.Batch.B057
import Panini.Batch.B117
import Panini.Batch.B147
import Panini.Batch.B159
import Panini.Batch.B174
import Panini.Batch.B178
import Panini.Batch.B192

/-!
# Recovering compound analyses from stems

The suffix alone can underdetermine the intended agent. We recover the
first member, preverb, suffix path and every represented reading from a
complete stem. The analyses are those of VerbalCompound for 3.2.49–55
with two adjustments. The non-wish apa rule imposes no human restriction
(the Kāśikā gives the sun for tamas). Its separately coded reading
does not identify the bearer. We also take the explicit cauraghāta
exception with an elephant as agent. For the mark in 52 we take the
human bearer analysis. In 54 the intended ability is an input. A
successful act alone does not supply that reading.

Only the named contrasts are represented. For example the aṇ branch
is not an attempted general treatment of all possible objects. This
window does not include the later past or censure readings, additional
prefixes, the supplementary rājagha, or accents. All forms use IAST.

Kāśikā and Nyāsa
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.52.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.53.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.54.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.55.htm
-/

namespace Panini.Derivation.HanCompounds

open Batch Grammar
open VerbalCompound (Path)
open B042 (Patient)

inductive Object where
  | ordinary (p : Patient)
  | timi | enemy | affliction | darkness | child | head | thief
  deriving DecidableEq, Repr

def Object.source : Object → VerbalCompound.Noun
  | .ordinary p => .patient p
  | .timi => .timi | .enemy => .satru | .affliction => .klesa | .darkness => .tamas
  | .child => .kumara | .head => .siras | .thief => .caura

/-- In this vocabulary only kleśa and tamas are used with apa. A
supplied preverb is checked independently in the event test below. -/
def Object.preverb : Object → B041.Preverb
  | .affliction | .darkness => .apa
  | _ => .bare

inductive Reading where
  | wish | removal | human | bearer | nonhuman | ability | artisan | elephant
  deriving DecidableEq, Repr

def paths (x : Object) : Reading → List Path
  | .wish => VerbalCompound.select ⟨x.source,.wish,.object,.bare⟩
  | .removal => VerbalCompound.early x.source .object .apa
  | .human => VerbalCompound.agent x.source .ordinaryHuman
  | .bearer => VerbalCompound.agent x.source .markBearer
  | .nonhuman => VerbalCompound.agent x.source .nonhuman
  | .ability => VerbalCompound.agent x.source .capableHuman
  | .artisan => VerbalCompound.agent x.source .artisan
  | .elephant => if x = .thief then [.an] else []

def readings : List Reading :=
  [.wish,.removal,.human,.bearer,.nonhuman,.ability,.artisan,.elephant]

/-- An independent semantic description of each choice. The nonhuman
column here refers to B042's eight-object regular sample. -/
def licenses : Object → Path → List Reading
  | .timi, .da | .enemy, .da => [.wish]
  | .affliction, .da | .darkness, .da => [.removal]
  | .child, .nini | .head, .nini => [.human]
  | .thief, .an => [.elephant]
  | .enemy, .an | .ordinary .akhu, .an | .ordinary .hastin, .an
  | .ordinary .pani, .an | .ordinary .tada, .an => [.human]
  | .ordinary .jaya, .tak | .ordinary .pati, .tak => [.bearer,.nonhuman]
  | .ordinary .hastin, .tak | .ordinary .kapata, .tak => [.nonhuman,.ability]
  | .ordinary _, .tak => [.nonhuman]
  | .ordinary .pani, .artisanTak | .ordinary .tada, .artisanTak => [.artisan]
  | _, _ => []

-- connects: Panini.Batch.B041 | Panini.Derivation.VerbalCompound | licenses_eq | A single object and path are tested across wishes, apa, ordinary human aṇ, ṇini and the semantic exceptions.
-- coverage: 3.2.49 | licenses_eq | The two wish objects receive bare ḍa while śatru also admits aṇ on a distinct ordinary reading.
-- coverage: 3.2.50 | licenses_eq | The two apa objects use the non-wish reading independently of the agent's humanity.
-- coverage: 3.2.51 | licenses_eq | Kumāra and underlying śiras select ṇini alone in this window.
-- coverage: 3.2.52 | licenses_eq | The human bearer reading of ṭak is restricted to spouse objects.
-- coverage: 3.2.53 | licenses_eq | Eight ordinary nonhuman readings give ṭak. The explicit caura and elephant example instead has aṇ.
-- coverage: 3.2.54 | licenses_eq | Human ability shares regular ṭak with nonhumans for elephant and door only.
-- coverage: 3.2.55 | licenses_eq | Pāṇi and tāḍa give the exceptional artisan path distinct from their aṇ and ordinary ṭak paths.
theorem licenses_eq (x : Object) (p : Path) :
    readings.filter (fun r => decide (p ∈ paths x r)) = licenses x p := by
  cases x with
  | ordinary o => cases o <;> cases p <;> decide
  | _ => cases p <;> decide

theorem admitted (x : Object) (p : Path) (r : Reading) :
    r ∈ licenses x p ↔ p ∈ paths x r := by
  have hr : r ∈ readings := by cases r <;> decide
  rw [← licenses_eq]
  simp [hr]

/-- The phonology uses the selected path. It is independent of which
reading licensed that path. -/
def surface (x : Object) (p : Path) : String :=
  VerbalCompound.left x.source x.preverb ++ VerbalCompound.iast (VerbalCompound.member p)

/-- Invert the *realized* left member, undoing śīrṣa, hasti and both
apa junctions before the lexical and semantic tests. -/
def undo : String → Option Object
  | "jāyā" => some (.ordinary .jaya) | "pati" => some (.ordinary .pati)
  | "hasti" => some (.ordinary .hastin) | "kapāṭa" => some (.ordinary .kapata)
  | "pāṇi" => some (.ordinary .pani) | "tāḍa" => some (.ordinary .tada)
  | "pitta" => some (.ordinary .pitta) | "ākhu" => some (.ordinary .akhu)
  | "timi" => some .timi | "śatru" => some .enemy
  | "kleśāpa" => some .affliction | "tamopa" => some .darkness
  | "kumāra" => some .child | "śīrṣa" => some .head
  | "caura" => some .thief | _ => none

def leftOf (w : String) (p : Path) :=
  w.dropRight (VerbalCompound.iast (VerbalCompound.member p)).length

def splitStem (w : String) : Option (Object × Path) := do
  let p ← VerbalCompound.read w
  let x ← undo (leftOf w p)
  guard (surface x p = w)
  return (x,p)

private theorem undo_surface (x : Object) (p : Path) :
    undo (leftOf (surface x p) p) = some x := by
  cases x with
  | ordinary o => cases o <;> cases p <;> rfl
  | _ => cases p <;> rfl

/-- The spelling, even before testing the licenses, determines both
the underlying object and the path. In particular losing the final s
in śiras or using a contracted apa does not lose the input lemma. -/
theorem split_iff (w : String) (x : Object) (p : Path) :
    splitStem w = some (x,p) ↔ w = surface x p := by
  constructor
  · intro h
    unfold splitStem at h
    cases hp : VerbalCompound.read w with
    | none => simp [hp] at h
    | some a =>
      cases hx : undo (leftOf w a) with
      | none => simp [hp,hx] at h
      | some b =>
        by_cases he : surface b a = w
        · simp [hp,hx,guard,he] at h
          rcases h with ⟨rfl,rfl⟩
          exact he.symm
        · simp [hp,hx,guard,he] at h
          contradiction
  · rintro rfl
    have h : VerbalCompound.read (surface x p) = some p :=
      VerbalCompound.recover ⟨x.source,.agent .ordinaryHuman,.object,x.preverb⟩ p
    simp [splitStem, h, undo_surface, guard]

structure Analysis where
  object : Object
  path : Path
  reading : Reading
  deriving DecidableEq, Repr

def recover (w : String) : List Analysis :=
  match splitStem w with
  | none => []
  | some (x,p) => (licenses x p).map (Analysis.mk x p)

theorem recover_iff (w : String) (x : Object) (p : Path) (r : Reading) :
    ⟨x,p,r⟩ ∈ recover w ↔ w = surface x p ∧ p ∈ paths x r := by
  rw [← split_iff, ← admitted]
  unfold recover
  cases splitStem w with
  | none => simp
  | some pair =>
    obtain ⟨a,b⟩ := pair
    by_cases hx : a = x <;> by_cases hp : b = p <;> simp [hx,hp]

def shared (w : String) : Prop :=
  w = "jāyāghna" ∨ w = "patighna" ∨ w = "hastighna" ∨ w = "kapāṭaghna"

private theorem meaning_count (x : Object) (p : Path) :
    (licenses x p).length ≤ 2 ∧ ((licenses x p).length = 2 ↔ shared (surface x p)) := by
  unfold shared
  cases x with
  | ordinary o => cases o <;> cases p <;> decide
  | _ => cases p <;> decide

theorem ambiguity (w : String) :
    (recover w).length ≤ 2 ∧ ((recover w).length = 2 ↔ shared w) := by
  unfold recover
  cases h : splitStem w with
  | none =>
    have hn : ¬shared w := by
      rintro (rfl | rfl | rfl | rfl) <;> revert h <;> decide
    simp [hn]
  | some pair =>
    obtain ⟨x,p⟩ := pair
    rw [List.length_map, (split_iff ..).mp h]
    exact meaning_count x p

/-!
## Recoverability with an event supplied

Match a recorded dependent to the event it belongs to. As in 3.1.92
the object condition is independent of the surface case recorded for
an earlier paraphrase. The wish reading additionally uses a clausal
benediction as its meaning test, following the Nyāsa's account of the
paraphrase under 49. It does not inflect the compound for liṅ.
-/

structure Event where
  token : Nat
  governor : Nat
  role : B036.Role
  paraphrase : B036.CaseForm
  preverb : B041.Preverb := .bare
  wanted : List Nat := []
  attained : List Nat := []
  deriving Repr

def lemma (x : Object) : String :=
  if x = .ordinary .hastin then "hastin" else x.source.text

/-- The inherited reference karmaṇi comes from 3.2.1. -/
def accepts (e : Event) (x : Object) (r : Reading) : Bool :=
  let arg : B036.Argument := ⟨(lemma x).toList, e.role, e.paraphrase⟩
  e.token == e.governor && e.preverb == x.preverb &&
    (B036.upapadas B036.Affix.an.origin .locative .patient [arg]).contains arg &&
    (r != .wish || (B057.benediction e.wanted e.attained e.token .clause).contains (.finite .ling))

def eligible (e : Event) (x : Object) (r : Reading) : Prop :=
  e.token = e.governor ∧ e.preverb = x.preverb ∧ e.role = .patient ∧
    (r = .wish → e.token ∈ e.wanted ∧ e.token ∉ e.attained)

def generate (e : Event) (x : Object) (r : Reading) : List String :=
  if accepts e x r then (paths x r).map (surface x) else []

def interpret (e : Event) (w : String) : List Analysis :=
  (recover w).filter fun a => accepts e a.object a.reading

-- connects: Panini.Batch.B036 | Panini.Batch.B057 | accepts_iff | The same event must anchor the upapada and the intended unrealized outcome in the wish paraphrase.
theorem accepts_iff (e : Event) (x : Object) (r : Reading) :
    accepts e x r = true ↔ eligible e x r := by
  have h : B036.underDhato B036.Affix.an.origin = true := by decide
  by_cases hw : e.token ∈ e.wanted ∧ e.token ∉ e.attained <;>
    simp [accepts, eligible, B036.upapada_iff, h, B057.benediction, hw, and_assoc]

theorem interpret_iff (e : Event) (w : String) (x : Object) (p : Path) (r : Reading) :
    ⟨x,p,r⟩ ∈ interpret e w ↔
      eligible e x r ∧ p ∈ paths x r ∧ w = surface x p := by
  simp only [interpret, List.mem_filter, recover_iff, accepts_iff]
  exact ⟨fun h => ⟨h.2,h.1.2,h.1.1⟩, fun h => ⟨⟨h.2.2,h.2.1⟩,h.1⟩⟩

theorem round_trip (e : Event) (w : String) (x : Object) (r : Reading) :
    w ∈ generate e x r ↔ ∃ p, ⟨x,p,r⟩ ∈ interpret e w := by
  simp only [generate, interpret_iff, ← accepts_iff]
  split
  · rename_i h
    simp [h, eq_comm]
  · rename_i h
    simp [h]

example : recover "kleśāpaha" = [⟨.affliction,.da,.removal⟩] ∧
    recover "tamopaha" = [⟨.darkness,.da,.removal⟩] ∧
    recover "śīrṣaghātin" = [⟨.head,.nini,.human⟩] ∧
    recover "śirasghātin" = [] ∧ recover "kumāraghna" = [] := by decide

example : recover "hastighna" =
    [⟨.ordinary .hastin,.tak,.nonhuman⟩,⟨.ordinary .hastin,.tak,.ability⟩] ∧
    recover "hastighāta" = [⟨.ordinary .hastin,.an,.human⟩] ∧
    recover "cauraghāta" = [⟨.thief,.an,.elephant⟩] ∧
    recover "cauraghna" = [] := by decide

example : recover "pāṇigha" = [⟨.ordinary .pani,.artisanTak,.artisan⟩] ∧
    recover "pāṇighna" = [⟨.ordinary .pani,.tak,.nonhuman⟩] ∧
    recover "pāṇighāta" = [⟨.ordinary .pani,.an,.human⟩] := by decide

example :
    let e : Event := {token := 5, governor := 5, role := .patient, paraphrase := .accusative, wanted := [5]}
    interpret e "śatruha" = [⟨.enemy,.da,.wish⟩] ∧
    interpret {e with attained := [5]} "śatruha" = [] ∧
    interpret {e with role := .tool} "śatrughāta" = [] ∧
    interpret {e with governor := 6} "śatrughāta" = [] ∧
    interpret e "tamopaha" = [] ∧
    interpret {e with preverb := .apa} "tamopaha" = [⟨.darkness,.da,.removal⟩] := by decide

/-!
## Change of state with kṛ and bhū

One entity is viewed as a list of parts, measured on the selected
property only. We require that it is the entity undergoing the change,
the property was absent everywhere, and it is subsequently present
somewhere. These are B117's assumptions on the single-item reading.
The input also distinguishes *expressing* the change with cvi from
its mere availability. We show the resulting cvi base for comparison.
No judgment about lyuṭ in competing readings is made here.

B042 gives conventional stems with anusvāra before bh. We compute
the homorganic spelling used in the Kāśikā list on Wikisource, keeping
the distinction of the two bhū suffixes. We use the corresponding
nasal at the compound boundary throughout, without attempting to
enumerate alternative conventions. The supplied grade pairing is
guṇa for khiṣṇuc, vṛddhi for khukañ. The operation before a vowel
then produces av or āv. The spelling of iṣṇu itself is given.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.56.htm
* https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/द्वितीयः_पादः (3.2.56–57)
* https://brijs.github.io/ashtadhyayi-explorer/sutra/3.2.57/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.58.htm
-/

open B042 (Quality ChangeRoot Krt)

def cviRoot : ChangeRoot → B117.Verb
  | .kr => .kr | .bhu => .bhu

structure Change where
  parts : List B117.Part
  subject : Bool
  overt : Bool

def Change.state (e : Change) : B042.Transition :=
  ⟨fun _ => e.parts.any (·.before),fun _ => e.parts.any (·.after),e.overt⟩

def cviBase (q : Quality) (e : Change) (r : ChangeRoot) : Option String :=
  B117.cvi q.text (.item e.parts) e.subject (cviRoot r)

def overtForm (q : Quality) (e : Change) (r : ChangeRoot) : Option String :=
  if e.overt then
    (cviBase q e r).map fun w => B178.ordinary ⟨w.dropRight 1,.a⟩ .cvi
  else none

def novel (e : Change) : Prop :=
  e.subject = true ∧ (∀ p ∈ e.parts, p.before = false) ∧ (∃ p ∈ e.parts, p.after = true)

theorem cvi_iff (q : Quality) (e : Change) (r : ChangeRoot) :
    cviBase q e r = some q.text ↔ novel e := by
  have same : B117.beforeCvi q.text = q.text := by cases q <;> rfl
  have h := B117.cviCriterion q.text (.item e.parts) e.subject (cviRoot r)
  rw [same] at h
  rw [cviBase, h]
  cases r <;> simp [B117.Scope.objects, cviRoot, novel]

def code : Quality → String
  | .adhya => "AQya" | .subhaga => "suBaga" | .sthula => "sTUla"
  | .palita => "palita" | .nagna => "nagna" | .andha => "anDa"
  | .priya => "priya" | .rakta => "rakta"

def bhuBody (grade : Sound) (ending : String) : Option String :=
  match B126.beforeVowel (.p grade) with
  | [.p .a,.p .v] => some ("bhav" ++ ending)
  | [.aa,.p .v] => some ("bhāv" ++ ending)
  | _ => none

def right : Krt → Option String
  | .khyun =>
    let grade := "k" ++ B174.guna 'ṛ'
    match B159.glideAffix true "yu".toList with
    | ['a','n','a'] =>
      let before := grade ++ "a"
      some (before ++ (if Integration.Retroflex.nasalAfter before = 'R' then "ṇ" else "n") ++ "a")
    | _ => none
  | .khisnuc => bhuBody .o "iṣṇu"
  | .khukan => bhuBody .au "uka"
  | _ => none

def formed (q : Quality) (a : Krt) : Option B042.Stem := do
  let y ← right a
  guard (B147.khit (code q) y false = [code q ++ "m"])
  let (contact,onset) := if a = .khyun then
      (B192.Phone.stop .velar .tenuis, Sound.k)
    else (.stop .labial .voicedAsp, .bh)
  guard (B192.nasals B192.ordinary [.vowel .a] .labial contact [] = [.anusvara])
  let m ← (B200.parasavarna .anusvara onset true).findSome? fun
    | .bare .«ṅ» => some "ṅ" | .bare .m => some "m" | _ => none
  return (a,q.text ++ m ++ y)

def changes (q : Quality) (e : Change) (r : ChangeRoot) (role : B042.Role) : List B042.Stem :=
  if e.subject then
    (B042.transformed q e.state r role).filterMap fun x => formed q x.1
  else []

def changed (q : Quality) : ChangeRoot → B042.Role → List B042.Stem
  | .kr,.instrument => [(.khyun,q.text ++ "ṅkaraṇa")]
  | .bhu,.agent => [(.khisnuc,q.text ++ "mbhaviṣṇu"),(.khukan,q.text ++ "mbhāvuka")]
  | _,_ => []

private theorem new_forms (q : Quality) (r : ChangeRoot) (role : B042.Role) :
    changes q ⟨[⟨false,true⟩],true,false⟩ r role =
      if q ≠ .rakta then changed q r role else [] := by
  cases q <;> cases r <;> cases role <;> rfl

-- connects: Panini.Batch.B042 | Panini.Batch.B117 | change_eq | Two independent tests of acquisition agree, but a realized cvi excludes the khit formations.
-- connects: Panini.Batch.B147 | Panini.Batch.B200 | change_eq | Mum before the two different onsets yields distinct homorganic nasal spellings.
-- connects: Panini.Batch.B159 | Panini.Integration.Retroflex | change_eq | The yu expansion supplies the n for retroflexion inside karaṇa.
-- coverage: 3.2.56 | change_eq | Kṛ instrument under the acquisition condition has khyun only without cvi, for the seven named qualities.
-- coverage: 3.2.57 | change_eq | Both bhū agent alternatives inherit the same property test and overt cvi exclusion.
-- coverage: 6.3.67 | change_eq | Vowel-final non-indeclinable quality words receive mum ahead of each of the three khit derivatives.
theorem change_eq (q : Quality) (e : Change) (r : ChangeRoot) (role : B042.Role) :
    changes q e r role =
      if q ≠ .rakta ∧ cviBase q e r = some q.text ∧ e.overt = false then
        changed q r role else [] := by
  have gate : changes q e r role =
      if e.subject = true ∧ e.parts.any (·.before) = false ∧
        e.parts.any (·.after) = true ∧ e.overt = false then
        changes q ⟨[⟨false,true⟩],true,false⟩ r role else [] := by
    by_cases h : q = .rakta
    · simp [changes, B042.transformed, h]
    · cases hs : e.subject <;> cases hb : e.parts.any (·.before) <;>
        cases ha : e.parts.any (·.after) <;> cases ho : e.overt <;>
          simp [changes, B042.transformed, Change.state, hs, hb, ha, ho, h]
  rw [gate,new_forms]
  have absent : e.parts.any (·.before) = false ↔ ∀ p ∈ e.parts, p.before = false := by
    simp
  simp only [cvi_iff, novel, absent, List.any_eq_true, ← and_assoc]
  by_cases h : q = .rakta <;> simp [h, ← and_assoc]

-- connects: Panini.Batch.B117 | Panini.Batch.B178 | overt_iff | Cvi on an actually changing entity feeds final ī, irrespective of membership in the shorter khit list.
theorem overt_iff (q : Quality) (e : Change) (r : ChangeRoot) :
    overtForm q e r = some (q.text.dropRight 1 ++ "ī") ↔ e.overt = true ∧ novel e := by
  by_cases h : novel e
  · have hz := (cvi_iff q e r).mpr h
    cases ho : e.overt <;> simp [overtForm, ho, h, hz, B178.cviA]
  · have hz : cviBase q e r = none := by
      have hx := mt (cvi_iff q e r).mp h
      have hq : B117.beforeCvi q.text = q.text := by cases q <;> rfl
      unfold cviBase B117.cvi B117.offer at hx ⊢
      rw [hq] at hx
      split at hx
      · exact (hx rfl).elim
      · rename_i hg
        exact if_neg hg
    simp [overtForm, hz, h]

/-- In the change-of-state vocabulary, the same closing sequences
distinguish the two roots, roles and three suffixes. -/
structure Result where
  quality : Quality
  root : ChangeRoot
  role : B042.Role
  affix : Krt
  deriving DecidableEq, Repr

def readQuality : String → Option Quality
  | "āḍhya" => some .adhya | "subhaga" => some .subhaga
  | "sthūla" => some .sthula | "palita" => some .palita
  | "nagna" => some .nagna | "andha" => some .andha
  | "priya" => some .priya | _ => none

def endsIn (w y : String) : Bool :=
  w.toList.reverse.take y.length == y.toList.reverse

def parseChange (w : String) : Option Result := do
  if endsIn w "ṅkaraṇa" then
    return ⟨← readQuality (w.dropRight "ṅkaraṇa".length),.kr,.instrument,.khyun⟩
  else if endsIn w "mbhaviṣṇu" then
    return ⟨← readQuality (w.dropRight "mbhaviṣṇu".length),.bhu,.agent,.khisnuc⟩
  else if endsIn w "mbhāvuka" then
    return ⟨← readQuality (w.dropRight "mbhāvuka".length),.bhu,.agent,.khukan⟩
  else none

private theorem parse_list (q : Quality) (r : ChangeRoot) (role : B042.Role)
    (hq : q ≠ .rakta) :
    ∀ u ∈ changed q r role, parseChange u.2 = some ⟨q,r,role,u.1⟩ := by
  cases q <;> cases r <;> cases role <;> first
    | contradiction
    | simp [changed] <;> first | rfl | exact ⟨rfl,rfl⟩

theorem recover_change {q : Quality} {e : Change} {r : ChangeRoot} {role : B042.Role}
    {k : Krt} {w : String} (h : (k,w) ∈ changes q e r role) :
    novel e ∧ e.overt = false ∧ q ≠ .rakta ∧
      parseChange w = some ⟨q,r,role,k⟩ := by
  rw [change_eq] at h
  split at h
  · rename_i ok
    exact ⟨(cvi_iff ..).mp ok.2.1,ok.2.2,ok.1,parse_list q r role ok.1 (k,w) h⟩
  · contradiction

theorem exclusive {q : Quality} {e : Change} {r : ChangeRoot} {role : B042.Role}
    {k : Krt} {w : String} (h : (k,w) ∈ changes q e r role) :
    overtForm q e r = none ∧
    overtForm q { e with overt := true } r = some (q.text.dropRight 1 ++ "ī") := by
  obtain ⟨hn,ho,_⟩ := recover_change h
  refine ⟨by simp [overtForm,ho], (overt_iff ..).mpr ⟨rfl,hn⟩⟩

/-- Require the observed word to agree with the evidence for the
change itself, in addition to recognizing the lexical material. -/
def interpretChange (e : Change) (w : String) : Option Result := do
  let a ← parseChange w
  guard ((a.affix,w) ∈ changes a.quality e a.root a.role)
  return a

theorem change_round_trip (e : Change) (w : String) (a : Result) :
    interpretChange e w = some a ↔ (a.affix,w) ∈ changes a.quality e a.root a.role := by
  constructor
  · unfold interpretChange
    cases hp : parseChange w with
    | none => simp
    | some x =>
      by_cases hx : (x.affix,w) ∈ changes x.quality e x.root x.role
      · simp [guard,hx]
        rintro rfl
        exact hx
      · simp [guard,hx]
        intro h
        contradiction
  · intro h
    have hp : parseChange w = some a := (recover_change h).2.2.2
    simp [interpretChange, hp, guard, h]

example :
    let gain : Change := ⟨[⟨false,true⟩],true,false⟩
    changes .adhya gain .kr .instrument = [(.khyun,"āḍhyaṅkaraṇa")] ∧
    changes .adhya gain .bhu .agent =
      [(.khisnuc,"āḍhyambhaviṣṇu"),(.khukan,"āḍhyambhāvuka")] ∧
    changes .adhya gain .kr .agent = [] ∧
    changes .adhya {gain with overt := true} .bhu .agent = [] ∧
    overtForm .adhya {gain with overt := true} .bhu = some "āḍhyī" ∧
    changes .rakta gain .bhu .agent = [] ∧
    overtForm .rakta {gain with overt := true} .bhu = some "raktī" ∧
    changes .adhya ⟨[⟨true,true⟩],true,false⟩ .kr .instrument = [] := by decide

end Panini.Derivation.HanCompounds
