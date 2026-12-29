import Panini.Batch.B081
import Panini.Batch.B082
import Panini.Derivation.DeityChoices

/-!
# Local and temporal derivatives at 4.3.38–52

A locative paraphrase supports multiple distinct readings even when the
thing obtained is quite literally the thing bought. The case changes in
4.3.52. Here the nominative names what was mastered (for example night
study), the genitive its possessor. The two pairs of night adjectives
let us test how much of that distinction survives inflection.

The choice to form a taddhita has been made. The caller supplies a
meaningful paraphrase, the intended use of the base and unaccented IAST.
For example *aśvattha* as a time denotes the season of its fruiting.
A *place* includes a container and relative locations. *Fits* here has
the sense of being possible within bounds, with the conventional silk
example entered separately. We assume ordinary language and the examples
of B081 and B082. No general gaṇa recognition or Vedic readings. Empty
results mean that this fragment supplies no analysis. The inversion below
uses a stated finite set of source paraphrases and target genders.

Kāśikāvṛtti ad 4.3.11,14,16,38–53, including the two uses of graiṣmakam
and the contrast between mṛga and ulūka. We follow the feminine reading
avarasamā of the base at 4.3.49 as in B082.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
https://ashtadhyayi.com/sutraani/4/3/49
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.42.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.45.htm
-/

namespace Panini.Derivation.TimeRelations

open Batch Grammar
open B082 (Case Payment Subject)
open DeityChoices (encode iast)

inductive Use where
  | place | time
  deriving DecidableEq, Repr

inductive Reading where
  | made | obtained | bought | skilled | prevalent | fits (ref : B081.Referent)
  | present
  | suitable | flowering | ripening | sown
  | due (what : Payment) | calls (who : Subject) | mastered (owner : Case)
  deriving DecidableEq, Repr

inductive Affix where
  | an | thak | thanj | dhanj | vun | vunj
  deriving DecidableEq, Repr

def asLocative : Case → B081.SupportingCase
  | .loc => .locative
  | _ => .other

def early : B081.Suffix → Option Affix
  | .«aṇ» => some .an | .«ṭhak» => some .thak
  | .«ṭhañ» => some .thanj | .«ḍhañ» => some .dhanj
  | .vun => some .vun | .«vuñ» => some .vunj
  | _ => none

def late : B082.Affix → Option Affix
  | .«aṇ» => some .an | .«ṭhañ» => some .thanj
  | .vun => some .vun | .«vuñ» => some .vunj
  | _ => none

def inherited (w : String) (c : Case) (s : B081.Sense) : List Affix :=
  (B081.derive (asLocative c) s w).filterMap fun p => (B081.visible p).bind early

def later (w : String) (c : Case) (r : B082.Relation) :=
  (B082.select (.time w) c r).filterMap late

/-- The ordinary debt sample and the special prescriptions have
disjoint vocabularies. The presence comparison uses only the two towns. -/
def select (w : String) (c : Case) : Use → Reading → List Affix
  | .place, .made => inherited w c .made
  | .place, .obtained => inherited w c .obtained
  | .place, .bought => inherited w c .bought
  | .place, .skilled => inherited w c .skilled
  | .place, .prevalent => inherited w c .prevalent
  | .place, .fits ref => inherited w c (.fits ref)
  | .place, .present =>
    if w ∈ ["srughna","mathurā"] then
      (B082.select (.nominal w false) c (.present .other)).filterMap late
    else []
  | .time, .suitable => inherited w c .suitable
  | .time, .flowering => inherited w c .flowering
  | .time, .ripening => inherited w c .ripening
  | .time, .sown => inherited w c .sown
  | .time, .due p =>
    inherited w c (.payable (p == .debt)) ++ later w c (.due p)
  | .time, .calls s => later w c (.vyaharati s)
  | .time, .mastered owner => later w c (.endured owner)
  | _, _ => []

/-! ### Independent stem computation

Reuse the first-vowel representation from DeityChoices. Only vowels
need conversion in these bases. At the boundary we first compute the
exponent of ṭh against the intact final of the base. In aupajānuka
the u therefore stands before k. The ṭi of kalāpin falls before
the taddhita. The other examples use ordinary final a/i loss before
a vowel, including the corresponding long vowels. -/

def marker : Affix → B170.Marker
  | .an => .nit | .thak => .kit | .vun => .plain
  | .vunj | .thanj | .dhanj => .nyit

def exponent (b : List Char) : Affix → List Char
  | .an => ['a']
  | .thak | .thanj => B173.thaSuffix (String.mk b) "" ['W','a']
  | .dhanj => B159.expandInitial ['Q','a']
  | .vun | .vunj => B159.glideAffix true ['v','u']

def spell (w : String) (a : Affix) : String :=
  let b := B170.strengthen (.taddhita (marker a) false) (encode w.data)
  let z := exponent b a
  let left := if z.head? = some 'k' then b else
    B158.aiEdit (.tad .other) (B158.nEdit (.tad .other) b)
  iast (left ++ z)

abbrev Form := Affix × String

def derive (w : String) (c : Case) (u : Use) (r : Reading) : List Form :=
  (select w c u r).map fun a => (a, spell w a)

theorem derive_iff (w : String) (c : Case) (u : Use) (r : Reading) (a : Affix) (v : String) :
    (a,v) ∈ derive w c u r ↔ a ∈ select w c u r ∧ spell w a = v := by
  simp only [derive,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,ha,rfl,e⟩
    exact ⟨ha,e⟩
  · rintro ⟨ha,e⟩
    exact ⟨a,ha,rfl,e⟩

def frame (c : Case) : Use → Reading → Bool
  | .time, .due p => c == .loc && p == .debt
  | .time, .calls who => c == .loc && who == .mrga
  | .time, .mastered owner => c == .nom && owner == .gen
  | .time, .suitable | .time, .flowering | .time, .ripening | .time, .sown => c == .loc
  | .place, .made | .place, .obtained | .place, .bought | .place, .skilled
  | .place, .prevalent | .place, .fits _ | .place, .present => c == .loc
  | _, _ => false

-- connects: Panini.Batch.B081 | Panini.Batch.B082 | rejection | Incompatible case, lexical use, payment, animal or possessor blocks both sources of affixes.
theorem rejection (w : String) (c : Case) (u : Use) (r : Reading)
    (h : frame c u r = false) : derive w c u r = [] := by
  suffices select w c u r = [] by simp [derive,this]
  cases r with
  | due p =>
    cases u <;> cases c <;> cases p <;> first | rfl | contradiction
  | calls s => cases u <;> cases c <;> cases s <;> first | rfl | contradiction
  | mastered d => cases u <;> cases c <;> cases d <;> first | rfl | contradiction
  | present =>
    cases u <;> cases c <;> first | rfl | contradiction | (simp only [select]; split <;> rfl)
  | _ => cases u <;> cases c <;> first | rfl | contradiction

private theorem month_iff (w : String) (c : Case) (p : Payment) (a : Affix) :
    a ∈ inherited w c (.payable (p == .debt)) ↔
      c = .loc ∧ p = .debt ∧ w ∈ B081.months ∧ a = .thanj := by
  cases c <;> simp [inherited,B081.payable_iff,asLocative]
  constructor
  · rintro ⟨_,⟨hp,hw,rfl⟩,e⟩
    exact ⟨hp,hw,(Option.some.inj e).symm⟩
  · rintro ⟨hp,hw,rfl⟩
    exact ⟨_,⟨hp,hw,rfl⟩,rfl⟩

private theorem late_vun (w : String) (c : Case) (p : Payment) :
    .vun ∈ later w c (.due p) ↔ B082.Affix.vun ∈ B082.select (.time w) c (.due p) := by
  simp only [later,List.mem_filterMap]
  constructor
  · rintro ⟨a,h,e⟩
    cases a <;> first | exact h | contradiction
  · exact fun h => ⟨_,h,rfl⟩

private theorem late_vunj (w : String) (c : Case) (p : Payment) :
    .vunj ∈ later w c (.due p) ↔ B082.Affix.«vuñ» ∈ B082.select (.time w) c (.due p) := by
  simp only [later,List.mem_filterMap]
  constructor
  · rintro ⟨a,h,e⟩
    cases a <;> first | exact h | contradiction
  · exact fun h => ⟨_,h,rfl⟩

-- coverage: 4.3.48 | vun_debt | Only the three metonymic time names give a plain vun derivative in the combined inventory.
-- connects: Panini.Batch.B081 | Panini.Batch.B082 | vun_debt | Monthly debts cannot add any ungraded aka readings to the three names.
theorem vun_debt (w : String) (c : Case) (u : Use) (p : Payment) (v : String) :
    (.vun,v) ∈ derive w c u (.due p) ↔ u = .time ∧ c = .loc ∧ p = .debt ∧
      w ∈ ["kalāpin","aśvattha","yavabusa"] ∧ spell w .vun = v := by
  cases u <;> simp [derive_iff,select,month_iff,late_vun,B082.debtVun,and_assoc]

-- coverage: 4.3.49 | vunj_debt | The two debt bases and the two with a second option exhaust the graded aka path.
theorem vunj_debt (w : String) (c : Case) (u : Use) (p : Payment) (v : String) :
    (.vunj,v) ∈ derive w c u (.due p) ↔ u = .time ∧ c = .loc ∧ p = .debt ∧
      w ∈ ["grīṣma","avarasamā","saṃvatsara","āgrahāyaṇī"] ∧ spell w .vunj = v := by
  cases u <;> simp [derive_iff,select,month_iff,late_vunj,B082.debtVunj,and_assoc]

-- coverage: 4.3.47 | month_outputs | The actual month and half-month outputs enter the debt reading only and keep ṭhañ.
-- connects: Panini.Batch.B080 | Panini.Batch.B082 | month_outputs | Applying the special debt inventory as well leaves both earlier month stems unchanged.
theorem month_outputs (w : String) (h : w ∈ B081.months) (c : Case) (p : Payment) :
    derive w c .time (.due p) =
      if c = .loc ∧ p = .debt then
        (B080.forms w (.during .ordinary .other)).map (fun v => (.thanj,v))
      else [] := by
  simp [B081.months] at h
  rcases h with rfl | rfl <;> cases c <;> cases p <;> decide

-- coverage: 4.3.44 | sowing | Outside three exceptions all modeled sowing results agree with the ripening results including rejection.
-- coverage: 4.3.45 | sowing | Sowing on the āśvayujī full moon replaces ṭhañ with a single graded vuñ form.
-- coverage: 4.3.46 | sowing | Summer and spring instead add a vuñ form to the ordinary seasonal result.
theorem sowing (w : String) :
    derive w .loc .time .sown =
      if w = "āśvayujī" then [(.vunj,"āśvayujaka")]
      else if w ∈ ["grīṣma","vasanta"] then
        (.vunj,spell w .vunj) :: derive w .loc .time .ripening
      else derive w .loc .time .ripening := by
  split
  · subst w; decide
  split
  · rename_i h
    simp at h
    rcases h with rfl | rfl <;> decide
  · rename_i hn hs
    simp only [derive,select,inherited]
    rw [asLocative,B081.sowing_inherits w (by rw [List.mem_cons,not_or]; exact ⟨hn,hs⟩)]

def seasons := ["grīṣma","vasanta","śarad","śiśira"]

-- coverage: 4.3.43 | normal_time | Ordinary suitability, flowering and ripening inherit exactly the four season and two month spellings.
-- connects: Panini.Batch.B080 | Panini.Batch.B081 | normal_time | Independent temporal rendering agrees prior to the special sowing rules.
theorem normal_time (w : String) (hw : w ∈ seasons ++ B081.months) (r : Reading)
    (hr : r ∈ [.suitable,.flowering,.ripening]) :
    (derive w .loc .time r).map Prod.snd = B080.forms w (.during .ordinary .other) := by
  simp [seasons,B081.months] at hw
  simp at hr
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl <;> decide

def nightForms (w : String) :=
  [(Affix.an,spell w .an),(Affix.thanj,spell w .thanj)]

-- coverage: 4.3.51 | night_transfer | The locative mṛga and no other tested subject receives both night forms.
-- coverage: 4.3.52 | night_transfer | Mastery of the activity uses the identical words with a nominative source and genitive possessor.
-- connects: Panini.Batch.B080 | Panini.Batch.B082 | night_transfer | Both case frames realize exactly the two spellings from 4.3.14 with reversed enumeration.
theorem night_transfer (w : String) (hw : w = "niśā" ∨ w = "pradoṣa")
    (c owner : Case) (s : Subject) :
    (nightForms w).map Prod.snd = (B080.forms w (.during .ordinary .other)).reverse ∧
    derive w c .time (.calls s) =
      (if c = .loc ∧ s = .mrga then nightForms w else []) ∧
    derive w c .time (.mastered owner) =
      (if c = .nom ∧ owner = .gen then nightForms w else []) := by
  rcases hw with rfl | rfl
  all_goals
    refine ⟨by decide,?_,?_⟩
    · cases c <;> cases s <;> decide
    · cases c <;> cases owner <;> decide

/-- Substituting the visually identical vuñ exponent at the wrong
stage changes two grades. Conversely, using the correct grade but
leaving kalāpin intact would introduce an extra syllable. -/
-- coverage: 6.4.144 | marker_effect | Kalāpin loses its final in before vun to give kalāpaka.
-- connects: Panini.Batch.B158 | Panini.Batch.B082 | marker_effect | The non-graded time derivative requires ṭi deletion, with the graded summer form contrasting.
-- connects: Panini.Batch.B159 | Panini.Batch.B170 | marker_effect | Nasal vu becomes aka in both cases while the markers give different first vowels.
theorem marker_effect :
    derive "kalāpin" .loc .time (.due .debt) = [(.vun,"kalāpaka")] ∧
    derive "grīṣma" .loc .time (.due .debt) = [(.vunj,"graiṣmaka")] ∧
    (∀ b, exponent b .vun = exponent b .vunj) ∧
    spell "kalāpin" .vunj = "kālāpaka" ∧
    spell "grīṣma" .vun = "grīṣmaka" ∧
    iast (encode "kalāpin".data ++ exponent [] .vun) ≠ "kalāpaka" := by
  exact ⟨by decide,by decide,fun _ => rfl,by decide,by decide,by decide⟩

-- coverage: 4.3.50 | calendar_debt | In addition to ṭhañ the two longer calendar names have the graded aka option for a debt.
-- connects: Panini.Derivation.DeityChoices | Panini.Batch.B082 | calendar_debt | The deity and bhava readings of the year keep only the ika word, while both month terms coincide throughout.
theorem calendar_debt (w : String) (h : w ∈ ["māsa","ardhamāsa","saṃvatsara"]) :
    let ordinary := DeityChoices.stems w .loc .during
    DeityChoices.stems w .nom DeityChoices.offering = ordinary ∧
    (derive w .loc .time (.due .debt)).map Prod.snd =
      ordinary ++ (if w = "saṃvatsara" then ["sāṃvatsaraka"] else []) ∧
    derive "āgrahāyaṇī" .loc .time (.due .debt) =
      [(.thanj,"āgrahāyaṇika"),(.vunj,"āgrahāyaṇaka")] := by
  simp at h
  rcases h with rfl | rfl | rfl <;> decide +kernel

/-! ### Test lexicon and the inverse problem

The inventory lists the readings to be recovered. It is deliberately
limited to one ordinary item that fits in the town examples, one cloth
example with kośa and one target gender per paraphrase. In particular
we use neuter crop names for the temporal predicates, as in *sasyam*,
and masculine adjectives of an animal and of a student at night.
The singular ending is not part of the case condition on the source.
-/

structure Query where
  word : String
  source : Case
  use : Use
  reading : Reading
  deriving DecidableEq, Repr

def Query.forms (q : Query) := derive q.word q.source q.use q.reading

def Query.gender (q : Query) : Paradigm.Gender :=
  match q.reading with
  | .calls _ | .mastered _ => .masc
  | .fits .cloth => .neuter
  | _ => if q.use = .place then .masc else .neuter

abbrev Row := String × List Form
abbrev Entry := Query × List Form

def group (u : Use) (c : Case) (r : Reading) (rs : List Row) : List Entry :=
  rs.map fun e => (⟨e.1,c,u,r⟩,e.2)

def localReadings : List Reading :=
  [.made,.obtained,.bought,.skilled,.prevalent,.fits .other,.present]

def towns : List Row :=
  [("srughna",[(.an,"sraughna")]),("mathurā",[(.an,"māthura")])]

def locations : List Row :=
  [("upajānu",[(.thak,"aupajānuka")]),("upakarṇa",[(.thak,"aupakarṇika")]),
   ("upanīvi",[(.thak,"aupanīvika")])]

def siteCatalog :=
  (localReadings.flatMap fun r => group .place .loc r towns) ++
    group .place .loc .prevalent locations ++
    group .place .loc (.fits .cloth) [("kośa",[(.dhanj,"kauśeya")])]

-- coverage: 4.3.38 | town_readings | All four production, acquisition, purchase and skill readings remain distinct in the sample.
-- coverage: 4.3.39 | town_readings | Prevalence agrees with the same four outputs in each of two towns.
-- coverage: 4.3.41 | town_readings | Fitting within the town gives the same stem as existing there in this sample.
-- coverage: 4.3.53 | town_readings | The later return to locative presence preserves all seven ordinary town homonyms.
-- connects: Panini.Batch.B081 | Panini.Batch.B082 | town_readings | Compare two town derivatives on the two sides of the temporal section.
theorem town_readings (w : String) (ys : List Form) (hw : (w,ys) ∈ towns)
    (r : Reading) (hr : r ∈ localReadings) :
    derive w .loc .place r = ys := by
  simp [towns] at hw
  simp [localReadings] at hr
  rcases hw with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

-- coverage: 4.3.40 | sites | Three special location words show ṭhak with the two distinct exponents ka and ika.
-- coverage: 4.3.42 | sites | The ḍhañ expansion eya follows strengthened kośa only for the conventional cloth in this sample.
-- connects: Panini.Batch.B081 | Panini.Batch.B173 | sites | The intact final u in upajānu selects k instead of ik in the prevalent reading.
-- connects: Panini.Batch.B081 | Panini.Batch.B159 | sites | The ḍh expansion contributes to the same independent account of the site forms.
theorem sites :
    siteCatalog.map (fun e => e.1.forms) = siteCatalog.map Prod.snd ∧
    derive "kośa" .loc .place (.fits .worm) = [] ∧
    derive "khaḍgakośa" .loc .place (.fits .cloth) = [] ∧
    derive "upajānu" .loc .place .prevalent ≠ derive "upajānu" .loc .place .made := by
  decide +kernel

def growth : List Reading := [.suitable,.flowering,.ripening]

def months : List Row :=
  [("māsa",[(.thanj,"māsika")]),("ardhamāsa",[(.thanj,"ārdhamāsika")])]

def shared : List Row :=
  [("śarad",[(.an,"śārada")]),("śiśira",[(.an,"śaiśira")])] ++ months

def crops : List Row :=
  [("grīṣma",[(.an,"graiṣma")]),("vasanta",[(.an,"vāsanta")]),
   ("āśvayujī",[(.thanj,"āśvayujika")])] ++ shared

def seed : List Row :=
  [("grīṣma",[(.vunj,"graiṣmaka"),(.an,"graiṣma")]),
   ("vasanta",[(.vunj,"vāsantaka"),(.an,"vāsanta")]),
   ("āśvayujī",[(.vunj,"āśvayujaka")])] ++ shared

def debts : List Row :=
  months ++ [("kalāpin",[(.vun,"kalāpaka")]),("aśvattha",[(.vun,"aśvatthaka")]),
    ("yavabusa",[(.vun,"yavabusaka")]),("grīṣma",[(.vunj,"graiṣmaka")]),
    ("avarasamā",[(.vunj,"āvarasamaka")]),
    ("saṃvatsara",[(.thanj,"sāṃvatsarika"),(.vunj,"sāṃvatsaraka")]),
    ("āgrahāyaṇī",[(.thanj,"āgrahāyaṇika"),(.vunj,"āgrahāyaṇaka")])]

def nights : List Row :=
  [("niśā",[(.an,"naiśa"),(.thanj,"naiśika")]),
   ("pradoṣa",[(.an,"prādoṣa"),(.thanj,"prādoṣika")])]

def timeCatalog :=
  (growth.flatMap fun r => group .time .loc r crops) ++
    group .time .loc .sown seed ++ group .time .loc (.due .debt) debts ++
    group .time .loc (.calls .mrga) nights ++ group .time .nom (.mastered .gen) nights

def catalog := siteCatalog ++ timeCatalog

theorem catalog_eq (q : Query) (ys : List Form) (h : (q,ys) ∈ catalog) :
    q.forms = ys := by
  have ht : timeCatalog.map (fun e => e.1.forms) = timeCatalog.map Prod.snd := by
    decide +kernel
  have eq : catalog.map (fun e => e.1.forms) = catalog.map Prod.snd := by
    rw [catalog,List.map_append,sites.1,ht,List.map_append]
  exact List.map_eq_map_iff.mp eq (q,ys) h


structure Analysis where
  query : Query
  form : Form
  deriving DecidableEq, Repr

def inventory := catalog.flatMap fun e => e.2.map (Analysis.mk e.1)

theorem inventory_iff (x : Analysis) :
    x ∈ inventory ↔ x.query ∈ catalog.map Prod.fst ∧ x.form ∈ x.query.forms := by
  obtain ⟨q,f⟩ := x
  simp only [inventory,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨⟨q',ys⟩,h,f',hf,e⟩
    cases e
    exact ⟨⟨(_,ys),h,rfl⟩,by simpa only [catalog_eq _ _ h] using hf⟩
  · rintro ⟨⟨⟨q',ys⟩,h,rfl⟩,hf⟩
    exact ⟨(_,ys),h,_,by simpa only [catalog_eq _ _ h] using hf,rfl⟩

def allForms (x : Analysis) (slot : Paradigm.Cell) :=
  Paradigm.forms (x.form.2.dropRight 1) x.query.gender slot.1 slot.2

def nominative (x : Analysis) :=
  x.form.2 ++ if x.query.gender = .neuter then "m" else "ḥ"

-- connects: Panini.Batch.B082 | Panini.Grammar.Paradigm | nominative_exact | All registered affix paths end in regular a-stems whose singular nominatives agree with the inflectional grammar.
theorem nominative_exact (x : Analysis) (h : x ∈ inventory) :
    x.form ∈ x.query.forms ∧ allForms x (.nom,.sg) = [nominative x] := by
  have all : inventory.map (fun y => y.form.2.dropRight 1 ++ "a") =
      inventory.map (fun y => y.form.2) := by decide +kernel
  have hs : x.form.2.dropRight 1 ++ "a" = x.form.2 := List.map_eq_map_iff.mp all x h
  refine ⟨((inventory_iff x).mp h).2, ?_⟩
  let b := x.form.2.dropRight 1
  have word : ∀ g : Paradigm.Gender, Paradigm.forms b g .nom .sg =
      [b ++ "a" ++ (if g = .neuter then "m" else "ḥ")] := by
    have tm (v : Bool) : Paradigm.tails .masc v .nom .sg = ["aḥ"] := by cases v <;> decide
    have tn (v : Bool) : Paradigm.tails .neuter v .nom .sg = ["am"] := by cases v <;> decide
    intro g
    cases g <;> simp [Paradigm.forms,tm,tn,String.append_assoc] <;> rfl
  change Paradigm.forms b _ .nom .sg = _
  rw [word, show b ++ "a" = x.form.2 from hs]
  rfl

def parse (v : String) := inventory.filter fun x => nominative x == v

theorem parse_iff (v : String) (x : Analysis) :
    x ∈ parse v ↔ x.query ∈ catalog.map Prod.fst ∧ x.form ∈ x.query.forms ∧
      allForms x (.nom,.sg) = [v] := by
  rw [parse,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨h,hv⟩
    exact ⟨((inventory_iff x).mp h).1,((inventory_iff x).mp h).2,
      (nominative_exact x h).2.trans (by rw [hv])⟩
  · rintro ⟨hq,hf,hv⟩
    have h := (inventory_iff x).mpr ⟨hq,hf⟩
    exact ⟨h, List.singleton_inj.mp ((nominative_exact x h).2.symm.trans hv)⟩

/-- Describe ambiguities by lexical classes and technical affix.
The common month forms may be debts, the other two seasonal defaults
do not receive that reading. The optional summer form has a different
kind of debt ambiguity. -/
def readings (x : Analysis) : List Analysis :=
  let w := x.query.word
  let timed := fun r => Analysis.mk ⟨w,.loc,.time,r⟩ x.form
  if w ∈ towns.map Prod.fst then
    localReadings.map fun r => ⟨⟨w,.loc,.place,r⟩,x.form⟩
  else if w ∈ nights.map Prod.fst then
    [timed (.calls .mrga), ⟨⟨w,.nom,.time,.mastered .gen⟩,x.form⟩]
  else if w ∈ crops.map Prod.fst then
    let ordinary := if x.form.1 = .vunj then [] else growth
    let sown := if w = "āśvayujī" ∧ x.form.1 = .thanj then [] else [Reading.sown]
    let due := if w ∈ B081.months ∨ (w = "grīṣma" ∧ x.form.1 = .vunj)
      then [Reading.due .debt] else []
    (ordinary ++ sown ++ due).map timed
  else [x]

/-- Exhaustive equality includes order and multiplicity. -/
theorem recovery (x : Analysis) (h : x ∈ inventory) :
    parse (nominative x) = readings x := by
  have eq : inventory.map (fun y => parse (nominative y)) = inventory.map readings := by
    decide +kernel
  exact List.map_eq_map_iff.mp eq x h

theorem counts :
    catalog.length = 59 ∧ inventory.length = 67 ∧ inventory.Nodup ∧
    (inventory.map nominative).eraseDups.length = 28 := by decide +kernel

def key (x : Analysis) := (x.query.word,x.query.gender,x.form)

/-- The source lemma and technical suffix are recoverable even where
the sense or supporting case is lost. -/
theorem same_key (x y : Analysis) (hx : x ∈ inventory) (hy : y ∈ parse (nominative x)) :
    x.query.word = y.query.word ∧ x.query.gender = y.query.gender ∧ x.form = y.form := by
  have eq : inventory.map (fun z => (readings z).map key) =
      inventory.map (fun z => List.replicate (readings z).length (key z)) := by
    decide +kernel
  have h : key y ∈ (readings x).map key :=
    List.mem_map.mpr ⟨y,(recovery x hx) ▸ hy,rfl⟩
  rw [List.map_eq_map_iff.mp eq x hx] at h
  simpa only [key,Prod.mk.injEq] using (List.eq_of_mem_replicate h).symm

/-- Even observing every singular, dual and plural cell, including
alternative spellings, gives precisely the same candidate analyses. -/
theorem all_cells_iff (x y : Analysis) (hx : x ∈ inventory) :
    y ∈ parse (nominative x) ↔ y ∈ inventory ∧ allForms y = allForms x := by
  constructor
  · intro h
    obtain ⟨_,hg,hf⟩ := same_key x y hx h
    refine ⟨(List.mem_filter.mp h).1,?_⟩
    funext slot
    simp only [allForms,hf,hg]
  · rintro ⟨hy,e⟩
    obtain ⟨hq,hf⟩ := (inventory_iff y).mp hy
    exact (parse_iff _ _).mpr ⟨hq,hf,by rw [e,(nominative_exact x hx).2]⟩

def summer (r : Reading) : Analysis :=
  ⟨⟨"grīṣma",.loc,.time,r⟩,(.vunj,"graiṣmaka")⟩

def night (c : Case) (r : Reading) : Analysis :=
  ⟨⟨"niśā",c,.time,r⟩,(.thanj,"naiśika")⟩

theorem homonyms :
    parse "graiṣmakam" = [summer .sown,summer (.due .debt)] ∧
    parse "naiśikaḥ" = [night .loc (.calls .mrga), night .nom (.mastered .gen)] ∧
    parse "vāsantakam" = [⟨⟨"vasanta",.loc,.time,.sown⟩,(.vunj,"vāsantaka")⟩] ∧
    parse "kālāpakam" = [] := by decide +kernel

private theorem ambiguous {α : Type} (f : Analysis → α) (x y : Analysis)
    (h : parse (nominative x) = [x,y]) (hne : f x ≠ f y) :
    ¬ ∃ g : (Paradigm.Cell → List String) → α, ∀ z ∈ inventory, g (allForms z) = f z := by
  rintro ⟨g,hg⟩
  have hx : x ∈ inventory := (List.mem_filter.mp
    (show x ∈ parse (nominative x) by rw [h]; simp)).1
  have hy : y ∈ parse (nominative x) := by rw [h]; simp
  obtain ⟨hm,he⟩ := (all_cells_iff x y hx).mp hy
  exact hne ((hg x hx).symm.trans ((congrArg g he.symm).trans (hg y hm)))

-- connects: Panini.Batch.B081 | Panini.Batch.B082 | no_decoder | Distinct licensed readings of graiṣmakam and distinct source cases of naiśikaḥ cannot be recovered even from the entire target paradigm.
theorem no_decoder :
    (¬ ∃ g : (Paradigm.Cell → List String) → Reading,
      ∀ x ∈ inventory, g (allForms x) = x.query.reading) ∧
    (¬ ∃ g : (Paradigm.Cell → List String) → Case,
      ∀ x ∈ inventory, g (allForms x) = x.query.source) :=
  ⟨ambiguous (fun x => x.query.reading) (summer .sown) (summer (.due .debt))
    homonyms.1 (by decide),
   ambiguous (fun x => x.query.source) (night .loc (.calls .mrga)) (night .nom (.mastered .gen))
    homonyms.2.1 (by decide)⟩

end Panini.Derivation.TimeRelations
