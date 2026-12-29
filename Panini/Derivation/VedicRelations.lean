import Panini.Batch.B008
import Panini.Batch.B013
import Panini.Batch.B107
import Panini.Batch.B185
import Panini.Batch.B192
import Panini.Derivation.Register
import Panini.Grammar.Paradigm
import Panini.Grammar.Phonemes

/-!
# Context and word forms for 4.4.133–144

The inputs are analysed SLP1 bases. The Vedic register presupposes the
designation domain of B094. A source is the supporting construction
of a paraphrase, not an ending on the derived word. In a mayaṭ sense
we sample composition only, presupposing an appropriate relation as
in the Kāśikā. The collection and same-sense paraphrases are likewise
supplied. The special svārtha additions in the vārttikas are omitted.
The only ordinary comparison is the competing possession of a thousand
in the ini and aṇ fragment of B107, without claiming exhaustiveness.

The observation is the isolated, unaccented word at pause in a single
illustrative cell per reading. The cells follow the Kāśikā, taking apya
as a neuter nominative, somya in the material sense as a neuter accusative
and nakṣatriya with the dative plural of the svāhā formula. This is not
a prediction of the entire Vedic paradigm. For pūrviṇa the cited retention
of bhis supplements the narrower sample in B160. Examples normalize
external sandhi, including the final visarga of somyāḥ.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.143.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.144.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.10.htm
-/

namespace Panini.Derivation.VedicRelations

open Batch Grammar Integration

inductive Reading where
  | made | prepared | equal | possesses | deserves | material
  | collection | same | maker | state
  deriving DecidableEq, Repr

inductive Source where
  | instrumentalPlural | instrumentalSingular | nom | acc | gen | construed
  deriving DecidableEq, Repr

def Reading.source : Reading → Source
  | .made | .prepared => .instrumentalPlural
  | .equal => .instrumentalSingular
  | .possesses => .nom
  | .deserves => .acc
  | .material | .collection | .same => .construed
  | .maker | .state => .gen

structure Query where
  slp : String
  reading : Reading
  mode : Register.Mode := .vedic
  deriving DecidableEq, Repr

def vedic (s : String) (m : Reading) : Query := ⟨s,m,.vedic⟩

inductive Plan where
  | middle (a : B094.Affix)
  | late (a : B095.Affix)
  | ordinary (a : B107.Operation)
  deriving DecidableEq, Repr

/-- A single material reading crosses the B094/B095 boundary. The
matvartha environment is restricted here to the numeral of 4.4.136. -/
def offers (r : Register.Mode) (s : String) (m : Reading) : List Plan :=
  let u : B094.Usage := if r = .vedic then .vedicName else .elsewhere
  let v : B095.Register := if r = .vedic then .vedic else .ordinary
  match m with
  | .made => (B094.choose u .instrumentalPlural s .made).map .middle
  | .prepared => (B094.choose u .instrumentalPlural s .prepared).map .middle
  | .equal => (B094.choose u .instrumentalSingular s .equal).map .middle
  | .possesses =>
    if s ≠ "sahasra" then []
    else if r = .vedic then (B094.possess u [s] .other).map .middle
    else (B107.graded s false).map .ordinary
  | .deserves => (B094.choose u .accusative s .deserves).map .middle
  | .material => (B094.composedOf u s).map .middle ++ (B095.vedic v s .madeOf).map .late
  | .collection => (B095.vedic v s .collection).map .late
  | .same => (B095.vedic v s .sameSense).map .late
  | .maker => (B095.vedic v s .maker).map .late
  | .state => (B095.vedic v s .state).map .late

def select (q : Query) (k : Source) : List Plan :=
  if k = q.reading.source then
    (Phonemes.slpToIAST? q.slp).toList.flatMap (offers q.mode · q.reading)
  else []

theorem support {q : Query} {k : Source} {p : Plan} (h : p ∈ select q k) :
    k = q.reading.source ∧ ∃ w, Phonemes.slpToIAST? q.slp = some w ∧
      p ∈ offers q.mode w q.reading := by
  simp only [select] at h
  split at h
  · exact ⟨by assumption,by simpa using h⟩
  · contradiction

-- coverage: 4.4.136 | priority | Only the Vedic thousand-possessor replaces both ordinary options by gha in this comparison.
-- connects: Panini.Batch.B094 | Panini.Batch.B107 | priority | On the same numeral and construction the Vedic exception displaces the two ordinary possessive alternatives.
theorem priority (r : Register.Mode) :
    select ⟨"sahasra",.possesses,r⟩ .nom =
      (if r = .vedic then [.middle .gha] else [.ordinary .ini,.ordinary .an]) ∧
    select ⟨"sahasra",.equal,r⟩ .instrumentalSingular =
      (if r = .vedic then [.middle .gha] else []) := by
  cases r <;> decide +kernel

theorem ordinary_scope (s : String) (m : Reading) :
    offers .ordinary s m ≠ [] ↔ s = "sahasra" ∧ m = .possesses := by
  cases m <;> try simp [offers, B094.choose, B094.composedOf, B095.vedic]
  by_cases h : s = "sahasra"
  · subst s; decide
  · simp [h]

-- coverage: 4.4.138 | material_domain | Ya carries over to the soma composition, with a separate supporter from deserving.
-- coverage: 4.4.139 | material_domain | Madhu as material returns to yat.
-- coverage: 4.4.140 | material_domain | Vasu shares the later yat between material and collection, with no other material base in that branch.
-- connects: Panini.Batch.B094 | Panini.Batch.B095 | material_domain | The union of the two material selectors never gives a choice between two suffixes.
theorem material_domain (s : String) :
    offers .vedic s .material =
      if s = "soma" then [.middle .ya] else if s = "madhu" then [.middle .yat]
      else if s = "vasu" then [.late .yat] else [] := by
  by_cases hs : s = "soma"
  · subst s; decide
  by_cases hm : s = "madhu"
  · subst s; decide
  by_cases hv : s = "vasu" <;> simp [offers, B094.composedOf, B095.vedic, hs, hm, hv]


/-! ## Affix realization at the two new boundaries -/

def inStem (s : String) (right : List Char) : Option String := do
  let [v,'n','a'] := right | none
  let left := B158.aiEdit (.tad .other) s.data ++ [v]
  let n := B197.inPada left
  Phonemes.slpToIAST? (String.mk (left ++ [n,'a']))

-- coverage: 8.4.2 | predecessors | The r in pūrva triggers retroflexion through v and either length of i.
-- connects: Panini.Batch.B159 | Panini.Batch.B197 | predecessors | Expanding kha supplies a long vowel before the dental nasal while the ina branch has short i.
theorem predecessors (xs : List Char) :
    B197.inPada (xs ++ ['r','v','i']) = 'R' ∧
    B197.inPada (xs ++ ['r','v','I']) = 'R' ∧
    inStem "pUrva" "ina".data = some "pūrviṇa" ∧
    inStem "pUrva" (B159.expandInitial "Ka".data) = some "pūrvīṇa" := by
  exact ⟨B197.interveners xs ['v','i'] 'r' (by decide) (by decide),
    B197.interveners xs ['v','I'] 'r' (by decide) (by decide), by decide +kernel⟩

def dental : B008.Phone := .c (.stop .dental .voiceless)

def tatil : List B008.Phone :=
  [dental, B008.oral .aa, dental, B008.oral .i, .c .l]

def residue : Option String :=
  let ps := B008.surface (.affix true false) tatil
  (ps.mapM (fun (x : B008.Phone) => match x with
    | .c (.stop .dental .voiceless) => some 't'
    | .v .aa _ _ => some 'ā'
    | .v .i _ _ => some 'i'
    | _ => none)).map String.mk

/-- Status of the support at the t-initial non-possessive affix. -/
def pada (s : String) := B013.svadiStatus s ⟨.t,some .l,false⟩ == .pada

def nasalOptions (atEdge : Bool) : List String :=
  let j := if atEdge then B192.ordinary else B192.Site.internal
  let xs := B192.nasals j [.sib .palatal,.vowel .a] .labial (.stop .dental .tenuis) []
  xs.flatMap fun
    | .anusvara => (B200.parasavarna .anusvara .t atEdge).filterMap fun
      | .anusvara => some "ṃ"
      | .bare .n => some "n"
      | _ => none
    | _ => []

def tatilStems (s : String) : List String :=
  residue.toList.flatMap fun t =>
    match s.data.reverse with
    | 'm' :: xs => (nasalOptions (pada s)).map (String.mk xs.reverse ++ · ++ t)
    | _ => [s ++ t]

-- coverage: 1.3.3 | nasal_boundary | Final l disappears from taught tātil, leaving t as the onset at the join.
-- coverage: 1.4.17 | nasal_boundary | A consonant-initial nonpossessive tātil allows the preceding expression to keep pada status.
-- coverage: 8.3.23 | nasal_boundary | The labial nasal of śam becomes anusvāra at the boundary before tātil.
-- coverage: 8.4.59 | nasal_boundary | Pada-final anusvāra may remain instead of becoming n at dental t.
-- connects: Panini.Batch.B013 | Panini.Batch.B200 | nasal_boundary | The pada designation permits the extra alternative absent from an internal nasal.
-- connects: Panini.Batch.B192 | Panini.Batch.B200 | nasal_boundary | The intermediate anusvāra is the input to dental assimilation.
-- connects: Panini.Batch.B008 | Panini.Batch.B095 | nasal_boundary | The overt residue of tātil combines with śam to include the B095 spelling alongside the written anusvāra.
theorem nasal_boundary (s : String) :
    residue = some "tāti" ∧ pada s = true ∧
    nasalOptions false = ["n"] ∧ nasalOptions true = ["ṃ","n"] ∧
    tatilStems "śam" = ["śaṃtāti","śantāti"] ∧
    B095.vedicStems .vedic "śam" .maker = (tatilStems "śam").tail := by
  exact ⟨by decide +kernel, rfl, by decide +kernel⟩

/-- Use the existing attachment history for ya, yat and gha. The
two additional exponents are computed before the retroflexion scan. -/
def realize (s : String) : Plan → List String
  | .middle .ina => (inStem s "ina".data).toList
  | .middle .kha => (inStem s (B159.expandInitial "Ka".data)).toList
  | .middle .ya => [(Register.attach s .ya).stem]
  | .middle .yat | .late .yat => [(Register.attach s .yat).stem]
  | .middle .gha | .late .gha => [(Register.attach s .gha).stem]
  | .late .tatil => (Phonemes.slpToIAST? s).toList.flatMap tatilStems
  | .ordinary a => (Phonemes.slpToIAST? s).toList.map (B107.realize · a)
  | _ => []

def stems (q : Query) (k : Source) := (select q k).flatMap (realize q.slp)

def overlap : List (Query × Register.Sense) :=
  [(vedic "sahasra" .equal,.equal), (vedic "sahasra" .possesses,.possesses),
   (vedic "soma" .deserves,.deserves), (vedic "soma" .material,.madeOf),
   (vedic "maDu" .material,.madeOf), (vedic "vasu" .material,.madeOf),
   (vedic "vasu" .collection,.collection), (vedic "nakzatra" .same,.same),
   (vedic "nakzatra" .collection,.collection), (vedic "vasu" .same,.same),
   (vedic "maDu" .deserves,.deserves)]

-- connects: Panini.Derivation.Register | Panini.Batch.B095 | agrees | The overlapping eight positive and three negative Vedic queries agree at the stem stage.
theorem agrees : ∀ x ∈ overlap,
    stems x.1 x.1.reading.source = Register.stems .vedic ⟨x.1.slp,x.2⟩ x.2.source := by
  decide +kernel


/-! ## Cells of the cited examples -/

def target (q : Query) : Paradigm.Cell :=
  match q.reading with
  | .made => (.instr,.pl)
  | .deserves => (.nom,.pl)
  | .material =>
    if q.slp = "soma" then (.acc,.sg)
    else if q.slp = "maDu" then (.acc,.pl)
    else (.nom,.sg)
  | .same => if q.slp = "nakzatra" then (.dat,.pl) else (.acc,.sg)
  | _ => (.nom,.sg)

def aGender (q : Query) : Paradigm.Gender :=
  if q.reading = .prepared ∨ q.slp = "nakzatra" ∨
    (q.slp = "soma" ∧ q.reading = .material) then .neuter else .masc

/-- The retained bhis in the first cited reading is a lexical witness,
not a general optional alternative on all a-stems. -/
def bhis (stem : String) : List B160.Ending :=
  if stem = "pūrviṇa" then [.keep .bhis]
  else B160.rewriteSup .vedic ⟨stem.data,.common,false⟩ .bhis

def instrumentals (stem : String) : List String :=
  (Retroflex.base? stem).toList.flatMap fun b =>
    (bhis stem).flatMap fun
      | .keep .bhis =>
        (Phonemes.slpToIAST? (String.mk (Paradigm.grade .pl 'B' ['i','s']))).toList.flatMap
          fun tail => Paradigm.pause (b ++ tail)
      | .replace "ais" => Paradigm.forms b .masc .instr .pl
      | _ => []

-- coverage: 7.1.10 | retained_bhis | In the pūrviṇa example bhis survives, unlike the ordinary treatment of this stem.
-- coverage: 7.3.103 | retained_bhis | Retained plural bhis takes the stem a to e before the final s changes to visarga.
-- connects: Panini.Batch.B160 | Panini.Grammar.Paradigm | retained_bhis | Resolve the ending before choosing between e before bhis and coalescence with ais.
theorem retained_bhis :
    B160.rewriteSup .ordinary ⟨"pūrviṇa".data,.common,false⟩ .bhis = [.replace "ais"] ∧
    bhis "pūrviṇa" = [.keep .bhis] ∧ bhis "pūrvīṇa" = [.replace "ais"] ∧
    Paradigm.grade .pl 'B' ['i','s'] = "eBis".data ∧
    instrumentals "pūrviṇa" = ["pūrviṇebhiḥ"] ∧
    instrumentals "pūrvīṇa" = ["pūrvīṇaiḥ"] := by decide +kernel

/-- In the Vedic nominal windows take the merged am witnessed in
sarvatātim and devatātim. Only the i + m outcome is used. The two
selected endings have identical transitions in either nonneuter gender. -/
def iForms (stem : String) (c : B063.Case) : List String :=
  match stem.data.reverse with
  | 'i' :: xs =>
    let e : B128.Sup := if c = .acc then .am else .su
    (B128.nominal .i .short e .fem .vedic).flatMap fun ys =>
      if ys = ['i','a','m'] then [] else Paradigm.pause (String.mk (xs.reverse ++ ys))
  | _ => []

def inNominative (stem : String) : List String :=
  if B126.endingResidue (.p .n) .neither .su [.p .s] ≠ [] then [] else
  (B151.noun .ordinary .su stem).flatMap fun body =>
    match body.data.reverse with
    | 'n' :: xs =>
      let rest := B185.nLopa ⟨[],.n⟩ true true .other
      (Phonemes.slpToIAST? (String.mk (xs.reverse ++ rest.map B175.code))).toList
    | _ => []

def inflect (q : Query) (p : Plan) (s : String) : List String :=
  match p with
  | .late .tatil => iForms s (target q).1
  | .ordinary .ini => inNominative s
  | _ =>
    if target q = (.instr,.pl) then instrumentals s
    else (Retroflex.base? s).toList.flatMap fun b =>
      Paradigm.forms b (aGender q) (target q).1 (target q).2

structure Trace where
  query : Query
  plan : Plan
  stem : String
  word : String
  deriving Repr, DecidableEq

def derive (q : Query) (k : Source) : List Trace :=
  (select q k).flatMap fun p =>
    (realize q.slp p).flatMap fun s =>
      (inflect q p s).map (Trace.mk q p s)

def words (q : Query) (k : Source) := (derive q k).map Trace.word

theorem derive_iff (q : Query) (k : Source) (t : Trace) :
    t ∈ derive q k ↔ t.query = q ∧ t.plan ∈ select q k ∧
      t.stem ∈ realize q.slp t.plan ∧ t.word ∈ inflect q t.plan t.stem := by
  cases t
  simp only [derive, List.mem_flatMap, List.mem_map, Trace.mk.injEq]
  constructor
  · rintro ⟨p,hp,s,hs,w,hw,rfl,rfl,rfl,rfl⟩; exact ⟨rfl,hp,hs,hw⟩
  · rintro ⟨rfl,hp,hs,hw⟩; exact ⟨_,hp,_,hs,_,hw,rfl,rfl,rfl,rfl⟩

theorem wrong_source {q : Query} {k : Source} (h : k ≠ q.reading.source) :
    derive q k = [] := by simp [derive, select, h]

-- coverage: 4.4.136 | possessive_outputs | The Vedic sahasriyaḥ displaces sahasrī and sāhasraḥ in the two-path comparison.
-- connects: Panini.Batch.B107 | Panini.Batch.B151 | possessive_outputs | The ordinary ini choice supplies the n-stem lengthened by nominative su.
-- connects: Panini.Batch.B151 | Panini.Batch.B185 | possessive_outputs | Su first conditions the long ī, then the exposed final n is removed.
theorem possessive_outputs :
    stems ⟨"sahasra",.possesses,.ordinary⟩ .nom = ["sahasrin","sāhasra"] ∧
    words ⟨"sahasra",.possesses,.ordinary⟩ .nom = ["sahasrī","sāhasraḥ"] ∧
    words (vedic "sahasra" .possesses) .nom = ["sahasriyaḥ"] := by decide +kernel


/-! ## Predictions and inverse -/

abbrev Row := Query × List String

def supported : List Row :=
  [(vedic "pUrva" .made,["pūrviṇebhiḥ","pūrvyaiḥ","pūrvīṇaiḥ"]),
   (vedic "ap" .prepared,["apyam"]),
   (vedic "sahasra" .equal,["sahasriyaḥ"]),
   (vedic "sahasra" .possesses,["sahasriyaḥ"]),
   (⟨"sahasra",.possesses,.ordinary⟩,["sahasrī","sāhasraḥ"]),
   (vedic "soma" .deserves,["somyāḥ"]),
   (vedic "soma" .material,["somyam"]),
   (vedic "maDu" .material,["madhavyān"]),
   (vedic "vasu" .material,["vasavyaḥ"]),
   (vedic "vasu" .collection,["vasavyaḥ"])]

def endings : List Row :=
  [(vedic "nakzatra" .same,["nakṣatriyebhyaḥ"]),
   (vedic "sarva" .same,["sarvatātim"]), (vedic "deva" .same,["devatātim"]),
   (vedic "Siva" .maker,["śivatātiḥ"]), (vedic "Siva" .state,["śivatātiḥ"]),
   (vedic "Sam" .maker,["śaṃtātiḥ","śantātiḥ"]), (vedic "Sam" .state,["śaṃtātiḥ","śantātiḥ"]),
   (vedic "arizwa" .maker,["ariṣṭatātiḥ"]), (vedic "arizwa" .state,["ariṣṭatātiḥ"])]

def examples := supported ++ endings
def inventory := examples.map Prod.fst

-- coverage: 4.4.133 | checked | The three instrumental plurals distinguish ina, ya and kha for what the predecessors made.
-- coverage: 4.4.134 | checked | Instrumental plural ap in preparation yields neuter apyam.
-- coverage: 4.4.135 | checked | Comparison with a thousand yields sahasriyaḥ in the masculine nominative.
-- coverage: 4.4.136 | checked | Possession gives the same Vedic nominative by gha, distinct from the ordinary sample.
-- coverage: 4.4.137 | checked | The cited deserving persons take masculine plural somyāḥ at pause.
-- coverage: 4.4.138 | checked | Ya in composition yields somyam in the cited neuter accusative.
-- coverage: 4.4.139 | checked | Madhu in composition yields madhavyān in the masculine accusative plural.
-- coverage: 4.4.140 | checked | Collective and compositional vasu reach the same masculine singular vasavyaḥ.
-- coverage: 4.4.141 | checked | In the new same-sense heading nakṣatra yields nakṣatriyebhyaḥ in the dative plural.
-- coverage: 4.4.142 | checked | Sarva and deva take tātil separately and the cited singular accusatives retain short i.
-- coverage: 4.4.143 | checked | The three maker paraphrases have genitive support and the last vowel of tāti precedes visarga at pause.
-- coverage: 4.4.144 | checked | All three state readings reproduce the corresponding maker nominatives, including both nasal realizations of śam.
-- connects: Panini.Batch.B095 | Panini.Batch.B128 | checked | Tātil supplies the final i for the distinct su and am paths.
-- connects: Panini.Derivation.Register | Panini.Grammar.Paradigm | checked | The shared stem somya feeds distinct direct endings for the two Kāśikā contexts.
theorem checked : ∀ row ∈ examples,
    words row.1 row.1.reading.source = row.2 ∧
    row.2.Nodup ∧ row.2 ≠ [] := by
  rw [examples, List.forall_mem_append]
  constructor <;> decide +kernel

def allTraces := inventory.flatMap fun q => derive q q.reading.source

def recover (w : String) (hint : Option Source := none) : List Trace :=
  allTraces.filter fun t => t.word == w && (hint.isNone || hint == some t.query.reading.source)

theorem recover_iff (w : String) (hint : Option Source) (t : Trace) :
    t ∈ recover w hint ↔ t.query ∈ inventory ∧
    t ∈ derive t.query t.query.reading.source ∧ t.word = w ∧
    (hint = none ∨ hint = some t.query.reading.source) := by
  simp only [recover, allTraces, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
    Bool.or_eq_true, Option.isNone_iff_eq_none, beq_iff_eq]
  constructor
  · rintro ⟨⟨q,hq,ht⟩,hw,hh⟩
    rw [((derive_iff ..).mp ht).1] at hh ⊢
    exact ⟨hq,ht,hw,hh⟩
  · rintro ⟨hq,ht,hw,hh⟩
    exact ⟨⟨_,hq,ht⟩,hw,hh⟩

theorem inverse (q : Query) (k : Source) (w : String) :
    q ∈ inventory ∧ w ∈ words q k ↔ ∃ t ∈ recover w (some k), t.query = q := by
  constructor
  · rintro ⟨hq,hw⟩
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
    have he := (derive_iff ..).mp ht
    obtain rfl := he.1
    obtain rfl := (support he.2.1).1
    exact ⟨t,(recover_iff ..).mpr ⟨hq,ht,rfl,.inr rfl⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨hq,hd,rfl,hk⟩ := (recover_iff ..).mp ht
    have he : k = t.query.reading.source := by simpa using hk
    rw [he]
    exact ⟨hq,List.mem_map_of_mem hd⟩


/-- All residual ambiguity classes in inventory order. The observations
distinguish the two soma examples by their inflection. This distinction
depends on the cited contexts, since their uninflected stems coincide. -/
def alternatives (q : Query) (withSource : Bool) : List Query :=
  if q.mode = .ordinary then [q]
  else if q.slp = "sahasra" ∧ !withSource then
    [vedic q.slp .equal,vedic q.slp .possesses]
  else if q.slp = "vasu" then [vedic q.slp .material,vedic q.slp .collection]
  else if q.slp ∈ ["Siva","Sam","arizwa"] then [vedic q.slp .maker,vedic q.slp .state]
  else [q]

private theorem classified : ∀ t ∈ allTraces,
    (recover t.word).map Trace.query = alternatives t.query false ∧
    (recover t.word (some t.query.reading.source)).map Trace.query = alternatives t.query true ∧
    (recover t.word).map Trace.plan = List.replicate (alternatives t.query false).length t.plan := by
  decide +kernel

/-- Every accepted form uniquely determines the affix, although it can
have two distinct readings. This includes both outputs of the nasal
choice and the retained bhis example. -/
theorem ambiguity (q : Query) (k : Source) (t : Trace)
    (hq : q ∈ inventory) (ht : t ∈ derive q k) :
    (recover t.word).map Trace.query = alternatives q false ∧
    (recover t.word (some k)).map Trace.query = alternatives q true ∧
    ∀ u ∈ recover t.word, u.plan = t.plan := by
  obtain ⟨rfl,hp,_⟩ := (derive_iff ..).mp ht
  obtain rfl := (support hp).1
  obtain ⟨a,b,h⟩ := classified t (List.mem_flatMap.mpr ⟨_,hq,ht⟩)
  refine ⟨a,b,?_⟩
  intro u hu
  have hm : u.plan ∈ (recover t.word).map Trace.plan := List.mem_map_of_mem hu
  rw [h] at hm
  exact (List.mem_replicate.mp hm).2

theorem controls :
    select (vedic "pUrva" .made) .instrumentalSingular = [] ∧
    select (vedic "ap" .made) .instrumentalPlural = [] ∧
    select (vedic "maDu" .deserves) .acc = [] ∧
    select (vedic "vasu" .same) .construed = [] ∧
    select (vedic "nakzatra" .collection) .construed = [] ∧
    select (vedic "sarvadeva" .same) .construed = [] ∧
    select (vedic "deva" .maker) .gen = [] ∧
    select (vedic "Sam" .state) .acc = [] ∧
    select ⟨"Sam",.state,.ordinary⟩ .gen = [] ∧
    recover "śamtātiḥ" = [] ∧ recover "pūrvinebhiḥ" = [] := by
  decide +kernel


/-! ## Exhaustiveness on the cross-product of supported inputs

The lexicon bounds only the spelling of the base. All ten readings,
both registers and every source can be tried independently. -/

def bases := ["pUrva","ap","sahasra","soma","maDu","vasu","nakzatra","sarva","deva",
  "Siva","Sam","arizwa"]

def readings : List Reading :=
  [.made,.prepared,.equal,.possesses,.deserves,.material,.collection,.same,.maker,.state]

private theorem complete : ∀ s ∈ bases, ∀ m ∈ readings,
    ∀ r ∈ [B093.Register.vedic,.ordinary],
      select ⟨s,m,r⟩ m.source ≠ [] ↔ (⟨s,m,r⟩ : Query) ∈ inventory := by
  decide +kernel

theorem selection_exact (q : Query) (hb : q.slp ∈ bases) (k : Source) :
    select q k ≠ [] ↔ q ∈ inventory ∧ k = q.reading.source := by
  by_cases hk : k = q.reading.source
  · rw [hk, and_iff_left rfl]
    exact complete q.slp hb q.reading (by cases q.reading <;> decide)
      q.mode (by cases q.mode <;> decide)
  · simp [select,hk]

theorem productive (q : Query) (hb : q.slp ∈ bases) (k : Source) :
    words q k ≠ [] ↔ select q k ≠ [] := by
  constructor
  · intro hw he
    simp [words, derive, he] at hw
  · intro ha
    obtain ⟨hq,rfl⟩ := (selection_exact q hb k).mp ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    rw [(checked x hx).1]
    exact (checked x hx).2.2

/-- No list-membership assumption on the query, so arbitrary mixtures
of source, reading and register are included in this equivalence. -/
theorem recovery_exact (q : Query) (hb : q.slp ∈ bases) (k : Source) (w : String) :
    w ∈ words q k ↔ ∃ t ∈ recover w (some k), t.query = q := by
  rw [← inverse]
  refine ⟨fun hw => ⟨?_,hw⟩, And.right⟩
  exact ((selection_exact q hb k).mp ((productive q hb k).mp (List.ne_nil_of_mem hw))).1

end Panini.Derivation.VedicRelations
