import Panini.Whole.PlaceNames
import Panini.Whole.TimeRegion
import Panini.Certified.Schools

/-!
# Northern villages, territories and competing śaiṣika grants

This is the derivative branch with a linked locative or genitive
analysis. It takes actual suP before loss, a lexical number inventory,
true immediate compound members, SLP1 and disambiguated lexical and
geographic facts. It computes vṛddha from the parsed source or marked
bhavat, and uses the same occurrence, case and dependency for all
offers. A separate intent index checks the boundary at 4.2.92.

The priority questions are local to this fragment. Follow the Kāśikā
on 104–110, 115, 121–127 in the numbering of the pinned text. In
particular, the Nyāsa at 108 explicitly opposes plural-territory vuñ
to directional Madra añ. At 110 the paladyādi listing overcomes even
the eastern and Vāhīka alternatives (Gomatī, Goṣṭhī). Penultimate k
alone does not give that privilege. See also the Tattvabodhinī on
Śivapura at 109 and the distinction between endings and immediate
members at 106, 110 and 122.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.108.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.109.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.110.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.115.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.122.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.125.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
* For 126 use the project's vaktra and varta text as in RegionalNames.
* https://sanskritvidya.com/hi/panini/4/2/126

Use coherent analyses without other competitors. In particular exclude
gotra, unrelated prior suffixes, simultaneous distinct compound or
geographic exceptions beyond the interactions described above, and
vṛddha northern prastha compounds where 110 and 122 would compete.
Take 106–107, ordinary 109 and the nonlexical branches of 110 as
exceptions to ordinary aṇ. Lexical membership in paladyādi is supplied.
Only the three temporal adverbs of 105 are taken as time sources here.
Output retains technical suffixes and any tuṭ before substitution,
accent or inflection. No derivation of the compounds or accent itself.
-/

namespace Panini.Whole.NorthPlace

open Certified Batch Grammar
open Certified.Schools
open Certified.OriginSense (Residual)
open PlaceNames (Ready)

inductive Region where
  | north | east | vahika | usinara | other
  deriving DecidableEq

structure Request where
  support : Associations.Frame
  genitive : Bool := false
  intended : Nat := 1
  index : List RegionalDerivation.Entry := []
  locality : Schools.Locality := .nonPlace
  region : Region := .other
  numbers : List UsageNumber := [.singular,.dual,.plural]
  compound : Option Members := none
  proper : Bool := false
  finalHigh : Bool := false
  paladi : Bool := false
  target : RegionalNames.Target := .other
  sauvira : Bool := false
  indecl : Bool := false
  ending : AdverbEnding := .other
  importOfWord : Import := .other
  vedic : Bool := false
  time : Bool := false
  markedU : Bool := false

def Request.stem (q : Request) := q.support.source.stem

def frame (q : Request) : OriginSense.Frame where
  stem := q.stem
  relation := .remaining (if q.genitive then .gen else .loc)
  role := if q.genitive then .gen else .loc
  source := q.support.source.token
  head := q.support.focus
  order := q.support.arguments
  links := q.support.dependencies
  indecl := q.indecl
  time := if q.time then .direct else .nonTemporal

def lex (q : Request) : Lex where
  sense := (frame q).relation
  time := (frame q).time
  indecl := q.indecl
  adverbEnding := q.ending
  importOfWord := q.importOfWord
  vedic := q.vedic
  locality := q.locality
  northern := q.region == .north
  eastern := q.region == .east
  name := q.proper
  finalHigh := q.finalHigh
  paladi := q.paladi
  compound := q.compound
  numbers := q.numbers

def number : UsageNumber → RegionalNames.Number
  | .singular => .singular
  | .dual => .dual
  | .plural => .plural

def facts (q : Request) (v : Bool) : RegionalNames.Facts where
  vrddha := v
  locality := match q.locality with
    | .nonPlace => .none
    | .village => .village
    | .borderVillage => .borderVillage
    | .janapada => .territory
    | .borderJanapada => .borderTerritory
    | _ => .other
  desert := q.locality == .desert
  eastern := q.region == .east
  numbers := q.numbers.map number
  finalMember := q.compound.map Members.last
  target := q.target
  sauvira := q.sauvira

/-- For nonplace sources the neutral geographic view is used only for
parsing, the non-eastern vowel test, and the two ordinary grants.
Only real places can enter PlaceNames.select. -/
def view (q : Request) : PlaceNames.Request where
  frame := frame q
  intended := q.intended
  index := q.index
  reading := if q.locality == .nonPlace then .place false else
    match q.region with
    | .vahika => .vahika false
    | .usinara => .vahika true
    | r => .place (r == .east)

def citation (q : Request) : B004.Citation :=
  B004.bare q.stem ++ if q.markedU then [.marked 'u'] else []

def designation (q : Request) (xs : B163.Stem) :=
  PlaceNames.mark (view q) xs || (q.stem == "Bavat" && Technical.pronounRun (citation q))

def Designated (q : Request) (xs : B163.Stem) :=
  PlaceNames.Vrddha (view q) xs ∨ q.stem = "Bavat" ∧ Technical.pronounSpec (citation q)

theorem designation_iff (q : Request) (xs : B163.Stem) :
    designation q xs = true ↔ Designated q xs := by
  simp only [designation, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    PlaceNames.mark_iff, Technical.exactTyadadi.iff_spec, Designated]

def actual (q : Request) : Option UsageNumber :=
  match q.support.source.ending with
  | .sup i => some (match i.val % 3 with | 0 => .singular | 1 => .dual | _ => .plural)
  | _ => none

def Qualified (q : Request) :=
  Associations.Related q.support (residual.row (lex q)) ∧ residual.meaning (lex q)

def InScope (q : Request) :=
  Qualified q ∧ (∃ n, actual q = some n ∧ n ∈ q.numbers) ∧
  (q.markedU = false ∨ q.stem = "Bavat" ∧ q.locality = .nonPlace) ∧
  (q.time = false ∨ q.indecl = true ∧
    (q.stem = "Ezamas" ∨ q.stem = "hyas" ∨ q.stem = "Svas"))

def eligible (q : Request) :=
  (Associations.linked q.support (residual.row (lex q)) && residual.test (lex q)) &&
  (actual q).any (q.numbers.contains ·) &&
  (!q.markedU || (q.stem == "Bavat" && q.locality == .nonPlace)) &&
  (!q.time || (q.indecl && ["Ezamas","hyas","Svas"].contains q.stem))

theorem eligible_iff (q : Request) : eligible q = true ↔ InScope q := by
  cases h : actual q <;>
    simp [eligible, InScope, Qualified, Associations.linked_iff, residual.check, h, and_assoc]

/-! Extract competing grounds with both certified interfaces at the
same source. The number inventory is lexical, distinct from actual. -/

def check (q : Request) (p : Selection Lex) (t : String) :=
  propose residual p ⟨q.support,lex q,q.support.source.token,q.stem,.add t⟩

private theorem check_iff {ref : String} {p : Selection Lex}
    {P : String → Lex → String → Prop}
    (e : RuleExact ref (propose residual p) (Accepts residual P))
    {q : Request} (hq : Qualified q) (t : String) :
    check q p t = true ↔ P q.stem (lex q) t := by
  simp [check, e.iff_spec, Accepts, Law, hq.1, hq.2, Request.stem]

def grant (q : Request) (v : Bool) (p : RegionalNames.Selection) (t : String) :=
  RegionalNames.choose p ⟨frame q, facts q v, q.support.source.token,q.stem,.grant t⟩

private theorem grant_iff {ref : String} {p : RegionalNames.Selection}
    {P : String → RegionalNames.Facts → String → Prop}
    (e : RuleExact ref (RegionalNames.choose p) (RegionalNames.Accepts P))
    {q : Request} (hq : Residual (frame q)) (v : Bool) (t : String) :
    grant q v p t = true ↔ P q.stem (facts q v) t := by
  rw [grant, e.iff_spec]
  simp only [RegionalNames.Accepts, RegionalNames.Law, hq, RegionalNames.Act.grant.injEq,
    exists_eq_left, true_and]
  simp [frame]

def Northern (q : Request) := Village q.locality ∧ q.region = .north ∧
  3 ≤ (B078.vowels q.stem.toList).length ∧ q.finalHigh = true

def Restoring (q : Request) :=
  (∃ m, q.compound = some m ∧ m.last = "prasTa") ∨ q.paladi = true ∨ Penultimate q.stem 'k'

def Madra (q : Request) := Territory q.locality ∧ OnlyPlural (lex q) ∧
  ∃ m, q.compound = some m ∧ m.direction = true ∧ m.last = "madra"

def Shore (q : Request) := ∃ m, q.compound = some m ∧ m.last = "tIra"
def OtherCompound (q : Request) :=
  (∃ m, q.compound = some m ∧ m.last = "rUpya") ∨
  (∃ m, q.compound = some m ∧ m.direction = true) ∧ q.proper = false

def Indeclinable (q : Request) :=
  q.indecl = true ∧
  (q.stem = "amA" ∨ q.stem = "iha" ∨ q.stem = "kva" ∨ q.ending = .tasi ∨
   q.ending = .tra ∨ (q.stem = "ni" ∧ q.importOfWord = .constant) ∨
   (q.stem = "nis" ∧ q.importOfWord = .gone) ∨ (q.stem = "Avis" ∧ q.vedic = true))

open RegionalNames (Elevated Penult TailOf Ends Place DhumaPlace Human)

def Vun (q : Request) (v : Bool) :=
  let a := facts q v
  let k := q.stem
  (Elevated a ∧ (a.desert = true ∨ Penult k 'y')) ∨
  (Elevated a ∧ (TailOf k "prasTa" ∨ TailOf k "pura" ∨ TailOf k "vaha")) ∨
  (Elevated a ∧ a.eastern = true ∧ (Penult k 'r' ∨ Ends k 'I')) ∨
  (a.vrddha = true ∧ RegionalNames.Territory a) ∨
  (RegionalNames.Territory a ∧ RegionalNames.OnlyPlural a) ∨
  (Place a ∧ (a.finalMember = some "kacCa" ∨ a.finalMember = some "agni" ∨
              a.finalMember = some "vaktra" ∨ a.finalMember = some "varta")) ∨
  ((Place a ∧ DhumaPlace k) ∨ k = "videha" ∨ k = "Anarta" ∨ k = "pATeya" ∨
   (k = "kUla" ∧ a.sauvira = true) ∨ (k = "samudra" ∧ (a.target = .boat ∨ Human a.target)))

def vun (q : Request) (v : Bool) :=
  grant q v RegionalNames.arid "vuñ" || grant q v RegionalNames.trio "vuñ" ||
  grant q v RegionalNames.eastern "vuñ" || grant q v RegionalNames.country "vuñ" ||
  grant q v RegionalNames.plurals "vuñ" || grant q v RegionalNames.four "vuñ" ||
  grant q v RegionalNames.dhuma "vuñ"

theorem vun_iff {q : Request} (r : Residual (frame q)) (v : Bool) :
    vun q v = true ↔ Vun q v := by
  simp only [vun, Bool.or_eq_true, grant_iff RegionalNames.exactArid r,
    grant_iff RegionalNames.exactTrio r, grant_iff RegionalNames.exactEastern r,
    grant_iff RegionalNames.exactCountry r, grant_iff RegionalNames.exactPlural r,
    grant_iff RegionalNames.exactFour r, grant_iff RegionalNames.exactDhuma r,
    Vun, and_true, or_assoc]

/-- The grant which loses to directional Madra is actually present
for every such analysis, whatever the grade of the first vowel. -/
-- connects: Panini.Certified.Schools | Panini.Certified.RegionalNames | madra_competes | Directional Madra entails the displaced territorial grant from the same lexical number inventory.
theorem madra_competes {q : Request} (r : Residual (frame q)) (hq : Qualified q)
    (h : check q madra "añ" = true) (v : Bool) :
    grant q v RegionalNames.plurals "vuñ" = true := by
  rw [check_iff exactMadra hq] at h
  rw [grant_iff RegionalNames.exactPlural r]
  obtain ⟨ter,⟨p,only⟩,_⟩ := h
  refine ⟨?_,⟨?_,?_⟩,rfl⟩
  · change Territory q.locality at ter
    rcases ter with he|he <;> simp [RegionalNames.Territory, facts, he]
  · exact List.mem_map.mpr ⟨.plural,p,rfl⟩
  · intro n hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    rw [only x hx]
    rfl

/-- A front t records tuṭ on the still marked affix. -/
inductive Plan where
  | plain (suffix : String)
  | tut (suffix : String)
  deriving DecidableEq

/-! At 105 the deferred branch is a continuation. In particular it
never produces an unsuffixed output. We ask the earlier temporal
consumer about the two tana possibilities with the source recoded
in its IAST vocabulary. Only śvas can supply tuṭ on ṭhañ.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.105.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.23.htm
-/

def Clock (q : Request) := q.indecl = true ∧ q.time = true ∧
  (q.stem = "Ezamas" ∨ q.stem = "hyas" ∨ q.stem = "Svas")

def firstTime (q : Request) (a : Schools.Act) :=
  Schools.run residual whenAdverb ⟨q.support,lex q,q.support.source.token,q.stem,a⟩

theorem firstTime_iff {q : Request} (h : Qualified q) (a : Schools.Act) :
    firstTime q a = true ↔ Clock q ∧ (a = .add "tyap" ∨ a = .defer) := by
  rw [firstTime, exactTimeAdverb.iff_spec]
  simp only [Law, h.1, h.2, true_and]
  cases t : q.time <;> simp [lex, frame, Clock, Request.stem, t, and_assoc]

def clockFrame (q : Request) : OriginSense.Frame :=
  {frame q with stem := if q.stem = "Svas" then "śvas"
    else if q.stem = "Ezamas" then "aiṣamas" else "hyas"}

def continued (q : Request) : List Plan :=
  let f := clockFrame q
  let onward := TimeRegion.adverbial f
  if firstTime q .defer then
    (if onward.contains (OriginSense.augmented f .«ṭyu») then [.tut "ṭyu"] else []) ++
    (if onward.contains (OriginSense.augmented f .«ṭyul») then [.tut "ṭyul"] else []) ++
    (if OriginSense.tomorrow ⟨f,OriginSense.augmented f .«ṭhañ»⟩ then [.tut "ṭhañ"] else [])
  else []

open OriginSense (TimeSource augmented)

-- connects: Panini.Certified.Schools | Panini.Whole.TimeRegion | continued_eq | Declining optional tyap releases the same linked source to the augmented time alternatives, with an additional ṭhañ exactly for śvas.
theorem continued_eq {q : Request} (r : Residual (frame q)) (h : Qualified q)
    (c : Clock q) : continued q =
    [.tut "ṭyu", .tut "ṭyul"] ++ (if q.stem = "Svas" then [.tut "ṭhañ"] else []) := by
  have defer := (firstTime_iff h .defer).mpr ⟨c,.inr rfl⟩
  have time : TimeSource (clockFrame q) := by
    refine ⟨⟨r.1,.further (frame q).role,rfl,?_⟩, .inl ?_⟩
    · simp [OriginSense.environment,clockFrame]
    · simp [clockFrame,frame,c.2.1]
  have same : OriginSense.Shape (clockFrame q) (clockFrame q).stem := by
    refine .inr (.inr (.inr (.inr ⟨?_,c.1,rfl⟩)))
    simp only [clockFrame]
    split <;> first | decide | (split <;> decide)
  have yu : augmented (clockFrame q) .«ṭyu» ∈ TimeRegion.adverbial (clockFrame q) :=
    (TimeRegion.adverbial_exact _ _).mpr ⟨time,_,same,.inr (.inl rfl)⟩
  have yul : augmented (clockFrame q) .«ṭyul» ∈ TimeRegion.adverbial (clockFrame q) :=
    (TimeRegion.adverbial_exact _ _).mpr ⟨time,_,same,.inr (.inr rfl)⟩
  have tomorrow : OriginSense.tomorrow
      ⟨clockFrame q,augmented (clockFrame q) .«ṭhañ»⟩ = true ↔ q.stem = "Svas" := by
    rw [OriginSense.exactTomorrow.iff_spec]
    simp only [OriginSense.tomorrowReading,time,true_and,or_true,true_or,and_true]
    by_cases s : q.stem = "Svas" <;> simp [clockFrame,s]
    split <;> decide
  simp only [continued,defer,if_true,List.contains_iff_mem,yu,yul,tomorrow]
  rfl

/-! The comparison is between complete sets of outcomes. A lower
rule cannot be reinvoked merely because it would supply a different
affix. Each layer inherits totality and a uniform four-choice bound. -/

def ahead (b : Bool) (first rest : List Plan) := if b then first else rest

def Priority (p : Prop) (first rest : Plan → Prop) (a : Plan) :=
  (p ∧ first a) ∨ (¬p ∧ rest a)

structure Exact (xs : List Plan) (P : Plan → Prop) : Prop where
  iff_mem : ∀ a, a ∈ xs ↔ P a
  nonempty : xs ≠ []
  bound : xs.length ≤ 4
  nodup : xs.Nodup

private theorem layer {b : Bool} {p : Prop} {xs ys : List Plan} {P Q : Plan → Prop}
    (e : b = true ↔ p) (hi : p → Exact xs P) (lo : Exact ys Q) :
    Exact (ahead b xs ys) (Priority p P Q) := by
  by_cases t : b = true
  · have h := hi (e.mp t)
    rw [ahead,if_pos t]
    exact ⟨fun a => by simp only [Priority,e.mp t,true_and,not_true,false_and,
      or_false,h.iff_mem],h.nonempty,h.bound,h.nodup⟩
  · have n := mt e.mpr t
    rw [ahead,if_neg t]
    exact ⟨fun a => by simp [Priority,n,lo.iff_mem],lo.nonempty,lo.bound,lo.nodup⟩

private theorem one (t : String) : Exact [.plain t] (fun a => a = .plain t) :=
  ⟨fun _ => by simp, by simp, by simp, by simp⟩

def TimePlan (q : Request) (a : Plan) :=
  a = .plain "tyap" ∨ a = .tut "ṭyu" ∨ a = .tut "ṭyul" ∨
  (q.stem = "Svas" ∧ a = .tut "ṭhañ")

theorem timePlans {q : Request} (r : Residual (frame q)) (h : Qualified q)
    (c : Clock q) : Exact (.plain "tyap" :: continued q) (TimePlan q) := by
  rw [continued_eq r h c]
  by_cases s : q.stem = "Svas" <;> simp only [if_pos, if_neg, s, if_true, if_false] <;>
    exact ⟨fun _ => by simp [TimePlan,s],by decide,by decide,by decide⟩

def initial (q : Request) (xs : B163.Stem) (v : Bool) :=
  (if q.locality = .nonPlace then PlaceNames.fallback (view q) v
   else PlaceNames.select (view q) xs v).map Plan.plain

def Initial (q : Request) (xs : B163.Stem) (v : Bool) (a : Plan) :=
  ∃ t, a = .plain t ∧
    ((q.locality = .nonPlace ∧ ((v = true ∧ t = "cha") ∨ (v = false ∧ t = "aṇ"))) ∨
      (q.locality ≠ .nonPlace ∧ PlaceNames.Winner (view q) xs v t))

theorem initial_exact {q : Request} (r : Residual (frame q)) (xs : B163.Stem) (v : Bool) :
    Exact (initial q xs v) (Initial q xs v) := by
  have h : Residual (view q).frame := r
  unfold initial
  split
  · rename_i n
    rw [PlaceNames.fallback_eq h]
    cases v <;> exact ⟨fun a => by simp [Initial,n],by decide,by decide,by decide⟩
  · rename_i n
    obtain ⟨nd,len⟩ := PlaceNames.finite_choices (view q) xs v
    have ne := PlaceNames.nonempty h xs v
    refine ⟨?_,by simpa using ne,by simpa using Nat.le_trans len (by decide : 3 ≤ 4),?_⟩
    · intro a
      simp only [List.mem_map,PlaceNames.select_iff h, Initial,n,false_and,false_or,
        not_false_eq_true,true_and]
      exact exists_congr fun _ => ⟨fun ⟨w,e⟩ => ⟨e.symm,n,w⟩,fun ⟨e,_,w⟩ => ⟨w,e.symm⟩⟩
    · simp only [List.Nodup,List.pairwise_map]
      exact List.Pairwise.imp (fun ne e => ne (Plan.plain.inj e)) nd

/-- Only the listed part of 110 blocks even a vṛddha exception.
Madra outranks geographic vuñ. An adverb opting out of tyap cannot
be handed to the ordinary geographic branch. -/
def choose (q : Request) (xs : B163.Stem) (v : Bool) :=
  ahead (firstTime q (.add "tyap")) (.plain "tyap" :: continued q) <|
  ahead (check q tyap "tyap") [.plain "tyap"] <|
  ahead (grant q v RegionalNames.bhavat "ṭhak" && grant q v RegionalNames.bhavat "chas")
    [.plain "ṭhak",.plain "chas"] <|
  ahead (check q madra "añ") [.plain "añ"] <|
  ahead (check q northernException "aṇ" && (q.paladi || !v)) [.plain "aṇ"] <|
  ahead (vun q v) [.plain "vuñ"] <|
  ahead (!v && (check q north "añ" || check q banksAndShape "añ")) [.plain "añ"] <|
  ahead (!v && (check q banksAndShape "ña" || check q directionFirst "ña")) [.plain "ña"] <|
  initial q xs v

def Policy (q : Request) (xs : B163.Stem) (v : Bool) :=
  Priority (Clock q) (TimePlan q) <|
  Priority (Indeclinable q) (fun a => a = .plain "tyap") <|
  Priority (v = true ∧ q.stem = "Bavat") (fun a => a = .plain "ṭhak" ∨ a = .plain "chas") <|
  Priority (Madra q) (fun a => a = .plain "añ") <|
  Priority (Restoring q ∧ (q.paladi = true ∨ v = false)) (fun a => a = .plain "aṇ") <|
  Priority (Vun q v) (fun a => a = .plain "vuñ") <|
  Priority (v = false ∧ (Northern q ∨ Shore q)) (fun a => a = .plain "añ") <|
  Priority (v = false ∧ OtherCompound q) (fun a => a = .plain "ña") <|
  Initial q xs v

-- connects: Panini.Certified.Schools | Panini.Certified.RegionalNames | choose_exact | The paladyādi and directional Madra restrictions compete at one source with the geographic vuñ proposals and the inherited place alternatives.
-- connects: Panini.Whole.PlaceNames | Panini.Certified.Schools | choose_exact | The genuine final member, accent, lexical number and direction tests can displace the already designated place proposals.
theorem choose_exact {q : Request} (r : Residual (frame q)) (h : Qualified q)
    (xs : B163.Stem) (v : Bool) : Exact (choose q xs v) (Policy q xs v) := by
  unfold choose Policy
  refine layer ?_ (timePlans r h) ?_
  · simp [firstTime_iff h]
  refine layer ?_ (fun _ => one _) ?_
  · simp only [check_iff exactAdverb h, and_true]; rfl
  refine layer ?_ (fun _ => ⟨fun _ => by simp,by decide,by decide,by decide⟩) ?_
  · simp [grant_iff RegionalNames.exactBhavat r, facts]
  refine layer ?_ (fun _ => one _) ?_
  · simp only [check_iff exactMadra h, and_true]; rfl
  refine layer ?_ (fun _ => one _) ?_
  · simp [check_iff exactNorthernException h, Restoring, lex]
  refine layer (vun_iff r v) (fun _ => one _) ?_
  refine layer ?_ (fun _ => one _) ?_
  · simp [check_iff exactNorth h,check_iff exactFinalMembers h, Northern, Shore, lex]
  refine layer ?_ (fun _ => one _) (initial_exact r xs v)
  simp [check_iff exactFirstMember h,check_iff exactFinalMembers h, OtherCompound,lex]

abbrev Result := Nat × String × Plan

def attach (q : Request) (a : Plan) : Result := (q.support.source.token,q.stem,a)

def Prepared (q : Request) (xs : B163.Stem) := Ready (view q) xs ∧ InScope q

def Accepted (q : Request) := ∃ xs, Prepared q xs

def Allows (q : Request) (v : Bool) (o : Result) :=
  ∃ xs, Prepared q xs ∧ (v = true ↔ Designated q xs) ∧
    o.1 = q.support.source.token ∧ o.2.1 = q.stem ∧ Policy q xs v o.2.2

def run (q : Request) : List (Bool × Result) :=
  match Phonemes.readSLP? q.stem with
  | none => []
  | some xs =>
    if PlaceNames.gate (view q) xs && eligible q then
      let v := designation q xs
      (choose q xs v).map fun a => (v,attach q a)
    else []

theorem prepare_iff (q : Request) (xs : B163.Stem) :
    Phonemes.readSLP? q.stem = some xs ∧
      (PlaceNames.gate (view q) xs && eligible q) = true ↔ Prepared q xs := by
  rw [Bool.and_eq_true, ← and_assoc, eligible_iff]
  exact and_congr (PlaceNames.gate_iff (view q) xs) Iff.rfl

-- connects: Panini.Certified.Technical | Panini.Certified.RegionalNames | run_iff | The tyadādi entry with its marker selects bhavat's pair while the same sounds without that designation retain the ordinary offer.
theorem run_iff (q : Request) (v : Bool) (o : Result) :
    (v,o) ∈ run q ↔ Allows q v o := by
  constructor
  · intro h
    unfold run at h
    split at h
    · contradiction
    · rename_i xs e
      split at h
      · rename_i g
        obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
        cases eq
        have ok := (prepare_iff q xs).mp ⟨e,g⟩
        exact ⟨xs,ok,designation_iff q xs,rfl,rfl,
          (choose_exact (q := q) ok.1.2.1 ok.2.1 xs _).iff_mem a |>.mp ha⟩
      · contradiction
  · obtain ⟨i,k,a⟩ := o
    rintro ⟨xs,ok,vg,rfl,rfl,h⟩
    obtain ⟨e,g⟩ := (prepare_iff q xs).mpr ok
    have vEq := Bool.eq_iff_iff.mpr ((designation_iff q xs).trans vg.symm)
    simp only [run,e,g,if_true,vEq,List.mem_map]
    exact ⟨a,((choose_exact (q := q) ok.1.2.1 ok.2.1 xs _).iff_mem a).mpr h,rfl⟩

theorem progress (q : Request) : Accepted q ↔ ∃ v o, Allows q v o := by
  constructor
  · rintro ⟨xs,ok⟩
    have c := choose_exact (q := q) ok.1.2.1 ok.2.1 xs (designation q xs)
    obtain ⟨a,h⟩ := List.exists_mem_of_ne_nil _ c.nonempty
    exact ⟨_,attach q a,xs,ok,designation_iff q xs,rfl,rfl,(c.iff_mem a).mp h⟩
  · rintro ⟨_,_,xs,ok,_⟩
    exact ⟨xs,ok⟩

def grammar : Pass Request Bool Result where
  accepts := Accepted
  allows := Allows
  run := run
  checked := run_iff
  progress := progress

theorem complete (q : Request) (o : Result) :
    o ∈ grammar.outputs q ↔ ∃ v, Allows q v o := grammar.realizes q o

theorem productive (q : Request) : run q ≠ [] ↔ Accepted q := (grammar.productive q).symm

/-- One finite parse and one fixed priority cascade. Every member
and suffix test traverses a finite input or a fixed finite inventory.
Only the time branch can return four distinct attachments. -/
theorem bounded (q : Request) : (grammar.outputs q).length ≤ 4 ∧ (grammar.outputs q).Nodup := by
  change ((run q).map Prod.snd).length ≤ 4 ∧ ((run q).map Prod.snd).Nodup
  unfold run
  split
  · simp
  · rename_i xs e
    split
    · rename_i g
      have ok := (prepare_iff q xs).mp ⟨e,g⟩
      have c := choose_exact (q := q) ok.1.2.1 ok.2.1 xs (designation q xs)
      refine ⟨by simpa only [List.length_map] using c.bound,?_⟩
      simp only [List.map_map,Function.comp_def,List.Nodup,List.pairwise_map]
      apply List.Pairwise.imp _ c.nodup
      intro a b ne eq
      exact ne (congrArg (fun x : Result => x.2.2) eq)
    · simp

/-- A directional Madra territory in the nominal reading has no
surviving vuñ branch even when the plural license is present. -/
theorem madra_wins {q : Request} (h : Madra q) (nominal : q.indecl = false)
    (different : q.stem ≠ "Bavat") (xs : B163.Stem) (v : Bool) (a : Plan) :
    Policy q xs v a ↔ a = .plain "añ" := by
  have noClock : ¬Clock q := by simp [Clock,nominal]
  have noAdv : ¬Indeclinable q := by simp [Indeclinable,nominal]
  simp only [Policy, Priority, noClock, noAdv, different, h, and_false,
    true_and, false_and, or_false, false_or, not_true, not_false_eq_true]

/-- Eliminate the intermediate grade and parse for the whole run.
This includes rejection on the wrong case, number or dependency. -/
theorem madra_outcomes {q : Request} (h : Madra q) (nominal : q.indecl = false)
    (different : q.stem ≠ "Bavat") (o : Result) :
    o ∈ grammar.outputs q ↔ Accepted q ∧ o = attach q (.plain "añ") := by
  rw [complete]
  obtain ⟨i,s,a⟩ := o
  constructor
  · rintro ⟨v,xs,ok,_,e₁,e₂,w⟩
    have e₃ := (madra_wins h nominal different xs v a).mp w
    exact ⟨⟨xs,ok⟩,Prod.ext e₁ (Prod.ext e₂ e₃)⟩
  · rintro ⟨⟨xs,ok⟩,eq⟩
    cases eq
    exact ⟨designation q xs,xs,ok,designation_iff q xs,rfl,rfl,
      (madra_wins h nominal different xs _ _).mpr rfl⟩

/-! Witnesses. A change to one analysis field is a controlled
counterfactual, not an assertion about another attested lexeme. -/

private def sample (s : String) (i : Fin 21 := 18) : Request :=
  {support := ⟨⟨1,s,.sup i⟩,2,[1,2],[(1,2)]⟩}

private def villageAt (s : String) : Request :=
  {sample s with region := .north,locality := .village,finalHigh := true,proper := true}

private def plans (q : Request) := (grammar.outputs q).map (fun o => o.2.2)

example : plans (villageAt "Sivapura") = [.plain "añ"] ∧
    plans {villageAt "Sivapura" with finalHigh := false} = [.plain "aṇ"] ∧
    plans (villageAt "DvajI") = [.plain "aṇ"] ∧
    plans (villageAt "nilInaka") = [.plain "aṇ"] ∧
    plans (villageAt "nAndIpura") = [.plain "vuñ"] := by decide

example : plans {sample "kakatIra" with compound := some ⟨"kaka","tIra",false⟩} =
      [.plain "añ"] ∧
    plans (sample "bahutIra") = [.plain "aṇ"] ∧
    plans {sample "pUrvaSAlA" with compound := some ⟨"pUrva","SAlA",true⟩} =
      [.plain "ña"] ∧
    plans {sample "pUrvaSAlA" with proper := true,compound := some ⟨"pUrva","SAlA",true⟩} = [.plain "aṇ"] := by decide

private def easternMadra : Request :=
  {sample "pUrvamadra" 20 with
    locality := .janapada,numbers := [.plural],proper := true,compound := some ⟨"pUrva","madra",true⟩}

example : plans easternMadra = [.plain "añ"] ∧
    plans {easternMadra with compound := none} = [.plain "vuñ"] ∧
    plans {easternMadra with compound := none,numbers := [.singular,.plural]} =
      [.plain "aṇ"] ∧
    plans {easternMadra with support := (sample "pUrvamadra" 18).support} = [] := by decide

private def gomati : Request :=
  {sample "gomatI" with locality := .other,region := .east,paladi := true}
private def naitaki : Request :=
  {sample "nEtakI" with locality := .village,region := .vahika,paladi := true}

example : plans gomati = [.plain "aṇ"] ∧
    plans {gomati with paladi := false} = [.plain "vuñ"] ∧
    plans {gomati with paladi := false,region := .other} = [.plain "aṇ"] := by decide

example : plans naitaki = [.plain "aṇ"] ∧
    plans {naitaki with paladi := false} = [.plain "ṭhañ",.plain "ñiṭha"] ∧
    plans {naitaki with paladi := false,region := .east} = [.plain "vuñ"] := by decide

example : plans {sample "ErAvata" with locality := .desert} = [.plain "vuñ"] ∧
    plans {sample "ErAvata" with locality := .other} = [.plain "cha"] ∧
    plans {sample "ABisAra" with locality := .borderJanapada} = [.plain "vuñ"] := by decide

example : plans {sample "bahuvarta" with
      locality := .other,compound := some ⟨"bahu","varta",false⟩} = [.plain "vuñ"] ∧
    plans {sample "bahuvarta" with locality := .other} = [.plain "aṇ"] ∧
    plans {sample "samudra" with locality := .other,target := .boat} = [.plain "vuñ"] ∧
    plans {sample "samudra" with locality := .other} = [.plain "aṇ"] := by decide

private def person : Request := {sample "Bavat" 15 with genitive := true}

example : run {person with markedU := true} =
      [(true,1,"Bavat",.plain "ṭhak"),(true,1,"Bavat",.plain "chas")] ∧
    run person = [(false,1,"Bavat",.plain "aṇ")] := by decide

example : plans {sample "itas" with indecl := true,ending := .tasi} = [.plain "tyap"] ∧
    plans {sample "paratas" with indecl := true} = [.plain "aṇ"] ∧
    plans {sample "hyas" with time := true,indecl := true} =
      [.plain "tyap",.tut "ṭyu",.tut "ṭyul"] ∧
    plans {sample "Svas" with time := true,indecl := true} =
      [.plain "tyap",.tut "ṭyu",.tut "ṭyul",.tut "ṭhañ"] := by decide

example : plans {gomati with support := {gomati.support with dependencies := []}} = [] ∧
    plans {gomati with support := (sample "gomatI" 15).support} = [] ∧
    plans {gomati with index := [(1,⟨2,91⟩)]} = [] ∧
    plans (sample "Sivap$ra") = [] ∧ plans {sample "hyas" with time := true} = [] := by decide

end Panini.Whole.NorthPlace
