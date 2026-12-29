import Panini.Derivation.AgentNoun
import Panini.Derivation.Possessor
import Panini.Batch.B027
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B172
import Panini.Batch.B173
import Panini.Batch.B175
import Panini.Batch.B194
import Panini.Batch.B197
import Panini.Grammar.VowelJunction

/-!
# Characteristic agents, register and the lexical limits of suffixes

A query names an analyzed base and a particular suffix route. The
candidate must survive B046's local shortlist, checked via AgentNoun
on the actual time, role and reading. General tṛn is a proposal. Its
presence beside a more specific suffix does not license a free choice.
We test no general blocking relation. We keep the specific priority for
alaṃ-kṛ in ornamentation. Alternative routes below record the analyses
to which each spelling belongs.

Base.root is the IAST lexical key used by B046, including homonym tags.
Lengths, aspirates and the ṇ of a suffix are represented separately
during sound operations in SLP1. All words are shown in unaccented IAST.
We take the agent reading of the cited uses, without attempting lexical
disambiguation from text. Vedic examples use the supplied register.

Kāśikā 3.2.134–146, including the ordered lists of examples and the
g-it account of the suffix written ksnu. Further restrictions on
individual operations are noted below.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.136.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.141.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.145.htm
-/

namespace Panini.Derivation.Disposition

open Batch Grammar
open B046 (Base Particle Affix)
open AgentNoun (Context early first)

def ordinary : Context := ⟨.present,.agent,.habit⟩

def simple (root : String) (pre : List Particle := []) : Base := {root, pre}

/-- The scope includes *any* of the three characteristic readings.
For a proposed special suffix apart from yuc there is no local veto
in the first classifier. -/
-- coverage: 3.2.134 | eligible | Within the present agent domain every non-śatṛ and non-yuc proposal survives precisely when its particular local condition holds.
-- connects: Panini.Batch.B046 | Panini.Batch.B048 | eligible | Factor the local shortlist into the temporal and semantic scope and the remaining suffix test, preserving the register.
theorem eligible (c : Context) (v : Bool) (b : Base) (a : Affix)
    (ha : a ≠ .satr) (hy : a ≠ .yuc) :
    a ∈ early c v b ↔ B048.characteristicAgent c = true ∧
      B046.localTest (first c v) b a = true := by
  obtain ⟨tr,eq⟩ := AgentNoun.shared_scope c v b
  rw [← eq, ← tr]
  by_cases hr : c.role = .agent
  · simp [early, hr, B046.membership, B046.retain, B046.proposes,
      B046.localTest, ha, hy, and_assoc]
  · simp [early, hr]

def route (c : Context) (v : Bool) (b : Base) (a : Affix) (forms : List String) :=
  if a ∈ early c v b then forms else []

theorem route_iff (c : Context) (v : Bool) (b : Base) (a : Affix)
    (ha : a ≠ .satr) (hy : a ≠ .yuc) (xs : List String) (x : String) :
    x ∈ route c v b a xs ↔
      c.time = .present ∧ c.role = .agent ∧
      (c.pred = .habit ∨ c.pred = .characteristic ∨ c.pred = .proficiency) ∧
      B046.localTest (first c v) b a = true ∧ x ∈ xs := by
  simp [route, eligible c v b a ha hy, B048.agent_context_iff, and_assoc]

/-! ## General tṛn and a contrast in case government

The ordinary tṛn reading of kṛ with kaṭa has an unexpressed object.
Compute the common agent stem before separate inflection, then decline
the object in the singular. The tṛc test is a comparison of government
on the same agent and object, not a second characteristic-agent license.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.69.htm
-/

def trnBody : B175.Affix := {kind := .ardha, first := 't', rest := ['f']}

def kartaStem :=
  Phonemes.slpToIAST? (String.mk (B175.regular "kf".toList .simple trnBody ++ trnBody.text))

def matCase (h : B027.Head) (i : Nat) (links : List B027.Link) :=
  (B027.markKrt h ⟨i,.object⟩ links).flatMap fun
    | .acc => (Paradigm.derive? "kaṭa" .masc .acc 1).getD []
    | .gen => (Paradigm.derive? "kaṭa" .masc .gen 1).getD []
    | _ => []

def make (c : Context) (v : Bool) (i : Nat) (links : List B027.Link) :=
  if .trn ∈ early c v (simple "kṛ") then
    kartaStem.toList.flatMap fun s => (matCase .trn i links).map (s,·)
  else []

-- coverage: 3.2.135 | make_exact | The general proposal gives kartṛ with a separately realized accusative object in each of the three characteristic readings.
-- coverage: 2.3.69 | make_exact | The tṛn object avoids the genitive that occurs under ordinary tṛc on this same dependency.
-- connects: Panini.Derivation.AgentNoun | Panini.Batch.B027 | make_exact | The agent reading decides whether to carry the tṛn license on to case assignment.
-- connects: Panini.Batch.B027 | Panini.Grammar.Paradigm | make_exact | The ordinary tṛc control changes the actual singular object from kaṭam to kaṭasya.
theorem make_exact (c : Context) (v : Bool) (i : Nat) (links : List B027.Link) :
    make c v i links =
      (if B048.characteristicAgent c then [("kartṛ","kaṭam")] else []) ∧
    matCase .trc i links = ["kaṭasya"] := by
  obtain ⟨tr,eq⟩ := AgentNoun.shared_scope c v (simple "kṛ")
  simp only [make, tr, eq]
  cases B048.characteristicAgent c <;> exact ⟨rfl,rfl⟩

/-! ## Sound inputs

These are lexical readings, with aspirates given explicitly. The two
ṇi-final bases enter *after* their causative root operations, before
guṇa of final i. The nasal loss in rañj is the lexical reading in the
Kāśikā on 3.2.142. Likewise ghāt is supplied for the special han base.
Prefix spelling is supplied, including the respective ut/un and sam/saṃ
junctions. We bound the prefix-independent divādi clause to the cited
prefixes and the unprefixed stems for rendering. -/

def basic : String → Option String
  | "kṛ" => some "kf" | "jan" => some "jan" | "pac" => some "pac"
  | "pat" => some "pat" | "mad" => some "mad" | "trap" => some "trap"
  | "ruc" => some "ruc" | "vṛt" => some "vft" | "vṛdh" => some "vfD"
  | "sah" => some "sah" | "car" => some "car"
  | "bhū" => some "BU" | "glā" => some "glA" | "ji" => some "ji"
  | "sthā" => some "sTA" | "tras" => some "tras" | "gṛdh" => some "gfD"
  | "dhṛṣ" => some "Dfz" | "kṣip" => some "kzip"
  | "śam" => some "Sam" | "tam" => some "tam" | "dam" => some "dam"
  | "śram" => some "Sram" | "bhram" => some "Bram" | "kṣam" => some "kzam"
  | "klam" => some "klam" | "as.throw" => some "as"
  | "pṛc.rudh" | "pṛc.ad" => some "pfc" | "sṛj" => some "sfj"
  | "jvar" => some "jvar" | "rudh" => some "ruD" | "yam" => some "yam"
  | "yas" => some "yas" | "krīḍ" => some "krIq" | "muṣ" => some "muz"
  | "sṛ" => some "sf" | "dev" => some "dev" | "raṭ" => some "raw"
  | "vad" => some "vad" | "dah" => some "dah" | "muh" => some "muh"
  | "duṣ" => some "duz" | "dviṣ" => some "dviz" | "druh" => some "druh"
  | "duh" => some "duh" | "yuj" => some "yuj" | "tyaj" => some "tyaj"
  | "rañj" => some "raj" | "bhaj" => some "Baj" | "vic" => some "vic"
  | "han" => some "GAt" | "kaṣ" => some "kaz" | "las" => some "las"
  | "katth" => some "katT" | "srambh" => some "sramB" | "laṣ" => some "laz"
  | "lap" => some "lap" | "dru" => some "dru" | "math" => some "maT"
  | "vas.dwell" | "vas.clothe" => some "vas"
  | _ => none

def input (b : Base) : Option String :=
  match b.form, b.root, b.pre with
  | .simple, k, _ => basic k
  | .ni, "dhāri", [] => some "DAri"
  | .ni, "pāri", [] => some "pAri"
  | _, _, _ => none

def left (b : Base) : Option String :=
  if (B046.divadiExcerpt.take 8).contains b.root && !b.pre.isEmpty &&
      !(b.root == "mad" && (b.pre == [.pra] || b.pre == [.ud])) then none
  else match b.pre with
  | [] => some "" | [.alam] => some "alaṃ" | [.nir,.aa] => some "nirā"
  | [.ud] => some (if b.root == "mad" then "un" else "ut")
  | [.pra] => some "pra" | [.apa] => some "apa"
  | [.sam] => some (if b.root == "pṛc.rudh" || b.root == "pṛc.ad" then "sam" else "saṃ")
  | [.anu] => some "anu" | [.aa] => some "ā" | [.pari] => some "pari"
  | [.vi] => some "vi" | [.ati] => some "ati" | [.abhi,.aa] => some "abhyā"
  | _ => none

def printSLP (xs : List Char) := (Phonemes.slpToIAST? (String.mk xs)).toList

def render (b : Base) (f : String → List String) : List String :=
  (left b).toList.flatMap fun p => (input b).toList.flatMap fun raw =>
    (f raw).map (p ++ ·)

theorem render_iff (b : Base) (f : String → List String) (x : String) :
    x ∈ render b f ↔ ∃ p raw body, left b = some p ∧ input b = some raw ∧
      body ∈ f raw ∧ p ++ body = x := by
  simp only [render, List.mem_flatMap, List.mem_map, Option.mem_toList]
  constructor
  · rintro ⟨p,h,raw,i,body,j,k⟩
    exact ⟨p,raw,body,h,i,j,k⟩
  · rintro ⟨p,raw,body,h,i,j,k⟩
    exact ⟨p,h,raw,i,body,j,k⟩

/-! ## Three routes to stems in u

Take the affix left after marker loss. In the ksnu branch we follow
the Kāśikā's g-it analysis and its absence of iṭ. Only ksnu has the
internal s site here. The final A / i / U is projected into B194's
trigger alphabet, with U sharing the iṇ status of u. In knu the
retroflexion test scans the actual preceding sounds, including i and
p between ṣ and n of kṣipṇu (Kāśikā reading).
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
-/

def isnuc : B175.Affix := {kind := .ardha, first := 'i', rest := ['z','R','u']}
def ksnu : B175.Affix := {kind := .ardha, first := 's', rest := ['n','u'], mark := .git}
def knu : B175.Affix := {kind := .ardha, first := 'n', rest := ['u'], mark := .kit}

def joinI (xs : List Char) (tail : String) : List String :=
  let ec (front : List Char) (x : B127.V) :=
    (printSLP front.reverse).flatMap fun p =>
      (VowelJunction.primary .internal x .i).map (·.surface p tail)
  match xs.reverse with
  | 'o' :: front => ec front .o
  | 'e' :: front => ec front .e
  | 'O' :: front => ec front .au
  | _ => (printSLP xs).map (· ++ "i" ++ tail)

def isnuBody (raw : String) : List String :=
  joinI (B175.regular raw.toList .simple isnuc) "ṣṇu"

def finalForS (xs : List Char) : List B194.Phone :=
  match xs.getLast? with
  | some 'A' => [.longA]
  | some 'U' => [.sound .u]
  | some 'i' => [.sound .i]
  | _ => []

def nuBody (withS : Bool) (raw : String) : List String :=
  let xs := B175.regular raw.toList .simple (if withS then ksnu else knu)
  let leftS := if withS then
    let s := B194.internal .affix (finalForS xs) [.sound .n, .sound .u]
    xs ++ [B175.code (s.pick false)]
    else xs
  printSLP (leftS ++ [B197.inPada leftS, 'u'])

def isnuStems (c : Context) (v : Bool) (b : Base) :=
  route c v b .isnuc (render b isnuBody)

def snuStems (c : Context) (v : Bool) (b : Base) :=
  route c v b .ksnu (render b (nuBody true))

def nuStems (c : Context) (v : Bool) (b : Base) :=
  route c v b .knu (render b (nuBody false))

theorem route_eq (c : Context) (v : Bool) (b : Base) (a : Affix)
    (ha : a ≠ .satr) (hy : a ≠ .yuc) (xs : List String) :
    route c v b a xs =
      if B048.characteristicAgent c && B046.localTest (first c v) b a then xs else [] := by
  simp [route, eligible c v b a ha hy]

def adorned (t : Bool) : Base :=
  {root := "kṛ", pre := [.alam], sense := .ornament, transitive := t}

-- coverage: 3.2.136 | ornament | Both valency settings retain alaṃkariṣṇu and reject yuc despite its independent proposal for adornment.
-- connects: Panini.Batch.B046 | Panini.Batch.B175 | ornament | The same kṛ receives guṇa before the winning affix at the site of the specific priority rule.
theorem ornament (v t : Bool) :
    B046.proposes (first ordinary v) (adorned t) .yuc = true ∧
    .yuc ∉ early ordinary v (adorned t) ∧
    isnuStems ordinary v (adorned t) = ["alaṃkariṣṇu"] := by
  obtain ⟨hy,hi,hn⟩ := B046.adornmentPriority (first ordinary v) rfl rfl t
  refine ⟨hy, hn, ?_⟩
  unfold isnuStems route
  rw [if_pos (show .isnuc ∈ early ordinary v (adorned t) from hi)]
  rfl

def cohort (roots : List String) (pre : List Particle := []) :=
  roots.map fun k => simple k pre

def firstGroup := [simple "kṛ" [.alam], simple "kṛ" [.nir,.aa], simple "jan" [.pra]] ++
  cohort ["pac","pat","mad"] [.ud] ++ [simple "ruc",simple "trap" [.apa]] ++
  cohort ["vṛt","vṛdh","sah","car"]

-- coverage: 3.2.136 | first_group | Reproduce the twelve stems under the exact ud and pat reading, rejecting two neighboring prefix sequences.
theorem first_group :
    firstGroup.flatMap (isnuStems ordinary false) =
      ["alaṃkariṣṇu","nirākariṣṇu","prajaniṣṇu","utpaciṣṇu","utpatiṣṇu","unmadiṣṇu",
       "rociṣṇu","apatrapiṣṇu","vartiṣṇu","vardhiṣṇu","sahiṣṇu","cariṣṇu"] ∧
    isnuStems ordinary false (simple "pac") = [] ∧
    isnuStems ordinary false (simple "kṛ" [.aa,.nir]) = [] :=
  ⟨rfl,rfl,rfl⟩

def ni (key : String) : Base := {root := key, form := .ni}

-- coverage: 3.2.137 | causatives | Two supplied ṇi bases give dhārayiṣṇu and pārayiṣṇu precisely in Vedic characteristic-agent usage.
-- connects: Panini.Batch.B175 | Panini.Grammar.VowelJunction | causatives | Guṇa of ṇi feeds e before suffixal i and yields ay.
theorem causatives (c : Context) (v : Bool) :
    [ni "dhāri", ni "pāri"].flatMap (isnuStems c v) =
      if B048.characteristicAgent c && v then ["dhārayiṣṇu","pārayiṣṇu"] else [] := by
  simp only [List.flatMap_cons, List.flatMap_nil, isnuStems,
    route_eq _ _ _ .isnuc (by decide) (by decide)]
  have h (k : String) : B046.localTest (first c v) (ni k) .isnuc = v := by
    cases v <;> rfl
  rw [h,h]
  cases B048.characteristicAgent c <;> cases v <;> rfl

-- coverage: 3.2.138 | bhu_register | The guṇa and av stem bhaviṣṇu requires Vedic usage in this scope.
-- coverage: 3.2.139 | bhu_register | Bhū continues under ksnu, retaining ū and receiving ṣṇ even outside Vedic usage.
-- connects: Panini.Batch.B046 | Panini.Grammar.VowelJunction | bhu_register | On the same root, restoring the Vedic route adds an o plus i contact absent from the g-it route.
theorem bhu_register (c : Context) (v : Bool) :
    let b := simple "bhū"
    isnuStems c v b = (if B048.characteristicAgent c && v then ["bhaviṣṇu"] else []) ∧
    snuStems c v b = (if B048.characteristicAgent c then ["bhūṣṇu"] else []) := by
  dsimp only [isnuStems, snuStems]
  rw [route_eq _ _ _ .isnuc (by decide) (by decide),
      route_eq _ _ _ .ksnu (by decide) (by decide)]
  have h : B046.localTest (first c v) (simple "bhū") .isnuc = v := by
    cases v <;> rfl
  rw [h]
  cases B048.characteristicAgent c <;> cases v <;> exact ⟨rfl,rfl⟩

-- coverage: 3.2.139 | nu_families | All four ksnu stems with s vs ṣ according to the immediately preceding vowel.
-- coverage: 3.2.140 | nu_families | Four knu stems retain root grade, with n vs ṇ distinguished using the preceding sounds.
-- connects: Panini.Batch.B194 | Panini.Batch.B197 | nu_families | Suffixal s retroflexion feeds ṇ in jiṣṇu and bhūṣṇu, with glāsnu and sthāsnu as controls.
theorem nu_families :
    (cohort ["glā","ji","sthā","bhū"]).flatMap (snuStems ordinary false) =
      ["glāsnu","jiṣṇu","sthāsnu","bhūṣṇu"] ∧
    (cohort ["tras","gṛdh","dhṛṣ","kṣip"]).flatMap (nuStems ordinary false) =
      ["trasnu","gṛdhnu","dhṛṣṇu","kṣipṇu"] ∧
    nuStems ordinary false (simple "kṣip" [.pari]) = [] ∧
    snuStems ordinary false (simple "dhṛṣ") = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

/-! ## Ghinuṇ

ṇ licenses vṛddhi, gh licenses the c/j alternation. We take the first
seven śam-entries as udātta m-final for 7.3.34. For this test only,
B172's ṇvul represents a ñ/ṇ-marked kṛt. All such representatives
agree, as checked below. On these roots the remaining short ik
penult takes guṇa. Final dru gives drau, with āv before i.

Retain a paired record of the stem before tripādī and the nominative
singular at pause. We reuse only the masculine -in ending calculation
of Possessor, independent of the source of -in. No plural, dual or
word-internal ṇatva for oblique forms is inferred here.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.34.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.52.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.13.htm
-/

theorem blocked_class (a : B172.Affix) (h : a.cinOrMarkedKrt = true)
    (raw : String) (u : Bool) :
    B172.blocked raw a u = B172.blocked raw .Rvul u := by
  simp only [B172.blocked, h, show B172.Affix.Rvul.cinOrMarkedKrt = true from rfl]

def ghinun : B175.Affix := {kind := .ardha, first := 'i', rest := ['n']}

def markedGrade (key raw : String) : List Char :=
  let u := (B046.divadiExcerpt.take 7).contains key
  let xs := raw.toList
  let strong := B170.strengthen (.ordinary .nit) xs
  if B172.blocked raw .Rvul u then xs
  else if strong == xs then B175.regular xs .simple ghinun
  else strong

def gh (xs : List Char) : List Char :=
  match xs.reverse with
  | x :: rest =>
    if x == 'c' || x == 'j' then rest.reverse ++ [B173.velar x] else xs
  | [] => []

/-- Split off the final suffixal i after the possible au + i junction. -/
def front (key raw : String) : List String :=
  (joinI (gh (markedGrade key raw)) "").map (·.dropRight 1)

def fronts (c : Context) (v : Bool) (b : Base) : List String :=
  route c v b .ghinun (render b (front b.root))

def agents (c : Context) (v : Bool) (b : Base) : List (String × String) :=
  (fronts c v b).flatMap fun s =>
    (Possessor.inTails .sg).map (fun ending => (s ++ "in", s ++ ending))

def nominatives (c : Context) (v : Bool) (b : Base) : List String :=
  (agents c v b).map Prod.snd

theorem fronts_exact (c : Context) (v : Bool) (b : Base) (f : String) :
    f ∈ fronts c v b ↔ B048.characteristicAgent c = true ∧
      B046.ghinunTest b = true ∧
      ∃ p raw body, left b = some p ∧ input b = some raw ∧
      body ∈ front b.root raw ∧ p ++ body = f := by
  simp [fronts, route, eligible c v b .ghinun (by decide) (by decide),
    B046.localTest, render_iff, and_assoc]

-- connects: Panini.Batch.B046 | Panini.Derivation.Possessor | paired | Only the licensed stem fronts enter the shared masculine in-ending calculation.
theorem paired (c : Context) (v : Bool) (b : Base) (stem nom : String) :
    (stem,nom) ∈ agents c v b ↔
      ∃ f, f ∈ fronts c v b ∧ f ++ "in" = stem ∧ f ++ "ī" = nom := by
  simp [agents, show Possessor.inTails .sg = ["ī"] from rfl]
  exact exists_congr fun _ => and_congr_right fun _ => and_congr eq_comm eq_comm

theorem nom_exact (c : Context) (v : Bool) (b : Base) (nom : String) :
    nom ∈ nominatives c v b ↔
      B048.characteristicAgent c = true ∧ B046.ghinunTest b = true ∧
      ∃ p raw body, left b = some p ∧ input b = some raw ∧
      body ∈ front b.root raw ∧ p ++ body ++ "ī" = nom := by
  simp only [nominatives, List.mem_map, Prod.exists, paired, fronts_exact]
  constructor
  · rintro ⟨s,n,⟨f,⟨hc,hb,p,r,body,hp,hr,hbody,rfl⟩,_,rfl⟩,rfl⟩
    exact ⟨hc,hb,p,r,body,hp,hr,hbody,rfl⟩
  · rintro ⟨hc,hb,p,r,body,hp,hr,hbody,rfl⟩
    exact ⟨_,_,⟨_,⟨hc,hb,p,r,body,hp,hr,hbody,rfl⟩,rfl,rfl⟩,rfl⟩

theorem stable (c d : Context) (v w : Bool)
    (h : B048.characteristicAgent c = B048.characteristicAgent d) (b : Base) :
    agents c v b = agents d w b := by
  simp only [agents, fronts, route_eq _ _ _ .ghinun (by decide) (by decide),
    B046.localTest, h]

def listed (roots : List String) (pre : List Particle := []) :=
  (cohort roots pre).flatMap (nominatives ordinary false)

-- coverage: 3.2.141 | eight_only | The divādi proposal stops at mad. The ninth lexical input is representable and excluded.
-- coverage: 7.3.34 | eight_only | All seven udātta m-final readings retain short a while mad receives ā.
-- connects: Panini.Batch.B172 | Panini.Batch.B170 | eight_only | Suppression of marked lengthening distinguishes the first seven members from the eighth.
theorem eight_only :
    listed (B046.divadiExcerpt.take 8) =
      ["śamī","tamī","damī","śramī","bhramī","kṣamī","klamī","mādī"] ∧
    agents ordinary false (simple "mad" [.pra]) = [("pramādin","pramādī")] ∧
    input (simple "as.throw") = some "as" ∧
    .ghinun ∉ early ordinary false (simple "as.throw") ∧
    listed ["as.throw"] = [] :=
  ⟨rfl,rfl,rfl,by decide,rfl⟩

-- coverage: 3.2.142 | contacts | The prefixed groups include only rudhādi pṛc in this register-independent test. Both homonyms have the same sound input.
-- coverage: 7.2.115 | contacts | ṇ-marked final ṛ gives ār in pari-sṛ, distinct from internal ṛ in sam-pṛc and sam-sṛj.
-- connects: Panini.Batch.B170 | Panini.Batch.B175 | contacts | Final vṛddhi and guṇa at an internal site give different grades of ṛ under one affix.
theorem contacts :
    input (simple "pṛc.rudh" [.sam]) = input (simple "pṛc.ad" [.sam]) ∧
    listed ["pṛc.ad"] [.sam] = [] ∧
    listed ["pṛc.rudh","sṛj","jvar"] [.sam] = ["samparkī","saṃsargī","saṃjvārī"] ∧
    listed ["rudh"] [.anu] = ["anurodhī"] ∧
    listed ["yam","yas","krīḍ","muṣ"] [.aa] = ["āyāmī","āyāsī","ākrīḍī","āmoṣī"] ∧
    listed ["sṛ","dev","kṣip","raṭ","vad","dah","muh"] [.pari] =
      ["parisārī","paridevī","parikṣepī","parirāṭī","parivādī","paridāhī","parimohī"] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- coverage: 3.2.142 | velars | Remaining cited groups include supplied nasal loss for rañj and the special ghāt reading of han.
-- coverage: 7.3.52 | velars | Gh-conditioned c and j alternation in vivekī, yogī and related forms does not change the h in drohī and dohī.
-- connects: Panini.Batch.B173 | Panini.Batch.B175 | velars | The c/j alternation applies to the guṇa bases of vic and yuj.
theorem velars :
    listed ["duṣ","dviṣ","druh","duh","yuj","tyaj","rañj","bhaj"] =
      ["doṣī","dveṣī","drohī","dohī","yogī","tyāgī","rāgī","bhāgī"] ∧
    listed ["vic"] [.vi] = ["vivekī"] ∧
    listed ["car"] [.ati] = ["aticārī"] ∧ listed ["car"] [.apa] = ["apacārī"] ∧
    listed ["han"] [.abhi,.aa] = ["abhyāghātī"] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- coverage: 3.2.143 | vi_apa | Four vi groups give distinct nominatives, including two cluster-final controls without the upadhā change.
-- coverage: 3.2.144 | vi_apa | Both apa and vi license laṣ, while las retains only vi.
-- coverage: 7.2.116 | vi_apa | Marked a before a single final consonant lengthens, with katth and srambh as cluster controls.
theorem vi_apa :
    listed ["kaṣ","las","katth","srambh","laṣ"] [.vi] =
      ["vikāṣī","vilāsī","vikatthī","visrambhī","vilāṣī"] ∧
    listed ["kaṣ","las","katth","srambh","laṣ"] [.apa] = ["apalāṣī"] :=
  ⟨rfl,rfl⟩

-- coverage: 3.2.145 | pra_dwell | The six pra bases include vas in the sense dwell alone, despite the same input sounds for vas clothe.
-- connects: Panini.Batch.B170 | Panini.Grammar.VowelJunction | pra_dwell | Marked grade of dru yields au, then āv before i in pradrāvin.
theorem pra_dwell :
    listed ["lap","sṛ","dru","math","vad","vas.dwell"] [.pra] =
      ["pralāpī","prasārī","pradrāvī","pramāthī","pravādī","pravāsī"] ∧
    agents ordinary false (simple "dru" [.pra]) = [("pradrāvin","pradrāvī")] ∧
    input (simple "vas.dwell" [.pra]) = input (simple "vas.clothe" [.pra]) ∧
    listed ["vas.clothe"] [.pra] = [] :=
  ⟨rfl,rfl,rfl,rfl⟩

/-! ## Recovering the preposed elements

Search the entire domain of the prefix renderer. Exhaustiveness follows
from a successful rendering, without assuming a list of approved
prefixes for the root under analysis. -/

def prefixes : List (List Particle) :=
  [[], [.alam], [.nir,.aa], [.ud], [.pra], [.apa], [.sam], [.anu],
   [.aa], [.pari], [.vi], [.ati], [.abhi,.aa]]

theorem left_prefix (b : Base) (p : String) (h : left b = some p) :
    b.pre ∈ prefixes := by
  unfold left at h
  split at h
  · contradiction
  · split at h <;> first | contradiction | (rename_i eqn; rw [eqn]; decide)

def recover (c : Context) (v : Bool) (root word : String) :=
  prefixes.filter fun pre => (nominatives c v (simple root pre)).contains word

theorem recover_iff (c : Context) (v : Bool) (root word : String) (pre : List Particle) :
    pre ∈ recover c v root word ↔ word ∈ nominatives c v (simple root pre) := by
  simp only [recover, List.mem_filter, List.contains_iff_mem]
  refine ⟨And.right, fun hw => ⟨?_,hw⟩⟩
  obtain ⟨_,_,p,_,_,hp,_⟩ := (nom_exact _ _ _ _).mp hw
  exact left_prefix _ _ hp

theorem recovery_requires_scope (c : Context) (v : Bool) (root word : String)
    (pre : List Particle) (h : pre ∈ recover c v root word) :
    c.time = .present ∧ c.role = .agent ∧
      (c.pred = .habit ∨ c.pred = .characteristic ∨ c.pred = .proficiency) := by
  exact (B048.agent_context_iff c).mp ((nom_exact _ _ _ _).mp
    ((recover_iff _ _ _ _ _).mp h)).1

theorem lexical_inverse :
    recover ordinary false "laṣ" "vilāṣī" = [[.vi]] ∧
    recover ordinary false "laṣ" "apalāṣī" = [[.apa]] ∧
    recover ordinary false "las" "apalāsī" = [] ∧
    recover ordinary false "las" "vilāṣī" = [] ∧
    recover ordinary false "vas.clothe" "pravāsī" = [] ∧
    recover ordinary false "vas.dwell" "pravāsī" = [[.pra]] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## Multiple attested proposals

For the two simple pari roots also in the next sūtra, vuñ is ñ-marked
and has aka in place of nasal vu. These are the only vuñ stems shown.
The computation uses its own markers and final sounds, independently
of the ghinuṇ result. Stem labels distinguish derivational alternatives.
The source for each pair is the set of examples under the respective
sūtras. No general permission to exchange affixes follows.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.146.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
-/

def akaBody (raw : String) : List String :=
  let tail := B159.glideAffix true "vu".toList
  let strong := B170.strengthen (.ordinary .nyit) raw.toList
  let a : B175.Affix := {kind := .ardha, first := 'a', rest := ['k','a']}
  printSLP (B175.regular strong .simple a ++ tail)

def bodies (b : Base) : Affix → List String
  | .isnuc => render b isnuBody
  | .ksnu => render b (nuBody true)
  | .knu => render b (nuBody false)
  | .ghinun => (render b (front b.root)).map (· ++ "in")
  | .vun => if b.matches ["kṣip","raṭ"] [.pari] then render b akaBody else []
  | _ => []

def proposals (c : Context) (v : Bool) (b : Base) : List (Affix × String) :=
  (early c v b).flatMap fun a => (bodies b a).map (a, ·)

theorem proposal_iff (c : Context) (v : Bool) (b : Base) (a : Affix) (w : String) :
    (a,w) ∈ proposals c v b ↔ a ∈ early c v b ∧ w ∈ bodies b a := by
  simp [proposals]

theorem proposal_exact (c : Context) (v : Bool) (b : Base) (a : Affix) (w : String) :
    (a,w) ∈ proposals c v b ↔ B048.characteristicAgent c = true ∧
      B046.localTest (first c v) b a = true ∧ w ∈ bodies b a := by
  rw [proposal_iff]
  by_cases hs : a = .satr
  · simp [hs,bodies]
  by_cases hy : a = .yuc
  · simp [hy,bodies]
  rw [eligible c v b a hs hy, and_assoc]

theorem in_stem_iff (c : Context) (v : Bool) (b : Base) (s : String) :
    (.ghinun,s) ∈ proposals c v b ↔ ∃ nom, (s,nom) ∈ agents c v b := by
  simp only [proposal_iff, bodies, List.mem_map, paired, fronts]
  constructor
  · rintro ⟨h, f, hf, rfl⟩
    exact ⟨_, f, by simpa [route,h] using hf, rfl, rfl⟩
  · rintro ⟨_,f,hf,rfl,_⟩
    unfold route at hf
    split at hf
    · exact ⟨by assumption,f,hf,rfl⟩
    · contradiction

theorem u_stems_iff (c : Context) (v : Bool) (b : Base) (s : String) :
    ((.isnuc,s) ∈ proposals c v b ↔ s ∈ isnuStems c v b) ∧
    ((.ksnu,s) ∈ proposals c v b ↔ s ∈ snuStems c v b) ∧
    ((.knu,s) ∈ proposals c v b ↔ s ∈ nuStems c v b) := by
  simp [proposal_iff, bodies, isnuStems, snuStems, nuStems, route]

def akaNom (c : Context) (v : Bool) (b : Base) :=
  (proposals c v b).flatMap fun
    | (.vun,s) => (Paradigm.derive? s .masc .nom 1).getD []
    | _ => []

-- coverage: 3.2.146 | pari_overlap | In this two-root pari slice both vuñ and ghinuṇ yield stems and distinct nominatives. Removing pari from kṣip leaves the knu proposal instead.
-- connects: Panini.Batch.B046 | Panini.Batch.B159 | pari_overlap | The competing vuñ license leads to aka in the two attested pari formations.
-- connects: Panini.Batch.B159 | Panini.Grammar.Paradigm | pari_overlap | The vuñ replacement creates short-a stems eligible for masculine nominative inflection.
theorem pari_overlap :
    let k := simple "kṣip" [.pari]
    let r := simple "raṭ" [.pari]
    proposals ordinary false k = [(.ghinun,"parikṣepin"),(.vun,"parikṣepaka")] ∧
    proposals ordinary false r = [(.ghinun,"parirāṭin"),(.vun,"parirāṭaka")] ∧
    [k,r].flatMap (nominatives ordinary false) = ["parikṣepī","parirāṭī"] ∧
    [k,r].flatMap (akaNom ordinary false) = ["parikṣepakaḥ","parirāṭakaḥ"] ∧
    proposals ordinary false (simple "kṣip") = [(.knu,"kṣipṇu")] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem alternatives :
    proposals ordinary false (simple "mad" [.ud]) =
      [(.isnuc,"unmadiṣṇu"),(.ghinun,"unmādin")] ∧
    proposals ordinary false (simple "mad" [.pra]) = [(.ghinun,"pramādin")] ∧
    proposals ordinary true (simple "bhū") = [(.isnuc,"bhaviṣṇu"),(.ksnu,"bhūṣṇu")] ∧
    proposals ordinary false (simple "bhū") = [(.ksnu,"bhūṣṇu")] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem out_of_scope (c : Context) (v : Bool) (b : Base)
    (h : B048.characteristicAgent c = false) : proposals c v b = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨a,s⟩ hm
  have bad := ((proposal_exact c v b a s).mp hm).1
  simp [h] at bad

end Panini.Derivation.Disposition
