import Panini.RuleExact
import Panini.Catalog
import Panini.Certified.Absolutives

/-!
# Semantic and substitution domains of verbal suffixes

The text follows the pinned numbering, compared with
[Kāśikā III.4](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/). The checks here concern what the individual
instruction supplies. For example, a heading determines the target
of the following operations, while each following operation has
its own conditions on that target.
-/
namespace Panini.Certified.VerbScopes

open Absolutives (Mode Affix Denoted Assignment)

/-! ## The lasya heading

A mode is an original lakāra, not the ending currently visible.
A locus persists when tiṅ has replaced the original suffix. Its number
identifies the particular occurrence. The input retains the original
denotation from 3.4.69. A bare l in a root or a nominal is outside
this type of address. The range ends with the last jus rule, following
the ad field of the pinned text. The new designations of 113 onwards
are not operations inheriting this substitution target.
-/

inductive Marker where
  | tit | ngit
  deriving DecidableEq

def tit := [Mode.lat,.lit,.lut,.lrt,.letVedic,.lot]
def ngit := [Mode.lang,.ling,.lung,.lrng]

def marker : Mode → Marker
  | .lang | .ling | .lung | .lrng => .ngit
  | _ => .tit

structure Locus where
  token : Nat
  mode : Mode
  lineage : Marker
  deriving DecidableEq

structure Instruction where
  sutra : Catalog.Ref
  token : Nat
  original : Assignment
  target : Locus

def scope (i : Instruction) :=
  let r := i.sutra
  let slots := (tit.map (fun m => Locus.mk i.token m .tit)) ++
    (ngit.map (fun m => Locus.mk i.token m .ngit))
  r.a == 3 && r.p == 4 && decide (77 < r.n) && decide (r.n < 113) &&
    Absolutives.finite i.original &&
    slots.any (fun s => i.original.affix == .lakara s.mode && s == i.target)

def Scope (i : Instruction) :=
  i.sutra.a = 3 ∧ i.sutra.p = 4 ∧ 78 ≤ i.sutra.n ∧ i.sutra.n ≤ 112 ∧
  (i.original.result = .agent ∨ Absolutives.Passive i.original) ∧
  i.original.affix = .lakara i.target.mode ∧ i.target.token = i.token ∧
  i.target.lineage = marker i.target.mode

theorem available (i : Instruction) :
    ((tit.map (fun m => Locus.mk i.token m .tit)) ++
     (ngit.map (fun m => Locus.mk i.token m .ngit))).any
       (fun s => i.original.affix == .lakara s.mode && s == i.target) = true ↔
    i.original.affix = .lakara i.target.mode ∧ i.target.token = i.token ∧
      i.target.lineage = marker i.target.mode := by
  rcases i with ⟨r,t,a,⟨u,m,g⟩⟩
  cases m <;> simp [tit,ngit,marker,eq_comm (a := t) (b := u),
    eq_comm (a := Marker.tit) (b := g),eq_comm (a := Marker.ngit) (b := g),and_assoc]

private def original : Assignment :=
  {affix := .lakara .ling,result := .agent}

private def site : Instruction := ⟨⟨3,4,78⟩,5,original,⟨5,.ling,.ngit⟩⟩

-- coverage: 3.4.77 | exactScope | Bind the substitution locus in 3.4.78 through 112 to the original verbal lakāra, retaining the six ṭit and four ṅit identities.
-- reading: 3.4.77 | exactScope | Kāśikā treats la as the common substituend of the ten tense and mood affixes, qualified by the verbal roles of 69, before each operation’s specific restrictions | Catalog position, occurrence, original suffix and role analysis with valency, proposed substitution target | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactScope : RuleExact "3.4.77" scope Scope := by
  refine ⟨?_,⟨site,by decide⟩,⟨{site with sutra := ⟨3,4,113⟩},by decide⟩⟩
  intro i
  simp only [scope,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    Absolutives.exactFinite.iff_spec,Absolutives.FiniteSpec,available,Scope]
  constructor
  · rintro ⟨⟨⟨⟨⟨a,b⟩,l⟩,u⟩,_,r⟩,h,t,m⟩
    exact ⟨a,b,l,by omega,r,h,t,m⟩
  · rintro ⟨a,b,l,u,r,h,t,m⟩
    exact ⟨⟨⟨⟨⟨a,b⟩,l⟩,by omega⟩,⟨_,h⟩,r⟩,h,t,m⟩

/-! ## The bhīmādi exception

The [Gaṇapāṭha, group 44](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/gaNapAThaH/)
explicitly identifies an ākṛtigaṇa. We use the Puṣpā Kāśikā's
citations and additionally take a lexical inventory of the open
group, with each entry keyed by group, lexical identity and suffix.
The keys below are the citation forms, with homonyms disambiguated
upstream. An independent analysis identifies the uṇādi suffix.
The output is a semantic assignment to this derivative. This is
the exception to the exclusion of the source in 3.4.75.
-/

structure Entry where
  group : Nat
  key : String
  suffix : Nat
  deriving DecidableEq

structure Lexical where
  lemma : String
  entries : List Entry
  item : Assignment

def citations :=
  ["bhīma","bhīṣma","bhayānaka","varu","caru","bhūmi","rajas","saṃskāra",
   "saṃkrandana","prapatana","samudra","sruva","sruk","khalati"]

def exception (q : Lexical) :=
  match q.item.affix with
  | .unadi n =>
    let words := (q.entries.filter fun (e : Entry) => e.group == 44 && e.suffix == n).map Entry.key
    (words ++ citations).contains q.lemma && q.item.result == Denoted.source
  | _ => false

def Cited (s : String) :=
  s = "bhīma" ∨ s = "bhīṣma" ∨ s = "bhayānaka" ∨ s = "varu" ∨ s = "caru" ∨
  s = "bhūmi" ∨ s = "rajas" ∨ s = "saṃskāra" ∨ s = "saṃkrandana" ∨
  s = "prapatana" ∨ s = "samudra" ∨ s = "sruva" ∨ s = "sruk" ∨ s = "khalati"

def ExceptionSpec (q : Lexical) :=
  q.item.result = .source ∧
    ∃ n, q.item.affix = .unadi n ∧
      (Cited q.lemma ∨ Entry.mk 44 q.lemma n ∈ q.entries)

theorem member (xs : List Entry) (s : String) (n : Nat) :
    s ∈ (xs.filter fun (e : Entry) => e.group == 44 && e.suffix == n).map Entry.key ↔
      Entry.mk 44 s n ∈ xs := by
  simp only [List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨g,w,a⟩,⟨m,h,k⟩,t⟩
    simp only at h k t
    subst g w a
    exact m
  · intro h
    exact ⟨_,⟨h,rfl,rfl⟩,rfl⟩

private def fear : Lexical := ⟨"bhīma",[],{affix := .unadi 1,result := .source}⟩

-- coverage: 3.4.74 | exactSource | Assign apādāna to bhīmādi uṇādi derivatives beyond the ordinary four roles.
-- reading: 3.4.74 | exactSource | Kāśikā in Puṣpā on the cited uṇādi items, with the open membership of Gaṇapāṭha 44 | Lexical key, prior suffix classification, open gaṇa lexicon with suffix identities and proposed denotation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
theorem exactSource : RuleExact "3.4.74" exception ExceptionSpec := by
  refine ⟨?_,⟨fear,by decide⟩,⟨{fear with item := {fear.item with result := .recipient}},by decide⟩⟩
  intro q
  cases h : q.item.affix <;>
    simp only [exception,h,ExceptionSpec,List.contains_iff_mem,List.mem_append,member] <;>
    simp [citations,Cited,and_comm,or_comm,member,-List.mem_map]

theorem exceptionContrast :
    exception fear = true ∧ Absolutives.unadi fear.item = false ∧
    scope {site with target := ⟨5,.ling,.tit⟩} = false ∧
    scope {site with original := {original with affix := .other 1}} = false := by decide

/-! ## Vedic infinitival suffixes

We use the bhāva interpretation of Kāśikā and the fifteen infinitives
in [S. C. Vasu, III.4.9](https://brijs.github.io/ashtadhyayi-explorer/sutra/3.4.9/).
This is the direct grant of the verse. It includes tavai here, as
in the example with pā. We do not adopt the reinterpretation in Nyāsa
on 14 which assigns that occurrence of tavai to other kārakas.
The precise marker spellings follow the pinned padaccheda, also
reflected in Vasu's five groups after marker removal. No claim is made
that every alternative is attested with each root or that these parts
are already joined by sandhi.
-/

inductive Register where
  | common | vedic
  deriving DecidableEq

structure Ending where
  citation : String
  retained : String
  deriving DecidableEq

inductive UnitOfWord where
  | preceding (name : String)
  | root (id : String)
  | suffix (e : Ending)
  deriving DecidableEq

structure Infinitive where
  register : Register
  sense : Denoted
  before : List String
  root : String
  result : List UnitOfWord

def group (s : String) (names : List String) := names.map fun n => Ending.mk n s

def inventory :=
  group "se" ["se","sen","kse"] ++
  group "ase" ["ase","asen","kasen"] ++
  group "adhyai" ["adhyai","adhyain","kadhyai","kadhyain","śadhyai","śadhyain"] ++
  group "tavai" ["tavai"] ++ group "tave" ["taveṅ","taven"]

def infinitive (q : Infinitive) :=
  q.register == .vedic && q.sense == .action &&
  inventory.any fun e =>
    q.result == q.before.map UnitOfWord.preceding ++ [.root q.root,.suffix e]

def Variants (plain : String) (n : String) :=
  n = plain ∨ n = plain ++ "n"

def Infinitival (e : Ending) :=
  (e.retained = "se" ∧ (Variants "se" e.citation ∨ e.citation = "kse")) ∨
  (e.retained = "ase" ∧ (Variants "ase" e.citation ∨ e.citation = "kasen")) ∨
  (e.retained = "adhyai" ∧
    (Variants "adhyai" e.citation ∨ Variants "kadhyai" e.citation ∨
      Variants "śadhyai" e.citation)) ∨
  (e.retained = "tavai" ∧ e.citation = "tavai") ∨
  (e.retained = "tave" ∧ (e.citation = "taveṅ" ∨ e.citation = "taven"))

def InfinitiveSpec (q : Infinitive) :=
  q.register = .vedic ∧ q.sense = .action ∧
    ∃ e, Infinitival e ∧
      q.result.reverse = .suffix e :: .root q.root :: q.before.reverse.map UnitOfWord.preceding

theorem grouping (s : String) (names : List String) (e : Ending) :
    e ∈ group s names ↔ e.retained = s ∧ e.citation ∈ names := by
  cases e
  simp [group,eq_comm,and_comm]
  constructor
  · rintro ⟨a,⟨h,rfl⟩,ha⟩
    exact ⟨h,ha⟩
  · rintro ⟨h,ha⟩
    exact ⟨_,⟨h,rfl⟩,ha⟩

theorem inventory_iff (e : Ending) : e ∈ inventory ↔ Infinitival e := by
  simp only [inventory,List.mem_append,grouping]
  simp [Infinitival,Variants,or_assoc]

private def drink : Infinitive :=
  ⟨.vedic,.action,[],"pā",[.root "pā",.suffix ⟨"tavai","tavai"⟩]⟩

-- coverage: 3.4.9 | exactInfinitive | Attach each of the fifteen Vedic infinitive suffixes and preserve both its marked citation and marker-free material.
-- reading: 3.4.9 | exactInfinitive | Vasu's fifteen infinitives in bhāva, including tavai, with the spellings of the pinned segmentation. Separate gerundive meanings belong to 14 | Dhātu with ordered preceding elements, register and intended denotation, proposed construction | https://brijs.github.io/ashtadhyayi-explorer/sutra/3.4.9/
theorem exactInfinitive : RuleExact "3.4.9" infinitive InfinitiveSpec := by
  refine ⟨?_,⟨drink,by decide⟩,⟨{drink with sense := .agent},by decide⟩⟩
  intro q
  simp only [infinitive,InfinitiveSpec,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,
    inventory_iff,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  refine exists_congr fun e => and_congr_right fun _ => ?_
  constructor
  · intro h
    simp [h]
  · intro h
    simpa using congrArg List.reverse h

theorem fifteen : inventory.length = 15 ∧ inventory.Nodup ∧
    (inventory.map Ending.citation).Nodup ∧
    infinitive {drink with register := .common} = false ∧
    infinitive {drink with result := [.root "pā",.suffix ⟨"kasen","se"⟩]} = false := by decide

/-! ## Five fixed formations and three prescriptions of kvin

We follow [Kāśikā III.2](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/)
and [Nyāsa 59](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.59.htm).
A fixed result gives the citation in the commentary, not an invariant
form for all case endings. It includes the exceptional changes, for
example the doubled dhṛṣ and the loss of the closing consonant of ud
before retroflexion. The additional mark signals exceptional final
accent. Productive results preserve the actual upapada when present
and distinguish explicit protection against loss of the nasal. We
take kruñc as an independent root, as in the principal reading.

The immediate construction is supplied, excluding material external
to the derivative. A subanta includes an attached preverb in the
añc branch as shown by prāṅ. The lexicalized ṛtvij admits three
explanations of the position of ṛtu. No check is made of the actual
season of performance.
-/

inductive Root where
  | yaj | dhrs | srj | dish | snih | anc | yuj | krunc | other (key : String)
  deriving DecidableEq

inductive Relation where
  | time | object | prompting | other
  deriving DecidableEq

inductive Prior where
  | alone
  | nominal (key : String) (link : Relation)
  | preverb (key : String)
  deriving DecidableEq

inductive Realization where
  | fixed (citation : String) (finalAccent : Bool)
  | attach (prior : Prior) (root : Root) (protectNasal : Bool)
  deriving DecidableEq

structure Kvin where
  root : Root
  prior : Prior
  role : Denoted
  result : String × Realization

def priest : Prior → Bool
  | .nominal w r => w == "ṛtu" && r != .other
  | _ => false

def Priest (p : Prior) :=
  p = .nominal "ṛtu" .time ∨ p = .nominal "ṛtu" .object ∨
    p = .nominal "ṛtu" .prompting

theorem priest_iff (p : Prior) : priest p = true ↔ Priest p := by
  cases p with
  | nominal w r => cases r <;> simp [priest,Priest]
  | _ => simp [priest,Priest]

def expect (q : Kvin) : Option Realization :=
  let agent := q.role == .agent
  let alone := q.prior == .alone
  match q.root with
  | .yaj => if agent && priest q.prior then some (.fixed "ṛtvik" false) else none
  | .dhrs => if agent && alone then some (.fixed "dadhṛk" true) else none
  | .srj => if alone && q.role == .object then some (.fixed "srak" false) else none
  | .dish => if alone && q.role == .object then some (.fixed "dik" false) else none
  | .snih =>
    if agent && q.prior == .preverb "ud" then some (.fixed "uṣṇik" false) else none
  | .anc => if agent && !alone then some (.attach q.prior q.root false) else none
  | .yuj | .krunc =>
    if agent && alone then some (.attach .alone q.root (q.root == .krunc)) else none
  | .other _ => none

def kvin (q : Kvin) :=
  (expect q).map (Prod.mk "kvin") == some q.result

def KvinSpec (q : Kvin) :=
  q.result.1 = "kvin" ∧
  ((q.role = .object ∧ q.prior = .alone ∧
     ((q.result.2 = .fixed "srak" false ∧ q.root = .srj) ∨
      (q.result.2 = .fixed "dik" false ∧ q.root = .dish))) ∨
   (q.role = .agent ∧
     ((q.result.2 = .fixed "ṛtvik" false ∧ q.root = .yaj ∧ Priest q.prior) ∨
      (q.result.2 = .fixed "dadhṛk" true ∧ q.root = .dhrs ∧ q.prior = .alone) ∨
      (q.result.2 = .fixed "uṣṇik" false ∧ q.root = .snih ∧ q.prior = .preverb "ud") ∨
      (q.result.2 = .attach q.prior .anc false ∧ q.root = .anc ∧ q.prior ≠ .alone) ∨
      (q.prior = .alone ∧
        ((q.result.2 = .attach .alone .yuj false ∧ q.root = .yuj) ∨
         (q.result.2 = .attach .alone .krunc true ∧ q.root = .krunc))))))

theorem if_some (b : Bool) (x : Realization) (a : String) (r : Realization) :
    (if b then some x else none).map (Prod.mk "kvin") = some (a,r) ↔
    a = "kvin" ∧ r = x ∧ b = true := by
  cases b <;> simp [eq_comm,and_comm]

-- coverage: 3.2.59 | exactKvin | Prescribe kvin in all five fixed expressions and for añc with a subanta or bare yuj and kruñc, protecting the nasal of kruñc.
-- reading: 3.2.59 | exactKvin | Kāśikā with Nyāsa on three analyses of ṛtu, two object formations, special accent of dadhṛk and the separate environments of the three productive cases | Resolved lexical root, immediate upapada or preverb with semantic link, denotation and proposed fixed citation or protected suffixation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.59.htm
theorem exactKvin : RuleExact "3.2.59" kvin KvinSpec := by
  refine ⟨?_,⟨⟨.krunc,.alone,.agent,"kvin",.attach .alone .krunc true⟩,by decide⟩,
    ⟨⟨.krunc,.alone,.agent,"kvin",.attach .alone .krunc false⟩,by decide⟩⟩
  rintro ⟨v,p,f,a,r⟩
  cases v <;>
    simp only [kvin,beq_iff_eq,expect,if_some] <;>
    simp [KvinSpec,priest_iff,and_comm,and_assoc,and_left_comm]
  intros
  rfl

theorem contrasts :
    kvin ⟨.yaj,.nominal "ṛtu" .prompting,.agent,"kvin",.fixed "ṛtvik" false⟩ = true ∧
    kvin ⟨.dhrs,.alone,.agent,"kvin",.fixed "dadhṛk" false⟩ = false ∧
    kvin ⟨.anc,.preverb "pra",.agent,"kvin",.attach (.preverb "pra") .anc false⟩ = true ∧
    kvin ⟨.yuj,.nominal "aśva" .object,.agent,"kvin",.attach (.nominal "aśva" .object) .yuj false⟩ = false :=
  by decide

end Panini.Certified.VerbScopes
