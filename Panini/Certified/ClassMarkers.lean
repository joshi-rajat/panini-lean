import Panini.RuleExact
import Panini.Certified.Obligation

/-!
# Local operations in the first quarter of chapter three

We use the [Kāśikā](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/) with the distinctions specified below.
Each check is for one instruction, at its own stage. Ordinary analyses
are supplied before this instruction, not after it. A pass preserves the
ordinary route. It does not guarantee success at the end of the grammar.
Lexical identifiers distinguish homophones, senses and derived bases.
A host includes its preverbs in order, from outermost to innermost.
-/
namespace Panini.Certified.ClassMarkers

structure Host where
  root : String
  preverbs : List String := []
  deriving DecidableEq

structure Query (α β : Type) where
  base : Host
  data : α
  result : Host × β

variable {α β : Type} [DecidableEq β]

def run (f : Host → α → List β) (q : Query α β) :=
  decide (q.result ∈ (f q.base q.data).map (Prod.mk q.base))

def same (q : Query α β) := q.result.1 = q.base
def answer (q : Query α β) := q.result.2

theorem run_iff (f : Host → α → List β) (q : Query α β) :
    run f q = true ↔ same q ∧ answer q ∈ f q.base q.data := by
  rcases q with ⟨b,d,h,o⟩
  simp [run,same,answer]
  exact ⟨fun z => ⟨z.2.symm,z.1⟩,fun z => ⟨z.2,z.1.symm⟩⟩

private def sample (h : Host) (a : α) (b : β) : Query α β := ⟨h,a,h,b⟩
private def bare (r : String) : Host := ⟨r,[]⟩

def whenTrue (b : Bool) (xs : List β) := if b then xs else []

omit [DecidableEq β] in
theorem when_iff (b : Bool) (xs : List β) (x : β) :
    x ∈ whenTrue b xs ↔ b = true ∧ x ∈ xs := by
  cases b <;> simp [whenTrue]

/-! ## Intensive stems

The phonological analysis is of the dhātu alone. In particular the
initial consonant of pra does not make aṭ consonant-initial. The separate
supplement admitting sūci etc. in spite of shape is not part of 22.
The marked affix precedes reduplication and any independent lopa.
We take the regulated vā in [Nyāsa 22](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.22.htm) and the restriction
in [Nyāsa 23](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.23.htm) on expressions of motion. In 23 we take dhātor ity eva
literally. The restriction is stated for a verb of motion as such,
including vowel-initial motion verbs such as aṭ and ṛ admitted in the
supplement to 22. A veto in 23 rules out general yaṅ irrespective of
whether the proposal would otherwise succeed. It leaves paraphrase open.
The two named intense readings lack that expression already in 22.
-/

inductive Phone where
  | vowel (id : String)
  | consonant (id : String)
  deriving DecidableEq

def vcount : List Phone → Nat
  | [] => 0
  | .vowel _ :: xs => 1 + vcount xs
  | .consonant _ :: xs => vcount xs

def nuclei (xs : List Phone) := xs.filterMap fun
  | .vowel v => some v
  | _ => none

theorem nuclei_length (xs : List Phone) : (nuclei xs).length = vcount xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [nuclei,vcount,Nat.add_comm] at ih ⊢ <;> omega

def monosyllable : List Phone → Bool
  | .consonant _ :: xs => vcount xs == 1
  | _ => false

def Shape (xs : List Phone) :=
  (∃ c rest, xs = .consonant c :: rest) ∧ (∃ v, nuclei xs = [v])

theorem shape_iff (xs : List Phone) : monosyllable xs = true ↔ Shape xs := by
  have h : (∃ v, nuclei xs = [v]) ↔ vcount xs = 1 := by
    rw [← nuclei_length]
    exact List.length_eq_one_iff.symm
  unfold Shape
  rw [h]
  cases xs with
  | nil => simp [monosyllable]
  | cons x xs => cases x <;> simp [monosyllable,vcount]

inductive Sense where
  | repeated | intense | crookedMotion | crookedIntent | other
  deriving DecidableEq

structure Intensive where
  sounds : List Phone
  motion : Bool
  sense : Sense

inductive Choice where
  | attach (affix : String)
  | pass | veto (affix : String)
  deriving DecidableEq

def intensiveUse (h : Host) (x : Intensive) :=
  match x.sense with
  | .repeated => true
  | .intense => !["śubh.shine","ruc.shine"].contains h.root
  | _ => false

def IntensiveUse (h : Host) (x : Intensive) :=
  x.sense = .repeated ∨
  (x.sense = .intense ∧ h.root ≠ "śubh.shine" ∧ h.root ≠ "ruc.shine")

theorem use_iff (h : Host) (x : Intensive) :
    intensiveUse h x = true ↔ IntensiveUse h x := by
  cases e : x.sense <;> simp [intensiveUse,IntensiveUse,e]

def general (h : Host) (x : Intensive) :=
  whenTrue (monosyllable x.sounds && intensiveUse h x) [.attach "yaṅ", Choice.pass]

def General (q : Query Intensive Choice) :=
  same q ∧ Shape q.data.sounds ∧ IntensiveUse q.base q.data ∧
    (answer q = .attach "yaṅ" ∨ answer q = .pass)

private def kram : Intensive :=
  ⟨[.consonant "k",.consonant "r",.vowel "a",.consonant "m"],true,.repeated⟩

-- coverage: 3.1.22 | exactIntensive | Optional yaṅ on consonant-initial single-vowel roots in repetition or intensity, before the following restrictions.
-- reading: 3.1.22 | exactIntensive | Kāśikā and Nyāsa on inherited vā and the two intense expressions unavailable by usage, excluding the separate shape supplement | Root and its unprefixed sounds, lexical sense, event meaning | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.22.htm
theorem exactIntensive : RuleExact "3.1.22" (run general) General := by
  refine ⟨?_,⟨sample (bare "kram") kram (.attach "yaṅ"),by decide⟩,
    ⟨sample ⟨"aṭ",["pra"]⟩ {kram with sounds := [.vowel "a",.consonant "ṭ"]} (.attach "yaṅ"),by decide⟩⟩
  intro q
  simp [run_iff,general,when_iff,shape_iff,use_iff,General,and_assoc]

def motion (h : Host) (x : Intensive) : List Choice :=
  whenTrue x.motion
    (if x.sense == .crookedMotion then [.attach "yaṅ"]
     else whenTrue (intensiveUse h x) [.veto "yaṅ"])

def Motion (q : Query Intensive Choice) :=
  same q ∧ q.data.motion = true ∧
    ((q.data.sense = .crookedMotion ∧ answer q = .attach "yaṅ") ∨
     (IntensiveUse q.base q.data ∧ answer q = .veto "yaṅ"))

-- coverage: 3.1.23 | exactMotion | Restrict yaṅ of movement to crooked motion, excluding mere iteration or intensity.
-- reading: 3.1.23 | exactMotion | Nyāsa takes nityam as a restriction of the semantic domain, not crookedness of intention | Root sound analysis, motion meaning and intended qualification of the action | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.23.htm
theorem exactMotion : RuleExact "3.1.23" (run motion) Motion := by
  refine ⟨?_,⟨sample (bare "kram") kram (.veto "yaṅ"),by decide⟩,
    ⟨sample (bare "kram") {kram with sense := .crookedIntent} (.attach "yaṅ"),by decide⟩⟩
  intro q
  cases e : q.data.sense <;>
    simp [run_iff,motion,general,when_iff,shape_iff,use_iff,Motion,IntensiveUse,e,and_assoc]

theorem motionContrast :
    run general (sample (bare "kram") kram (.attach "yaṅ")) = true ∧
    run motion (sample (bare "kram") kram (.veto "yaṅ")) = true ∧
    run motion (sample (bare "kram") {kram with sense := .crookedMotion} (.attach "yaṅ")) = true :=
  by decide

/-! ## An imperative construction and a Vedic class marker

The auxiliary construction in 41 keeps the original verbal host.
The periphrastic record gives the ungraded root plus ām, the empty
position of the old imperative, and the auxiliary with its own loṭ
and agreement, before personal endings and sandhi. Person and number
are both free. The example in the text is illustrative.
-/

inductive Person where
  | speaker | addressee | other
  deriving DecidableEq

inductive Count where
  | one | two | many
  deriving DecidableEq

structure Ending where
  mood : String
  person : Person
  number : Count
  deriving DecidableEq

inductive Construction where
  | direct (ending : Ending)
  | complex (stem : String) (oldEnding : Option Ending) (auxiliary : String) (ending : Ending)
  deriving DecidableEq

def know (h : Host) (e : Ending) : List Construction :=
  whenTrue (h.root == "vid.know" && e.mood == "loṭ")
    [.direct e, .complex "vidām" none "kṛñ" e]

def Know (q : Query Ending Construction) :=
  same q ∧ q.base.root = "vid.know" ∧ q.data.mood = "loṭ" ∧
    (answer q = .direct q.data ∨
      answer q = .complex "vidām" none "kṛñ" ⟨"loṭ",q.data.person,q.data.number⟩)

private def vid := bare "vid.know"
private def imperative : Ending := ⟨"loṭ",.addressee,.two⟩

-- coverage: 3.1.41 | exactKnow | Optional ungraded vidām with loss of the original loṭ and a matching imperative of kṛñ.
-- reading: 3.1.41 | exactKnow | Kāśikā takes iti as illustrating all persons and numbers for vid in the sense of knowing | Root analysis and underlying lakāra with agreement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactKnow : RuleExact "3.1.41" (run know) Know := by
  refine ⟨?_,⟨sample vid imperative (.complex "vidām" none "kṛñ" imperative),by decide⟩,
    ⟨sample vid imperative (.complex "vidām" none "kṛñ" {imperative with number := .many}),by decide⟩⟩
  rintro ⟨h,⟨m,p,n⟩,z⟩
  by_cases e : m = "loṭ" <;> simp [run_iff,know,when_iff,Know,e,and_assoc]

inductive Register where
  | ordinary | vedic
  deriving DecidableEq

structure MarkerSite where
  register : Register
  agent : Bool
  sarvadhatuka : Bool
  lakara : String
  blessing : Bool

def blessingRoots :=
  ["sthā.stand","gai.sound","gam.go","vac.speak","vid.know","śak.ability","ruh.arise"]

def bless (h : Host) (x : MarkerSite) : List Choice :=
  whenTrue (x.register == .vedic && x.agent && x.sarvadhatuka &&
    x.lakara == "liṅ" && x.blessing && blessingRoots.contains h.root)
    [.attach "aṅ"]

def Bless (q : Query MarkerSite Choice) :=
  same q ∧ q.data.register = .vedic ∧ q.data.agent = true ∧ q.data.sarvadhatuka = true ∧
  q.data.lakara = "liṅ" ∧ q.data.blessing = true ∧
  (q.base.root = "sthā.stand" ∨ q.base.root = "gai.sound" ∨
    q.base.root = "gam.go" ∨ q.base.root = "vac.speak" ∨ q.base.root = "vid.know" ∨
    q.base.root = "śak.ability" ∨ q.base.root = "ruh.arise") ∧ answer q = .attach "aṅ"

private def prayer : MarkerSite := ⟨.vedic,true,true,"liṅ",true⟩

-- coverage: 3.1.86 | exactBless | Prescribe aṅ instead of the ordinary agent class marker for the seven Vedic benedictive liṅ bases.
-- reading: 3.1.86 | exactBless | Nyāsa restricts the exception to sthā through ruh, with sārvadhātuka status available by 3.4.117. The separate dṛś addition prescribes ak | Lexical root, agent, Vedic register, liṅ meaning and suffix status | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.86.htm
theorem exactBless : RuleExact "3.1.86" (run bless) Bless := by
  refine ⟨?_,⟨sample vid prayer (.attach "aṅ"),by decide⟩,
    ⟨sample (bare "dṛś.see") prayer (.attach "aṅ"),by decide⟩⟩
  intro q
  simp [run_iff,bless,when_iff,blessingRoots,Bless,and_assoc]

/-! ## Object-like effects on an agent

The identifier of the participant persists between the two construals.
Process is the action or state instantiated in a particular bearer.
The bearer condition is essential, as the month in "sits for a month"
and the village in "goes to a village" do not bear that state or motion.
The comparison uses the same dhātu. Mere resemblance with a different
root is insufficient. A verbal l-suffix is required as Kāśikā explains.

The result of 87 and 88 is a transfer of access to operations. It retains
the original role and authorizes the four object-based consequences, each
still subject to its own suffixal environment. This is not a reassignment
of the noun to the accusative. In 89 and 90 a site is evaluated after
those independent conditions have been tested.
-/

inductive Role where
  | agent | object | instrument | location | other
  deriving DecidableEq

structure Reading where
  actor : Nat
  role : Role
  process : String
  bearer : Nat
  deriving DecidableEq

structure Predication where
  current : Reading
  finiteL : Bool
  comparisons : List (String × Reading)
  /-- Objects of this predicate, with the senses of the nouns. -/
  objects : List (Nat × String) := []

inductive Effect where
  | yak | middle | cin | likeCin | other
  deriving DecidableEq

structure Transfer where
  participant : Nat
  kept : Role
  gains : Effect
  deriving DecidableEq

def transfer (x : Predication) :=
  [Effect.yak,.middle,.cin,.likeCin].map (Transfer.mk x.current.actor x.current.role)

def TransferOf (x : Predication) (t : Transfer) :=
  t.participant = x.current.actor ∧ t.kept = x.current.role ∧
    (t.gains = .yak ∨ t.gains = .middle ∨ t.gains = .cin ∨ t.gains = .likeCin)

theorem transfer_iff (x : Predication) (t : Transfer) :
    t ∈ transfer x ↔ TransferOf x t := by
  rcases t with ⟨a,r,g⟩
  cases g <;> simp [transfer,TransferOf]

def acting (x : Predication) := x.finiteL && x.current.role == .agent

def objectLike (h : Host) (x : Predication) :=
  let r := x.current
  whenTrue (acting x && r.actor == r.bearer &&
    x.comparisons.contains (h.root,{r with role := .object})) (transfer x)

def ObjectLike (q : Query Predication Transfer) :=
  let x := q.data
  same q ∧ x.finiteL = true ∧ x.current.role = .agent ∧
  (∃ r, (q.base.root,r) ∈ x.comparisons ∧ r.role = .object ∧
   r.actor = x.current.actor ∧ r.bearer = r.actor ∧
   r.bearer = x.current.bearer ∧ r.process = x.current.process) ∧
  TransferOf x (answer q)

theorem compare_iff (h : Host) (x : Predication) :
    (x.current.actor = x.current.bearer ∧
      (h.root,{x.current with role := .object}) ∈ x.comparisons) ↔
    ∃ r, (h.root,r) ∈ x.comparisons ∧ r.role = .object ∧
      r.actor = x.current.actor ∧ r.bearer = r.actor ∧
      r.bearer = x.current.bearer ∧ r.process = x.current.process := by
  constructor
  · rintro ⟨eq,mem⟩
    exact ⟨_,mem,rfl,rfl,eq.symm,rfl,rfl⟩
  · rintro ⟨⟨a,r,p,b⟩,mem,hr,ha,hb,he,hp⟩
    simp only at hr ha hb he hp
    have eq : x.current.actor = x.current.bearer := ha.symm.trans (hb.symm.trans he)
    refine ⟨eq,?_⟩
    simpa only [hr,ha,hp,he] using mem

private def splitWood : Predication :=
  ⟨⟨4,.agent,"splitting",4⟩,true,[("bhid",⟨4,.object,"splitting",4⟩)],[]⟩
private def accessYak : Transfer := ⟨4,.agent,.yak⟩

-- coverage: 3.1.87 | exactObjectLike | Retain agency and transfer access to yak, middle voice, ciṇ and ciṇ-like treatment for the same patient-based process.
-- reading: 3.1.87 | exactObjectLike | Kāśikā and Nyāsa on object-located acts and states, the same root and l-termination. Individual effects still require their own environment | Participant roles, bearers and processes in aligned construals, lexical identity and verbal termination | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactObjectLike : RuleExact "3.1.87" (run objectLike) ObjectLike := by
  refine ⟨?_,⟨sample (bare "bhid") splitWood accessYak,by decide⟩,
    ⟨sample (bare "chid") splitWood accessYak,by decide⟩⟩
  intro q
  simp [run_iff,objectLike,acting,when_iff,transfer_iff,ObjectLike,← compare_iff,and_assoc]

def tapas (h : Host) (x : Predication) :=
  whenTrue (acting x && h.root == "tap.heat" && (x.objects.map Prod.snd).contains "tapas.austerity")
    (transfer x)

def Tapas (q : Query Predication Transfer) :=
  same q ∧ q.data.finiteL = true ∧ q.data.current.role = .agent ∧ q.base.root = "tap.heat" ∧
  (∃ obj, (obj,"tapas.austerity") ∈ q.data.objects) ∧ TransferOf q.data (answer q)

private def ascetic : Predication :=
  ⟨⟨4,.agent,"acquiring",4⟩,true,[("tap.heat",⟨4,.object,"suffering",4⟩)],[(2,"tapas.austerity")]⟩

-- coverage: 3.1.88 | exactTapas | Extend the object-like privileges of tap to an agent with tapas as object even when the processes differ.
-- reading: 3.1.88 | exactTapas | Kāśikā reads a special grant for tap in heating with ascetic tapas as object, excluding heating gold | Lexical root, l-termination, role and dependencies of the agent’s predicate | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactTapas : RuleExact "3.1.88" (run tapas) Tapas := by
  refine ⟨?_,⟨sample (bare "tap.heat") ascetic accessYak,by decide⟩,
    ⟨sample (bare "tap.heat") {ascetic with objects := [(2,"gold")]} accessYak,by decide⟩⟩
  intro q
  simp [run_iff,tapas,when_iff,acting,Tapas,transfer_iff,List.mem_map,and_assoc]

inductive Source where
  | analogy | passive | special (rule : Catalog.Ref)
  deriving DecidableEq

structure Proposal where
  origin : Source
  effect : Effect
  deriving DecidableEq

structure Site where
  predication : Predication
  proposals : List Proposal

def proposed (h : Host) (x : Site) (e : Effect) :=
  (objectLike h x.predication).contains ⟨x.predication.current.actor,.agent,e⟩ &&
    x.proposals.contains ⟨.analogy,e⟩

def Proposed (h : Host) (x : Site) (e : Effect) :=
  ObjectLike (sample h x.predication ⟨x.predication.current.actor,.agent,e⟩) ∧
    Proposal.mk .analogy e ∈ x.proposals

theorem proposed_iff (h : Host) (x : Site) (e : Effect) :
    proposed h x e = true ↔ Proposed h x e := by
  unfold Proposed
  rw [← exactObjectLike.iff_spec,run_iff]
  simp [sample,same,answer,proposed]

def suppress (h : Host) (x : Site) :=
  whenTrue (["duh.milk","snu.flow","nam.bend"].contains h.root)
    (([Effect.yak,.cin].filter (proposed h x)).map (Proposal.mk .analogy))

def Suppress (q : Query Site Proposal) :=
  same q ∧ (q.base.root = "duh.milk" ∨ q.base.root = "snu.flow" ∨ q.base.root = "nam.bend") ∧
  (answer q).origin = .analogy ∧ ((answer q).effect = .yak ∨ (answer q).effect = .cin) ∧
  Proposed q.base q.data (answer q).effect

private def cow : Site :=
  ⟨⟨⟨4,.agent,"milking",4⟩,true,[("duh.milk",⟨4,.object,"milking",4⟩)],[]⟩,
    [⟨.analogy,.cin⟩,⟨.special ⟨3,1,63⟩,.cin⟩,⟨.analogy,.middle⟩]⟩

-- coverage: 3.1.89 | exactSuppress | Veto only the analogically transferred yak and ciṇ proposals on duh, snu and nam.
-- reading: 3.1.89 | exactSuppress | Kāśikā preserves passive and separately prescribed effects, especially optional ciṇ by 3.1.63. The supplementary list is independent | The 87 comparison and the ordinary proposals at this suffix site with their individual origins | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactSuppress : RuleExact "3.1.89" (run suppress) Suppress := by
  refine ⟨?_,⟨sample (bare "duh.milk") cow ⟨.analogy,.cin⟩,by decide⟩,
    ⟨sample (bare "duh.milk") cow ⟨.special ⟨3,1,63⟩,.cin⟩,by decide⟩⟩
  rintro ⟨h,d,t,r,e⟩
  simp only [run_iff,suppress,when_iff,List.mem_map,List.mem_filter,proposed_iff,
    Suppress,answer]
  cases r <;> cases e <;> simp [and_assoc]

inductive Voice where
  | middle | active
  deriving DecidableEq

structure Pair where
  marker : String
  voice : Voice
  deriving DecidableEq

def eastern (h : Host) (x : Site) : List Pair :=
  whenTrue (proposed h x .yak && proposed h x .middle &&
    ["kuṣ.extract","rañj.dye"].contains h.root)
    [⟨"śyan",.active⟩,⟨"yak",.middle⟩]

def Eastern (q : Query Site Pair) :=
  same q ∧ Proposed q.base q.data .yak ∧ Proposed q.base q.data .middle ∧
  (q.base.root = "kuṣ.extract" ∨ q.base.root = "rañj.dye") ∧
  (((answer q).marker = "śyan" ∧ (answer q).voice = .active) ∨
    ((answer q).marker = "yak" ∧ (answer q).voice = .middle))

private def cloth : Site :=
  ⟨⟨⟨4,.agent,"dyeing",4⟩,true,[("rañj.dye",⟨4,.object,"dyeing",4⟩)],[]⟩,
    [⟨.analogy,.yak⟩,⟨.analogy,.middle⟩]⟩

-- coverage: 3.1.90 | exactEastern | Allow the linked śyan and active voice option beside yak and middle voice for agentive kuṣ and rañj.
-- reading: 3.1.90 | exactEastern | Kāśikā on regulated optionality only where both yak and middle are pending by analogy. No extension to perfect, benedictive, sya, tāsi or aorist sites lacking yak | The 87 comparison and actual pre-intervention proposals at the same site, including source and effect | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactEastern : RuleExact "3.1.90" (run eastern) Eastern := by
  refine ⟨?_,⟨sample (bare "rañj.dye") cloth ⟨"śyan",.active⟩,by decide⟩,
    ⟨sample (bare "rañj.dye") cloth ⟨"yak",.active⟩,by decide⟩⟩
  rintro ⟨h,x,t,m,v⟩
  simp [run_iff,eastern,when_iff,proposed_iff,Eastern,answer,and_assoc]

theorem effects :
    run objectLike (sample (bare "tap.heat") ascetic accessYak) = false ∧
    run tapas (sample (bare "tap.heat") ascetic accessYak) = true ∧
    run suppress (sample (bare "duh.milk") cow ⟨.analogy,.middle⟩) = false ∧
    run eastern (sample (bare "rañj.dye") cloth ⟨"yak",.middle⟩) = true ∧
    run eastern (sample (bare "rañj.dye")
      {cloth with proposals := [⟨.analogy,.middle⟩,⟨.analogy,.cin⟩]} ⟨"śyan",.active⟩) = false :=
  by decide

/-! ## The word designated by a locative in the instruction

The abstract term in the instruction may denote an entire category.
Its extension here is the list of matching word occurrences in the
utterance. The locative is the case of the *term* in the rule.
The syntactic case of the matching word can be different. A separate
relation checks semantic connection with this verbal occurrence.
-/

inductive Case where
  | first | second | third | fourth | fifth | sixth | seventh
  deriving DecidableEq

structure Word where
  token : Nat
  lemma : String
  actual : Case
  deriving DecidableEq

structure Mention where
  grammaticalCase : Case
  referents : List Word

structure Environment where
  rule : Catalog.Ref
  verb : Nat
  mentions : List Mention
  links : List (Nat × Nat)
  result : String × Word

def matching (x : Environment) :=
  (x.mentions.filter (fun m => m.grammaticalCase == .seventh)).flatMap Mention.referents

def designate (x : Environment) :=
  Obligation.inScope x.rule &&
    (matching x).any fun w =>
      x.links.contains (w.token,x.verb) && x.result == ("upapada",w)

def Designate (x : Environment) :=
  Obligation.AfterHeading x.rule ∧ x.result.1 = "upapada" ∧
    (x.result.2.token,x.verb) ∈ x.links ∧
    ∃ m ∈ x.mentions, m.grammaticalCase = .seventh ∧ x.result.2 ∈ m.referents

private def pot : Word := ⟨2,"kumbha",.second⟩
private def potter : Environment :=
  ⟨⟨3,2,1⟩,5,[⟨.seventh,[pot]⟩],[(2,5)],("upapada",pot)⟩

-- coverage: 3.1.92 | exactUpapada | Designate the connected word denoted by a locative term under the second dhātu heading.
-- reading: 3.1.92 | exactUpapada | Kāśikā takes the locative in the rule and requires semantic connection with this root instance, not just cooccurrence | Catalog reference, case and denotation of grammatical terms, word occurrences and dependency analysis | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactUpapada : RuleExact "3.1.92" designate Designate := by
  refine ⟨?_,⟨potter,by decide⟩,⟨{potter with links := [(2,6)]},by decide⟩⟩
  rintro ⟨r,v,ms,links,label,w⟩
  simp [designate,Obligation.inScope_iff,matching,Designate,List.mem_flatMap]
  simp [and_assoc,and_left_comm,and_comm]
  intro _ _
  constructor
  · rintro ⟨m,c,h,t,k⟩
    exact ⟨k,m,c,h,t⟩
  · rintro ⟨k,m,c,h,t⟩
    exact ⟨m,c,h,t,k⟩

/-! ## Agent nouns

For 134 the three gaṇas are **nominal** lists. Each entry gives a
base abstracted from a noun, together with the conditions of that
entry, such as causative formation, naming, or a particular governor.
The connection between a nominal gaṇa entry and its verbal base is
lexicographic input. This includes the open pacādi list. The affix
is never an input. Requirements and facts use the same feature keys.
The query concerns agent formation, not the independently exceptional
meanings of any particular derivative.
-/

inductive Lexicon where
  | nandi | grahi | paci | other (name : String)
  deriving DecidableEq

inductive Feature where
  | name | causative | negative | inanimate
  | connected (form : String)
  | lexical (property : String)
  deriving DecidableEq

structure Entry where
  book : Lexicon
  base : Host
  required : List Feature
  deriving DecidableEq

structure AgentSite where
  agent : Bool
  facts : List Feature
  entries : List Entry

def ordered : Lexicon → Option String
  | .nandi => some "lyu"
  | .grahi => some "ṇini"
  | .paci => some "ac"
  | .other _ => none

def agentAffix (h : Host) (x : AgentSite) :=
  whenTrue x.agent (x.entries.filterMap fun e =>
    if h == e.base && e.required.all x.facts.contains then ordered e.book else none)

def EntryOf (h : Host) (x : AgentSite) (b : Lexicon) :=
  ∃ fs, Entry.mk b h fs ∈ x.entries ∧ ∀ t ∈ fs, t ∈ x.facts

def AgentAffix (q : Query AgentSite String) :=
  same q ∧ q.data.agent = true ∧
    ((EntryOf q.base q.data .nandi ∧ answer q = "lyu") ∨
     (EntryOf q.base q.data .grahi ∧ answer q = "ṇini") ∨
     (EntryOf q.base q.data .paci ∧ answer q = "ac"))

private def naming : AgentSite :=
  ⟨true,[.name,.causative],[⟨.nandi,bare "nand.ṇic",[.name,.causative]⟩]⟩

-- coverage: 3.1.134 | exactAgentAffix | Assign lyu, ṇini and ac respectively to qualifying agent bases of the nandyādi, grahyādi and pacādi nominal lists.
-- reading: 3.1.134 | exactAgentAffix | Kāśikā takes ādi distributively and derives the bases by abstraction from nominal gaṇas, with conditions on individual entries | Independent nominal lexicon including open pacādi, extracted verbal bases and entry restrictions, facts of this use and agent sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
theorem exactAgentAffix : RuleExact "3.1.134" (run agentAffix) AgentAffix := by
  refine ⟨?_,⟨sample (bare "nand.ṇic") naming "lyu",by decide⟩,
    ⟨sample (bare "nand.ṇic") {naming with facts := [.causative]} "lyu",by decide⟩⟩
  intro q
  simp only [run_iff,agentAffix,when_iff,AgentAffix,List.mem_filterMap]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨b,h,fs⟩,mem,eq⟩
    change (if q.base == h && fs.all q.data.facts.contains then ordered b else none) = _ at eq
    split at eq
    · rename_i good
      simp [List.all_eq_true] at good
      rcases good with ⟨rfl,hf⟩
      cases b <;> simp [ordered] at eq
      · exact .inl ⟨⟨_,mem,hf⟩,eq.symm⟩
      · exact .inr (.inl ⟨⟨_,mem,hf⟩,eq.symm⟩)
      · exact .inr (.inr ⟨⟨_,mem,hf⟩,eq.symm⟩)
    · contradiction
  · rintro (⟨⟨fs,mem,hf⟩,eq⟩ | ⟨⟨fs,mem,hf⟩,eq⟩ | ⟨⟨fs,mem,hf⟩,eq⟩) <;>
      exact ⟨_,mem,by simp [ordered,List.all_eq_true,eq]; exact hf⟩

/-- Keys are lexical families as identified in Nyāsa 138.
pāri covers the curādi and causative pṛ analyses, vedi the curādi
and causatives of vid, ceti the curādi cit analysis and sāhi the
curādi and causative sah analyses. Sāti is the sūtra root.
The built-in ud of udeji is represented explicitly. The two additional
cases explained by ca are separated from the bare list. A go-ādi
analysis is of a connected upapada in a name. -/
structure Agent where
  agent : Bool
  name : Bool
  goGroup : List String

def shaBare :=
  ["lip.smear","vid.obtain","dhṛñ.ṇic","pāra.curādi","pṛ.ṇic",
   "vid.curādi","vid.ṇic","cit.curādi","sāti","sah.curādi","sah.ṇic"]

inductive ShaGrant where
  | attach (affix : String)
  | overrideObject (prior affix : String)
  deriving DecidableEq

def sha (h : Host) (x : Agent) : List ShaGrant :=
  let listed := if h.preverbs.isEmpty then shaBare.contains h.root
                else h == ⟨"ej.ṇic",["ud"]⟩
  let named := h == bare "vid.obtain" && x.name && !x.goGroup.isEmpty
  whenTrue x.agent
    (whenTrue (listed || h == ⟨"lip.smear",["ni"]⟩) [.attach "śa"] ++
     whenTrue named [.overrideObject "aṇ" "śa"])

def Sha (q : Query Agent ShaGrant) :=
  same q ∧ q.data.agent = true ∧
    ((((q.base.preverbs = [] ∧
      (q.base.root = "lip.smear" ∨ q.base.root = "vid.obtain" ∨
       q.base.root = "dhṛñ.ṇic" ∨ q.base.root = "pāra.curādi" ∨
       q.base.root = "pṛ.ṇic" ∨ q.base.root = "vid.curādi" ∨
       q.base.root = "vid.ṇic" ∨ q.base.root = "cit.curādi" ∨ q.base.root = "sāti" ∨
       q.base.root = "sah.curādi" ∨ q.base.root = "sah.ṇic")) ∨
     (q.base.root = "ej.ṇic" ∧ q.base.preverbs = ["ud"]) ∨
     (q.base.root = "lip.smear" ∧ q.base.preverbs = ["ni"])) ∧ answer q = .attach "śa") ∨
     (q.base = bare "vid.obtain" ∧ q.data.name = true ∧ (∃ w, w ∈ q.data.goGroup) ∧
       answer q = .overrideObject "aṇ" "śa"))

private def agent : Agent := ⟨true,false,[]⟩

-- coverage: 3.1.138 | exactSha | Assign śa for the nine unprefixed agent bases with the internal ud of udeji and supplementary nilimpa.
-- reading: 3.1.138 | exactSha | Nyāsa on the root identities and the additions by ca. The go-ādi naming addition has the same affix as bare vind and concerns its interaction with object aṇ | Lexical family with derivational analysis, preverbs, agent sense, connected go-ādi words and naming | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.138.htm
theorem exactSha : RuleExact "3.1.138" (run sha) Sha := by
  refine ⟨?_,⟨sample ⟨"ej.ṇic",["ud"]⟩ agent (.attach "śa"),by decide⟩,
    ⟨sample ⟨"ej.ṇic",["pra","ud"]⟩ agent (.attach "śa"),by decide⟩⟩
  rintro ⟨⟨r,p⟩,x,t⟩
  have nonempty : (∃ w, w ∈ x.goGroup) ↔ x.goGroup ≠ [] := by
    cases x.goGroup <;> simp
  cases p <;> simp [run_iff,sha,when_iff,Sha,shaBare,bare,and_assoc,nonempty]

/-- Indices follow the unaccented
[Dhātupāṭha](https://sanskritdocuments.org/doc_z_misc_major_works/dhatupatha.pdf)
at pages 33–34. The range is 1.965 through 1.996, not the homonymous
1.941 under ghaṭādi. These are edition-specific identifiers supplied
with the lexical root, independent of the numbers cited in Nyāsa.
An ordinary pass leaves ac and other applicable agent rules intact.
The tan addition belongs to the following ca in Nyāsa. -/
structure Index where
  agent : Bool
  book : Nat
  entry : Nat

def jval (h : Host) (x : Index) : List Choice :=
  whenTrue (x.agent && h.preverbs.isEmpty && x.book == 1 &&
    decide (964 < x.entry && x.entry < 997)) [.attach "ṇa", .pass]

def Jval (q : Query Index Choice) :=
  same q ∧ q.data.agent = true ∧ q.base.preverbs = [] ∧ q.data.book = 1 ∧
  (∃ n, n < 32 ∧ q.data.entry = 965 + n) ∧
  (answer q = .attach "ṇa" ∨ answer q = .pass)

theorem range_iff (n : Nat) :
    (964 < n ∧ n < 997) ↔ ∃ k, k < 32 ∧ n = 965 + k := by
  constructor
  · intro h
    exact ⟨n-965,by omega⟩
  · rintro ⟨k,h,e⟩
    omega

-- coverage: 3.1.140 | exactJval | Grant optional ṇa for unprefixed agents in the full second jval through kas range.
-- reading: 3.1.140 | exactJval | Kāśikā and Nyāsa on inherited optionality, the range distinct from ghaṭādi and the preverb restriction | Agent sense, preverbs and root index in the specified edition of the Dhātupāṭha | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.140.htm
theorem exactJval : RuleExact "3.1.140" (run jval) Jval := by
  refine ⟨?_,⟨sample (bare "kas") ⟨true,1,996⟩ (.attach "ṇa"),by decide⟩,
    ⟨sample (bare "jval") ⟨true,1,941⟩ (.attach "ṇa"),by decide⟩⟩
  intro q
  simp [run_iff,jval,when_iff,Jval,← range_iff,and_assoc]

/-! ## Fixed kṛtya formations

Output gives the marked suffix and the conventional stem (including
the feminine ending when expressly specified). Ordinary accent assignment
is distinct from the accent exceptions recorded here. The semantic
classifications refer to lexical meanings, not spellings of derivatives.
The analysis of the compound member includes its relation to the root.
[Padamañjarī 114 and 129](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/प्रथमः_पादः)
specifies the two analyses of the rite, the two roots for the sun,
the special sense of wealth, the accent on kṛṣṭapacya, and the
conventional ritual contexts of the offering and the inserted verse.
-/

inductive Accent where
  | ordinary | initial | final
  deriving DecidableEq

structure Form where
  marked : String
  stem : String
  tone : Accent := .ordinary
  deriving DecidableEq

def yat (s : String) : Form := ⟨"yat",s,.ordinary⟩
def kyap (s : String) : Form := ⟨"kyap",s,.ordinary⟩
def nyat (s : String) : Form := ⟨"ṇyat",s,.ordinary⟩

inductive Referent where
  | blameworthy | forSale | unrestricted | lord | vaisya
  | consecrationRite | sun | falseUtterance | pleasing
  | wealthOtherThanGoldSilver | ripeningOnTilledGround | untroubled
  | measure | dwelling | offering | verse | other
  deriving DecidableEq

structure Lexical where
  denotation : Referent
  feminine : Bool
  member : Option String := none
  deriving DecidableEq

def fixedYat (h : Host) (x : Lexical) :=
  whenTrue h.preverbs.isEmpty <|
  match x.denotation with
  | .blameworthy => whenTrue (h.root == "vad.speak" && x.member == some "nañ") [yat "avadya"]
  | .forSale => whenTrue (h.root == "paṇ.trade" && x.member.isNone) [yat "paṇya"]
  | .unrestricted => whenTrue (h.root == "vṛṅ.share" && x.feminine && x.member.isNone) [yat "varyā"]
  | _ => []

def FixedYat (q : Query Lexical Form) :=
  same q ∧
    ((q.base = bare "vad.speak" ∧ q.data.denotation = .blameworthy ∧
      q.data.member = some "nañ" ∧ answer q = yat "avadya") ∨
     (q.base = bare "paṇ.trade" ∧ q.data.denotation = .forSale ∧
      q.data.member = none ∧ answer q = yat "paṇya") ∨
     (q.base = bare "vṛṅ.share" ∧ q.data.denotation = .unrestricted ∧
      q.data.feminine = true ∧ q.data.member = none ∧ answer q = yat "varyā"))

-- coverage: 3.1.101 | exactFixedYat | Supply avadya, paṇya and feminine varyā in their three distinct lexical readings.
-- reading: 3.1.101 | exactFixedYat | Kāśikā and Nyāsa on negative vad, paṇ in trade and vṛṅ in unrestricted sharing, retaining the feminine restriction against Bhatti's variant | Unprefixed lexical bases, constituent, conventional sense and intended gender | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.101.htm
theorem exactFixedYat : RuleExact "3.1.101" (run fixedYat) FixedYat := by
  refine ⟨?_,⟨sample (bare "vṛṅ.share") ⟨.unrestricted,true,none⟩ (yat "varyā"),by decide⟩,
    ⟨sample (bare "vṛṅ.share") ⟨.unrestricted,false,none⟩ (yat "varya"),by decide⟩⟩
  rintro ⟨⟨r,p⟩,⟨s,f,w⟩,t⟩
  cases s <;> simp [run_iff,fixedYat,when_iff,FixedYat,bare,and_assoc,and_comm,and_left_comm]

def arya (h : Host) (r : Referent) : List Form :=
  whenTrue (h == bare "ṛ.go" && [Referent.lord,.vaisya].contains r)
    [⟨"yat","arya",if r == .lord then .final else .initial⟩]

def Arya (q : Query Referent Form) :=
  same q ∧ q.base.root = "ṛ.go" ∧ q.base.preverbs = [] ∧
    ((q.data = .lord ∧ answer q = ⟨"yat","arya",.final⟩) ∨
     (q.data = .vaisya ∧ answer q = ⟨"yat","arya",.initial⟩))

-- coverage: 3.1.103 | exactArya | Replace expected ṇyat by yat for arya with final accent for a lord and initial accent for a vaiśya.
-- reading: 3.1.103 | exactArya | Nyāsa distinguishes the two accentual readings of the single written stem derived from unprefixed ṛ of motion | Lexical base, preverbs and intended referent | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.103.htm
theorem exactArya : RuleExact "3.1.103" (run arya) Arya := by
  refine ⟨?_,⟨sample (bare "ṛ.go") .lord ⟨"yat","arya",.final⟩,by decide⟩,
    ⟨sample (bare "ṛ.go") .vaisya ⟨"yat","arya",.final⟩,by decide⟩⟩
  rintro ⟨⟨r,p⟩,s,t⟩
  cases s <;> simp [run_iff,arya,when_iff,Arya,bare,and_assoc]

inductive ReadingRole where
  | agent | object | patientAgent | instrument | location | other
  deriving DecidableEq

structure Interpretation where
  role : ReadingRole
  sense : Referent
  member : Option String
  deriving DecidableEq

def rite (x : Interpretation) :=
  (x.role == .object && x.member == some "rājan.king") ||
  (x.role == .location && x.member == some "rājan.soma")

def fixedKyap (h : Host) (x : Interpretation) : List Form :=
  whenTrue h.preverbs.isEmpty <|
  match x.sense with
  | .consecrationRite => whenTrue (h.root == "su.press" && rite x) [kyap "rājasūya"]
  | .sun => whenTrue (["sṛ.move","sū.impel"].contains h.root &&
      x.role == .agent && x.member.isNone) [kyap "sūrya"]
  | .falseUtterance => whenTrue (h.root == "vad.speak" && x.role == .object &&
      x.member == some "mṛṣā") [kyap "mṛṣodya"]
  | .pleasing => whenTrue (h.root == "ruc.please" && x.role == .agent && x.member.isNone) [kyap "rucya"]
  | .wealthOtherThanGoldSilver => whenTrue (h.root == "gup.protect" && x.role == .object &&
      x.member.isNone) [kyap "kupya"]
  | .ripeningOnTilledGround => whenTrue (h.root == "pac" && x.role == .patientAgent &&
      x.member == some "kṛṣṭa") [⟨"kyap","kṛṣṭapacya",.final⟩]
  | .untroubled => whenTrue (h.root == "vyath" && x.role == .agent &&
      x.member == some "nañ") [kyap "avyathya"]
  | _ => []

def FixedKyap (q : Query Interpretation Form) :=
  let x := q.data
  same q ∧ q.base.preverbs = [] ∧
    ((q.base.root = "su.press" ∧ x.sense = .consecrationRite ∧
      ((x.member = some "rājan.king" ∧ x.role = .object) ∨
       (x.member = some "rājan.soma" ∧ x.role = .location)) ∧ answer q = kyap "rājasūya") ∨
     ((q.base.root = "sṛ.move" ∨ q.base.root = "sū.impel") ∧
       x = ⟨.agent,.sun,none⟩ ∧ answer q = kyap "sūrya") ∨
     (q.base.root = "vad.speak" ∧ x = ⟨.object,.falseUtterance,some "mṛṣā"⟩ ∧
       answer q = kyap "mṛṣodya") ∨
     (q.base.root = "ruc.please" ∧ x = ⟨.agent,.pleasing,none⟩ ∧ answer q = kyap "rucya") ∨
     (q.base.root = "gup.protect" ∧ x = ⟨.object,.wealthOtherThanGoldSilver,none⟩ ∧
       answer q = kyap "kupya") ∨
     (q.base.root = "pac" ∧ x = ⟨.patientAgent,.ripeningOnTilledGround,some "kṛṣṭa"⟩ ∧
       answer q = ⟨"kyap","kṛṣṭapacya",.final⟩) ∨
     (q.base.root = "vyath" ∧ x = ⟨.agent,.untroubled,some "nañ"⟩ ∧ answer q = kyap "avyathya"))

private def crop : Interpretation := ⟨.patientAgent,.ripeningOnTilledGround,some "kṛṣṭa"⟩

-- coverage: 3.1.114 | exactFixedKyap | Form all seven fixed kyap stems, distinguishing the two rite and sun derivations, the wealth sense and agentive readings.
-- reading: 3.1.114 | exactFixedKyap | Kāśikā with Padamañjarī on the lexicalized compounds, changed initial of kupya and the final accent of patient-agent kṛṣṭapacya | Root and accompanying member with its sense, lexical referent and derivational role | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/प्रथमः_पादः
theorem exactFixedKyap : RuleExact "3.1.114" (run fixedKyap) FixedKyap := by
  refine ⟨?_,⟨sample (bare "pac") crop ⟨"kyap","kṛṣṭapacya",.final⟩,by decide⟩,
    ⟨sample (bare "pac") {crop with role := .object} ⟨"kyap","kṛṣṭapacya",.final⟩,by decide⟩⟩
  rintro ⟨h,⟨r,s,m⟩,t⟩
  cases s <;> simp [run_iff,fixedKyap,when_iff,FixedKyap,rite,and_assoc,and_comm,and_left_comm]

/-- Gerundive denotation follows the ordinary 3.4.70 division.
A transitive analysis includes all object referents, even unexpressed
ones. The nearest preverb matters for ā-su. The other seven roots do
not inherit ā. In particular ā-cam qualifies by virtue of cam itself.
The extra dabh is the independent root of the commentary.
-/
inductive Target where
  | process | object (id : Nat) | other
  deriving DecidableEq

structure Gerundive where
  objects : List Nat
  target : Target

def regular (x : Gerundive) :=
  (if x.objects.isEmpty then [Target.process] else x.objects.map Target.object).contains x.target

def Regular (x : Gerundive) :=
  (x.objects = [] ∧ x.target = .process) ∨ (∃ n ∈ x.objects, x.target = .object n)

theorem regular_iff (x : Gerundive) : regular x = true ↔ Regular x := by
  by_cases h : x.objects = []
  · simp [regular,Regular,h]
  · simp [regular,Regular,h,List.mem_map]
    constructor <;> rintro ⟨n,m,e⟩ <;> exact ⟨n,m,e.symm⟩

def strengthened (h : Host) (x : Gerundive) : List Choice :=
  let press := h.root == "su.press" && h.preverbs.reverse.head? == some "ā"
  let others := ["yu.mix","vap.sow","rap.speak","lap.speak","trap.shame","cam.eat","dabh"]
  whenTrue (regular x && (press || others.contains h.root)) [.attach "ṇyat"]

def Strengthened (q : Query Gerundive Choice) :=
  same q ∧ Regular q.data ∧
  ((q.base.root = "su.press" ∧ ∃ before, q.base.preverbs = before ++ ["ā"]) ∨
   q.base.root = "yu.mix" ∨ q.base.root = "vap.sow" ∨ q.base.root = "rap.speak" ∨
   q.base.root = "lap.speak" ∨ q.base.root = "trap.shame" ∨ q.base.root = "cam.eat" ∨
   q.base.root = "dabh") ∧ answer q = .attach "ṇyat"

theorem end_iff (ps : List String) :
    ps.reverse.head? = some "ā" ↔ ∃ before, ps = before ++ ["ā"] := by
  constructor
  · intro e
    cases h : ps.reverse with
    | nil => simp [h] at e
    | cons p rest =>
      simp [h] at e
      subst p
      exact ⟨rest.reverse,by simpa using (congrArg List.reverse h)⟩
  · rintro ⟨xs,rfl⟩
    simp

private def transitive : Gerundive := ⟨[5],.object 5⟩

-- coverage: 3.1.126 | exactStrengthened | Apply ṇyat to ā-su and the remaining named roots with the addition dabh, preserving ordinary object or action sense.
-- reading: 3.1.126 | exactStrengthened | Kāśikā and Nyāsa distinguish pressing and mixing from homophones and restrict the preverb condition to su | Lexical identities, ordered preverbs, object analysis and intended denotation | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.126.htm
theorem exactStrengthened : RuleExact "3.1.126" (run strengthened) Strengthened := by
  refine ⟨?_,⟨sample ⟨"su.press",["ā"]⟩ transitive (.attach "ṇyat"),by decide⟩,
    ⟨sample (bare "su.press") transitive (.attach "ṇyat"),by decide⟩⟩
  intro q
  simp only [run_iff,strengthened,when_iff,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,regular_iff,end_iff]
  simp [Strengthened,and_assoc]

/-- The ritual features describe the established class of the referent,
not necessarily the occasion of the current utterance. In particular
a verse of the inserted type can be mentioned outside the kindling
rite. The wording of 129 picks out a class by its characteristic use.
-/
structure Ritual where
  sense : Referent
  role : ReadingRole
  ingredients : List String := []
  deity : String := ""
  occasion : String := ""
  variantRite : Bool := false
  between : Option (String × String) := none

def indra (x : Ritual) :=
  x.deity == "Indra" && x.occasion == "new moon" &&
  x.ingredients.contains "curds" && x.ingredients.contains "milk" &&
  x.ingredients.all (fun a => a == "curds" || a == "milk")

def Indra (x : Ritual) :=
  x.deity = "Indra" ∧ x.occasion = "new moon" ∧
    ∀ a, a ∈ x.ingredients ↔ a = "curds" ∨ a = "milk"

theorem indra_iff (x : Ritual) : indra x = true ↔ Indra x := by
  simp [indra,Indra,List.all_eq_true,and_assoc]
  intro _ _
  constructor
  · rintro ⟨c,m,h⟩ a
    exact ⟨h a,fun e => by rcases e with rfl|rfl <;> assumption⟩
  · intro h
    exact ⟨(h _).mpr (.inl rfl),(h _).mpr (.inr rfl),fun a => (h a).mp⟩

def fixedNyat (h : Host) (x : Ritual) : List Form :=
  match x.sense with
  | .measure => whenTrue (h == bare "māṅ.measure" && x.role == ReadingRole.instrument) [nyat "pāyya"]
  | .offering => whenTrue (h == Host.mk "nī" ["sam"] && x.role == ReadingRole.object && indra x) [nyat "sānnāyya"]
  | .dwelling => whenTrue (h == Host.mk "ci.gather" ["ni"] && x.role == ReadingRole.location) [nyat "nikāyya"]
  | .verse => whenTrue (h == bare "dhāñ" && x.role == ReadingRole.instrument && x.variantRite &&
      x.between == some ("samidhyamānavatī","samiddhavatī")) [nyat "dhāyyā"]
  | _ => []

def FixedNyat (q : Query Ritual Form) :=
  let x := q.data
  same q ∧
    ((x.role = .instrument ∧ x.sense = .measure ∧ q.base = bare "māṅ.measure" ∧
        answer q = nyat "pāyya") ∨
     (x.role = .object ∧ x.sense = .offering ∧ Indra x ∧ q.base = ⟨"nī",["sam"]⟩ ∧
        answer q = nyat "sānnāyya") ∨
     (x.role = .location ∧ x.sense = .dwelling ∧ q.base = ⟨"ci.gather",["ni"]⟩ ∧
        answer q = nyat "nikāyya") ∨
     (x.role = .instrument ∧ x.sense = .verse ∧ x.variantRite = true ∧
        x.between = some ("samidhyamānavatī","samiddhavatī") ∧ q.base = bare "dhāñ" ∧
        answer q = nyat "dhāyyā"))

private def offering : Ritual :=
  { sense := .offering,role := .object,ingredients := ["milk","curds"],
    deity := "Indra",occasion := "new moon" }

-- coverage: 3.1.129 | exactFixedNyat | Derive pāyya, sānnāyya, nikāyya and dhāyyā with their separate lexical and ritual restrictions.
-- reading: 3.1.129 | exactFixedNyat | Kāśikā with Padamañjarī on measure, Indra’s new-moon offering, dwelling and inserted kindling verse, using their conventional classes | Root, constituents, denotation and role, referent’s ritual classification and position | https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/प्रथमः_पादः
theorem exactFixedNyat : RuleExact "3.1.129" (run fixedNyat) FixedNyat := by
  refine ⟨?_,⟨sample ⟨"nī",["sam"]⟩ offering (nyat "sānnāyya"),by decide⟩,
    ⟨sample ⟨"nī",["sam"]⟩ {offering with deity := "Agni"} (nyat "sānnāyya"),by decide⟩⟩
  intro q
  cases h : q.data.sense <;>
    simp [run_iff,fixedNyat,when_iff,FixedNyat,h,indra_iff,and_assoc,and_comm,and_left_comm]

theorem lexicalContrasts :
    run fixedYat (sample (bare "vad.speak") ⟨.blameworthy,false,some "nañ"⟩ (yat "avadya")) = true ∧
    run fixedKyap (sample (bare "vad.speak") ⟨.object,.falseUtterance,some "mṛṣā"⟩
      (kyap "mṛṣodya")) = true ∧
    run sha (sample (bare "vid.obtain") ⟨true,true,["go"]⟩ (.overrideObject "aṇ" "śa")) = true ∧
    run sha (sample (bare "vid.obtain") ⟨true,false,["go"]⟩ (.overrideObject "aṇ" "śa")) = false ∧
    run jval (sample (bare "jval") ⟨true,1,965⟩ .pass) = true ∧
    run jval (sample ⟨"jval",["pra"]⟩ ⟨true,1,965⟩ (.attach "ṇa")) = false ∧
    run strengthened (sample ⟨"su.press",["ā","pra"]⟩ transitive (.attach "ṇyat")) = false ∧
    run strengthened (sample ⟨"su.press",["pra","ā"]⟩ transitive (.attach "ṇyat")) = true :=
  by decide

end Panini.Certified.ClassMarkers
