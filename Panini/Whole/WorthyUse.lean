import Panini.Whole.Worthy
import Panini.Certified.WordJoins
import Panini.Certified.StemEndings
import Panini.Certified.VerbAlternation

/-!
# Recovering the support of a conventional derivative

For 4.4.85–97 the source case can be unknown. The input gives a lexical
key in IAST and semantic evidence including the *other* case where
relevant. The parser proposes the case of the support, checks the
lexical grant, then follows the surviving suffix through the stem
operations. The reverse search can include the earlier Worthy fitness
analyses in the same pool. It retains the reading and the source case
even where several histories yield one spelling.

The analyst supplies the senses, conventional status and lexical
identities, including the competing views of an ambiguous expression.
Compound scope is confined to transparent sītā and hala finals with
an already joined nonempty first part. No inference of that boundary,
of speech intent, of a hidden debt or of unsupplied alternative
interpretations is claimed. We take the derivational branch. The
result is a stem before inflection. Pitch is retained for the stipulated
form and when already supplied by Worthy. We follow Fitness on the
mantra as denotation and on the saṃjñā restriction from 4.4.89.

Sources for source roles, semantic exclusions, compound extension,
simultaneous aṇ and yat, and the distinct ya with ṣuk
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.89.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.92.htm

Kāśikā on hṛdaya before a direct suffix (6.3.50), ṭi and vowel loss
(6.4.144,148), and initial over penultimate vṛddhi (7.2.116–117)
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
-/

namespace Panini.Whole.WorthyUse

open Batch Certified Fitness
open B092 (Case Suffix)

inductive Key where
  | simple (word : String)
  | furrow (first : String)
  | plough (first : String)
  deriving DecidableEq

def Key.parts : Key → String × Option String
  | .simple w => (w,none)
  | .furrow p => (p ++ "sītā",some "sītā")
  | .plough p => (p ++ "hala",some "hala")

structure Source where
  key : Key
  known : Option Case := none
  use : Use := .designation
  register : B093.Register := .ordinary

def Source.atCase (x : Source) (c : Case) : Base :=
  ⟨x.key.parts.1,c,x.use,x.register,x.key.parts.2⟩

def Source.compatible (x : Source) (c : Case) : Bool :=
  (x.known.isNone || x.known == some c) && match x.key with
    | .simple _ => true
    | .furrow p | .plough p => p != ""

def Fits (x : Source) (c : Case) : Prop :=
  (x.known = none ∨ x.known = some c) ∧ x.key ≠ .furrow "" ∧ x.key ≠ .plough ""

theorem fits_iff (x : Source) (c : Case) : x.compatible c ↔ Fits x c := by
  cases h : x.key <;> simp [Source.compatible,Fits,h]

structure Transfer where
  debtor : Nat
  creditor : Nat
  giver : Nat
  recipient : Nat
  milking : Bool
  untilRepaid : Bool
  deriving DecidableEq

def Transfer.onBase (t : Transfer) (b : Base) : Pledge :=
  ⟨b,t.debtor,t.creditor,t.giver,t.recipient,t.milking,t.untilRepaid⟩

inductive Meaning where
  | situation (event : Activity) (target : Case := .citation)
  | security (payment : Transfer)
  | relation (sense : Relation) (lexical : Reading := .ordinary) (denotes : Target := .other)
  | means (sense : B092.By)
  | effect (sense : Effect)
  deriving DecidableEq

/-- This proposal may fail. A failed proposal for an unsupported reading
cannot be rescued by a bare yat from the heading. -/
def sourceCase : Meaning → Case
  | .situation (.imprint ..) _ | .situation (.gather ..) _ => .nom
  | .situation .. => .acc
  | .security .. => .citation
  | .relation .follows .. => .abl
  | .relation .dear .. | .relation .bindsAnotherHeart .. | .effect .. => .gen
  | .relation .. | .means .. => .ins

inductive Award where
  | marked (a : Suffix)
  | fixed (f : Fixed)
  deriving DecidableEq

/-- The relation is over an arbitrary source case, before case
reconstruction. In particular, the locative target of a footprint
is a separate argument from the nominative source. -/
def Ground (b : Base) : Meaning → Award → Prop
  | .situation s t, .marked a =>
    let q : Early := ⟨⟨b,s,t⟩,a⟩
    foodSpec q ∨ controlSpec q ∨ footprintSpec q ∨ rootsSpec q
  | .security t, .fixed f => pledgedSpec ⟨t.onBase b,f⟩
  | .relation s l t, .marked a =>
    let q : Designation := ⟨⟨b,s,l,t⟩,a⟩
    householdSpec q ∨ adheresSpec q ∨ willSpec q ∨ bornSpec q ∨ dearSpec q ∨ captivatesSpec q
  | .means s, .marked a => eightSpec ⟨(b,some s),a⟩
  | .effect s, .marked a => tasksSpec ⟨(b,s),a⟩
  | _,_ => False

/-- Try at most two technical suffixes. A grammatical relation alone
never licenses a suffix. The fixed designation is handled separately. -/
def pool : Meaning → List Suffix
  | .situation .. => [.Na,.yat]
  | .relation .produced .. => [.aN,.yat]
  | .relation .. => [.nya,.yat]
  | .security .. => []
  | _ => [.yat]

def test (b : Base) (a : Suffix) : Meaning → Bool
  | .situation s t =>
    let q : Early := ⟨⟨b,s,t⟩,a⟩
    run food q || run control q || run footprint q || run roots q
  | .relation s l t =>
    let q : Designation := ⟨⟨b,s,l,t⟩,a⟩
    run household q || run adheres q || run will q || run born q ||
      run dear q || run captivates q
  | .means s => run eight ⟨(b,some s),a⟩
  | .effect s => run tasks ⟨(b,s),a⟩
  | .security .. => false

theorem test_iff (b : Base) (a : Suffix) (m : Meaning) :
    test b a m ↔ Ground b m (.marked a) := by
  cases m <;> simp only [test,Ground,Bool.or_eq_true,exactFood.iff_spec,
    exactControl.iff_spec,exactFootprint.iff_spec,exactRoots.iff_spec,exactHearth.iff_spec,
    exactFollows.iff_spec,exactWill.iff_spec,exactSon.iff_spec,exactDear.iff_spec,
    exactMantra.iff_spec,exactEight.iff_spec,exactTasks.iff_spec,or_assoc,Bool.false_eq_true]

def Prepared (w : String) : Award → Prop
  | .marked .yat => True
  | .marked .Na => w = "anna"
  | .marked .nya => w = "gṛhapati"
  | .marked .aN => w = "uras"
  | .fixed _ => True
  | _ => False

def Candidate (m : Meaning) : Award → Prop
  | .marked a => a ∈ pool m
  | .fixed _ => True

/-- Recover the previously unknown case and prove that neither the
finite affix search nor the restricted spelling pass loses any grant. -/
theorem constraints (b : Base) (m : Meaning) (a : Award) (h : Ground b m a) :
    b.role = sourceCase m ∧ Candidate m a ∧ Prepared b.word a := by
  cases m with
  | situation s t =>
    cases a with
    | fixed => contradiction
    | marked a =>
      simp only [Ground,foodSpec,controlSpec,footprintSpec,rootsSpec] at h
      rcases h with ⟨hw,hc,rfl,rfl⟩ | ⟨_,hc,⟨_,_,rfl,_⟩,rfl⟩ |
        ⟨_,hc,_,rfl,rfl⟩ | ⟨_,hc,_,rfl,rfl⟩ <;>
        refine ⟨hc,by simp [Candidate,pool],?_⟩ <;> first | trivial | assumption
  | security t =>
    cases a with
    | marked => contradiction
    | fixed => exact ⟨h.1.2,trivial,trivial⟩
  | relation s l t =>
    cases a with
    | fixed => contradiction
    | marked a =>
      simp only [Ground,householdSpec,adheresSpec,willSpec,bornSpec,dearSpec,
        captivatesSpec,Named] at h
      rcases h with ⟨⟨_,hc⟩,rfl,hw,_,rfl⟩ | ⟨⟨_,hc⟩,rfl,_,rfl⟩ |
        ⟨⟨_,hc⟩,rfl,_,_,rfl⟩ | ⟨⟨_,hc⟩,rfl,hw,_,rfl | rfl⟩ |
        ⟨⟨_,hc⟩,rfl,_,_,rfl⟩ | ⟨⟨_,hc⟩,rfl,_,_,rfl⟩ <;>
        refine ⟨hc,by simp [Candidate,pool],?_⟩ <;> first | trivial | assumption
  | means s =>
    cases a with
    | fixed => contradiction
    | marked a =>
      simp only [Ground,eightSpec,Named] at h
      obtain ⟨⟨_,hc⟩,_,rfl⟩ := h
      exact ⟨hc,by simp [Candidate,pool],trivial⟩
  | effect s =>
    cases a with
    | fixed => contradiction
    | marked a =>
      simp only [Ground,tasksSpec,Named] at h
      obtain ⟨⟨_,hc⟩,_,rfl⟩ := h
      exact ⟨hc,by simp [Candidate,pool],trivial⟩

def fixedAwards (b : Base) : Meaning → List Fixed
  | .security t => pledged (t.onBase b)
  | _ => []

def offers (b : Base) (m : Meaning) :=
  ((pool m).filter fun a => test b a m).map Award.marked ++
    (fixedAwards b m).map Award.fixed

theorem offers_iff (b : Base) (m : Meaning) (a : Award) :
    a ∈ offers b m ↔ Ground b m a := by
  cases a with
  | marked a =>
    simp only [offers,List.mem_append,List.mem_map,List.mem_filter,test_iff,
      Award.marked.injEq,reduceCtorEq,and_false]
    constructor
    · rintro (⟨_,⟨_,h⟩,rfl⟩ | ⟨_,bad⟩)
      · exact h
      · exact bad.elim
    · intro h
      exact Or.inl ⟨a,⟨(constraints b m _ h).2.1,h⟩,rfl⟩
  | fixed f =>
    have p (x : Pledge) : f ∈ pledged x ↔ pledgedSpec ⟨x,f⟩ :=
      (run_iff pledged ⟨x,f⟩).symm.trans (exactPledge.iff_spec _)
    cases m <;> simp [offers,fixedAwards,Ground,p]

structure Request where
  src : Source
  meaning : Meaning

abbrev Draft := String × Award

def propose (q : Request) : List (Case × Draft) :=
  let c := sourceCase q.meaning
  give (q.src.compatible c) ((offers (q.src.atCase c) q.meaning).map
    fun a => (c,q.src.key.parts.1,a))

def Supports (q : Request) (c : Case) (d : Draft) :=
  Fits q.src c ∧ Ground (q.src.atCase c) q.meaning d.2 ∧ d.1 = q.src.key.parts.1

def Eligible (q : Request) :=
  ∃ c a, Fits q.src c ∧ Ground (q.src.atCase c) q.meaning a

theorem propose_iff (q : Request) (c : Case) (d : Draft) :
    (c,d) ∈ propose q ↔ Supports q c d := by
  rcases d with ⟨w,a⟩
  simp only [propose,give_iff,fits_iff,List.mem_map,offers_iff,Prod.mk.injEq,Supports]
  constructor
  · rintro ⟨h,_,g,rfl,rfl,rfl⟩
    exact ⟨h,g,rfl⟩
  · rintro ⟨h,g,rfl⟩
    have e : c = sourceCase q.meaning := (constraints _ _ _ g).1
    subst c
    exact ⟨h,a,g,rfl,rfl,rfl⟩

def choose : Pass Request Case Draft where
  accepts := Eligible
  allows := Supports
  run := propose
  checked := propose_iff
  progress := by
    intro q
    constructor
    · rintro ⟨c,a,h,g⟩
      exact ⟨c,(_,a),h,g,rfl⟩
    · rintro ⟨c,d,h,g,_⟩
      exact ⟨c,d.2,h,g⟩

/-! ## The stem after the award

We take bha at the y- or vowel-initial taddhita junctions here.
The IAST/SLP1 adapter only needs this lexical stock. A supplied
compound prefix is opaque and copied unchanged. No claim of a
general transliterator, independent marker calculation, or general
sandhi is made. nāv is the local pre-y allomorph used in B092.
-/

inductive Edit where
  | heart | nasal | boat | edge | raised | stipulated
  deriving DecidableEq

inductive Stem where
  | ordinary (a : Suffix) (spelling : String)
  | fixed (f : Fixed)
  deriving DecidableEq

def Stem.text : Stem → String
  | .ordinary _ w => w
  | .fixed f => f.stem

abbrev Product := Edit × Stem

def heartTest (w : String) :=
  WordJoins.form "hṛdaya" WordJoins.heart "hṛd" false
    ⟨{left := w,site := .affix "yat"},"hṛd"⟩

theorem heart_iff (w : String) : heartTest w ↔ w = "hṛdaya" := by
  rw [heartTest,WordJoins.exactHeart.iff_spec]
  simp [WordJoins.Heart,WordJoins.Takes]

def pathSite : StemEndings.Junction :=
  ⟨true,"paTi".toList,'n',{exposed := ['y','a']},"paT".toList⟩

theorem pathCut : StemEndings.nasalCut pathSite := by
  rw [StemEndings.exactNasalCut.iff_spec]
  exact ⟨rfl,rfl,rfl,'i',['n'],rfl,by decide,by simp; decide⟩

def letter : Char → Char
  | 'ā' => 'A' | 'ī' => 'I' | 'ū' => 'U' | 'ṛ' => 'f' | 'ṣ' => 'z' | 'ś' => 'S'
  | c => c

def sounds : List Char → List Char
  | [] => []
  | 'd' :: 'h' :: xs => 'D' :: sounds xs
  | 't' :: 'h' :: xs => 'T' :: sounds xs
  | 'c' :: 'h' :: xs => 'C' :: sounds xs
  | c :: xs => letter c :: sounds xs

def aiSite (p : List Char) (c : Char) (suffix : List Char) : StemEndings.Junction :=
  let before := sounds p
  ⟨true,before,letter c,{exposed := suffix},before⟩

def clipped (w : String) (suffix : List Char) :=
  match w.toList.reverse with
  | [] => w
  | c :: cs => if StemEndings.elideAI (aiSite cs.reverse c suffix)
      then String.mk cs.reverse else w

def edgeText (w : String) :=
  match w.toList.reverse with
  | [] => w
  | c :: cs => if letter c ∈ ['a','A','i','I'] then String.mk cs.reverse else w

theorem clipped_eq (w : String) (suffix : List Char) : clipped w suffix = edgeText w := by
  cases e : w.toList.reverse <;>
    simp [clipped,edgeText,e,StemEndings.exactAI.iff_spec,aiSite]

def yat (w : String) : Product :=
  if heartTest w then (.heart,.ordinary .yat ("hṛd" ++ "ya"))
  else if w == "pathin" && StemEndings.nasalCut pathSite then
    (.nasal,.ordinary .yat ("path" ++ "ya"))
  else if w = "nau" then (.boat,.ordinary .yat (B092.beforeYat w ++ "ya"))
  else (.edge,.ordinary .yat (clipped w ['y','a'] ++ "ya"))

def yatTarget (w : String) : Product :=
  if w = "hṛdaya" then (.heart,.ordinary .yat "hṛdya")
  else if w = "pathin" then (.nasal,.ordinary .yat "pathya")
  else if w = "nau" then (.boat,.ordinary .yat "nāvya")
  else (.edge,.ordinary .yat (edgeText w ++ "ya"))

theorem yat_eq (w : String) : yat w = yatTarget w := by
  by_cases h : w = "nau"
  · subst w
    decide
  · simp [yat,yatTarget,heart_iff,pathCut,h,clipped_eq]

/-- After final vowel loss, the three possible hosts of an effective
ñit or ṇit affix are ann, gṛhapat and uras. The probe must reconstruct
the actual host before it can supply the output. -/
inductive Shape where
  | food | fire | son
  deriving DecidableEq

def Shape.key : Shape → String
  | .food => "anna" | .fire => "gṛhapati" | .son => "uras"

def Shape.parts : Shape → List Char × Char × List Char
  | .food => ([],'a',"nn".toList)
  | .fire => (['g'],'f',"hapat".toList)
  | .son => ([],'u',"ras".toList)

/-- Only ṇa, aṇ, ñya and yat occur as ordinary suffixes here. Other
B092 labels fall outside the adapter and have no grade marker here. -/
def follower : Suffix → VerbAlternation.Suffix
  | .Na | .aN => {cls := .taddhita,text := ['a'],marks := [.nn]}
  | .nya => {cls := .taddhita,text := ['y','a'],marks := [.ny]}
  | _ => {cls := .taddhita,text := ['y','a']}

def site (k : Shape) (a : Suffix) : VerbAlternation.Site :=
  let (l,v,r) := k.parts
  ⟨l,v,r,follower a,l ++ VerbAlternation.vrddhi v ++ r,false,false⟩

def agrees (w : String) (k : Shape) (a : Suffix) : Bool :=
  let q := site k a
  w == k.key && sounds (clipped w q.a.text).toList == q.left ++ q.trial :: q.right &&
    VerbAlternation.initialRun q

theorem initial_iff (k : Shape) (a : Suffix) :
    VerbAlternation.initialRun (site k a) ↔ a = .Na ∨ a = .nya ∨ a = .aN := by
  have testSite : VerbAlternation.firstRun (site k a) true := by
    cases k <;> cases a <;> decide
  obtain ⟨cls,_,first⟩ := (VerbAlternation.first_iff _ _).mp testSite
  rw [VerbAlternation.exactInitial.iff_spec,VerbAlternation.Initial]
  simp only [cls,first,true_and,and_true,← VerbAlternation.marked_iff]
  change VerbAlternation.marked (follower a) = true ↔ _
  cases a <;> decide

theorem agrees_iff (w : String) (k : Shape) (a : Suffix) :
    agrees w k a ↔ w = k.key ∧ (a = .Na ∨ a = .nya ∨ a = .aN) := by
  have e : sounds (clipped k.key (site k a).a.text).toList =
      (site k a).left ++ (site k a).trial :: (site k a).right := by
    rw [clipped_eq]
    cases k <;> rfl
  simp only [agrees,Bool.and_eq_true,beq_iff_eq,initial_iff]
  by_cases h : w = k.key <;> simp only [h,e,true_and,false_and]

def printStrong (k : Shape) (a : Suffix) :=
  let q := site k a
  String.join ((q.out ++ q.a.text).map fun c =>
    if c = 'O' then "au" else if c = 'A' then "ā" else String.singleton c)

def strong (w : String) (k : Shape) (a : Suffix) : List Product :=
  give (agrees w k a) [(.raised,.ordinary a (printStrong k a))]

def spell : Draft → List Product
  | (w,.marked .yat) => [yat w]
  | (w,.marked .Na) => strong w .food .Na
  | (w,.marked .nya) => strong w .fire .nya
  | (w,.marked .aN) => strong w .son .aN
  | (_,.fixed f) => [(.stipulated,.fixed f)]
  | _ => []

def Renders : Draft → Product → Prop
  | (w,.marked .yat), p => p = yatTarget w
  | (w,.marked .Na), p => w = "anna" ∧ p = (.raised,.ordinary .Na "ānna")
  | (w,.marked .nya), p => w = "gṛhapati" ∧ p = (.raised,.ordinary .nya "gārhapatya")
  | (w,.marked .aN), p => w = "uras" ∧ p = (.raised,.ordinary .aN "aurasa")
  | (_,.fixed f), p => p = (.stipulated,.fixed f)
  | _,_ => False

theorem spell_iff (d : Draft) (p : Product) : p ∈ spell d ↔ Renders d p := by
  have f : printStrong .food .Na = "ānna" := by decide
  have g : printStrong .fire .nya = "gārhapatya" := by decide
  have u : printStrong .son .aN = "aurasa" := by decide
  rcases d with ⟨w,a | f'⟩
  · cases a <;> simp [spell,Renders,yat_eq,strong,give_iff,agrees_iff,Shape.key,f,g,u]
  · simp [spell,Renders]

def finish : Pass Draft Edit Stem where
  accepts d := Prepared d.1 d.2
  allows d e s := Renders d (e,s)
  run := spell
  checked d e s := spell_iff d (e,s)
  progress := by
    rintro ⟨w,a | f⟩
    · cases a <;> simp [Prepared,Renders]
      exact ⟨(yatTarget w).1,(yatTarget w).2,rfl⟩
    · simp [Prepared,Renders]

theorem handoff : choose.Feeds finish := by
  rintro q c ⟨w,a⟩ ⟨_,h,hw⟩
  change w = q.src.key.parts.1 at hw
  subst w
  exact (constraints _ _ _ h).2.2

def grammar := choose.chain finish handoff

abbrev History := Case × Draft × Edit

def Derives (q : Request) (h : History) (s : Stem) :=
  Fits q.src h.1 ∧ Ground (q.src.atCase h.1) q.meaning h.2.1.2 ∧
    h.2.1.1 = q.src.key.parts.1 ∧ Renders h.2.1 (h.2.2,s)

-- connects: Panini.Certified.Fitness | Panini.Certified.WordJoins | history_iff | Either genitive heart reading reaches hṛd through the direct yat site, with the support reconstructed.
-- connects: Panini.Certified.Fitness | Panini.Certified.StemEndings | history_iff | Recover the ablative pathin route through ṭi loss and the vowel-final hosts through the bha operation.
-- connects: Panini.Certified.Fitness | Panini.Certified.VerbAlternation | history_iff | The surviving technical suffix and reconstructed aṅga govern first-vowel strengthening.
theorem history_iff (q : Request) (h : History) (s : Stem) :
    (h,s) ∈ grammar.run q ↔ Derives q h s := by
  rw [grammar.checked]
  change Supports q h.1 h.2.1 ∧ Renders h.2.1 (h.2.2,s) ↔ _
  simp only [Supports,Derives,and_assoc]

theorem complete (q : Request) (s : Stem) :
    s ∈ grammar.outputs q ↔ ∃ h, Derives q h s := by
  rw [grammar.realizes]
  simp only [← history_iff,grammar.checked]

theorem productive (q : Request) : Eligible q ↔ grammar.run q ≠ [] :=
  grammar.productive q

theorem continues {q : Request} {c : Case} {d : Draft} (p : (c,d) ∈ propose q) :
    ∃ e s, ((c,d,e),s) ∈ grammar.run q :=
  choose.continues finish handoff p

/-! ## Work bound

There is a single inferred case and at most two trials for each
interpretation. The second pass has at most one result on each trial.
All string scans are structurally recursive. Neither pass restarts on
its own output. -/

private theorem offers_bound (b : Base) (m : Meaning) : (offers b m).length ≤ 2 := by
  have h : (pool m).length + (fixedAwards b m).length ≤ 2 := by
    cases m with
    | security t =>
      simp only [pool,fixedAwards,pledged,give]
      split <;> simp
    | relation r l t => cases r <;> simp [pool,fixedAwards]
    | _ => simp [pool,fixedAwards]
  simp only [offers,List.length_append,List.length_map]
  exact Nat.le_trans (Nat.add_le_add_right (List.length_filter_le ..) _) h

private theorem spell_bound (d : Draft) : (spell d).length ≤ 1 := by
  rcases d with ⟨w,a | f⟩
  · cases a <;> simp [spell,strong,give] <;> split <;> simp
  · simp [spell]

theorem bounded (q : Request) : (grammar.outputs q).length ≤ 2 := by
  have h : (choose.outputs q).length ≤ 2 := by
    rw [Pass.outputs,List.length_map]
    change (propose q).length ≤ 2
    simp only [propose,give]
    split
    · rw [List.length_map]
      exact offers_bound _ _
    · decide
  have k (xs : List Draft) : (xs.flatMap finish.outputs).length ≤ xs.length := by
    induction xs with
    | nil => simp
    | cons d ds ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_comm]
      refine Nat.add_le_add ih ?_
      rw [Pass.outputs,List.length_map]
      exact spell_bound d
  rw [grammar,Pass.outputs_chain]
  exact Nat.le_trans (k _) h

/-! ## Ambiguity and the frontier with Worthy

Take any finite list of interpretations of the same lexical material.
The observer may supply only a spelling, with neither source case nor
technical suffix. Search preserves the interpretations rather than
arbitrarily selecting one. Each occurrence in the list is tested once.
The locative alternative consumes Worthy's finished stem, so all its
own stronger grants and exclusions remain in force. -/

inductive View where
  | use (m : Meaning)
  | capacity (sense : FitnessSense) (inventory : List FitnessSense := [.skilled,.suitable])
  deriving DecidableEq

def View.role : View → Case
  | .use m => sourceCase m
  | .capacity .. => .loc

def visible : Worthy.Stem → String
  | .khanj w => w
  | .marked f => f.stem

def trials (x : Source) : View → List String
  | .use m => (grammar.outputs ⟨x,m⟩).map Stem.text
  | .capacity s i =>
    give (x.compatible .loc) ((Worthy.derive (.fitness ⟨x.atCase .loc,s,i⟩)).map visible)

def ReadingOf (x : Source) (w : String) (c : Case) : View → Prop
  | .use m => ∃ a e s, Fits x c ∧ Ground (x.atCase c) m a ∧
      Renders (x.key.parts.1,a) (e,s) ∧ s.text = w
  | .capacity s i =>
    c = .loc ∧ Fits x c ∧ ∃ p : Worthy.Proposal,
      Worthy.Supports (.fitness ⟨x.atCase c,s,i⟩) p ∧
        ∃ e t, Worthy.Realizes p.2 (e,t) ∧ visible t = w

theorem trials_iff (x : Source) (w : String) (c : Case) (v : View) :
    w ∈ trials x v ∧ v.role = c ↔ ReadingOf x w c v := by
  cases v with
  | use m =>
    simp only [trials,List.mem_map,complete,ReadingOf,View.role]
    constructor
    · rintro ⟨⟨s,⟨⟨k,⟨word,a⟩,e⟩,h⟩,rfl⟩,rfl⟩
      change Fits x k ∧ Ground (x.atCase k) m a ∧ word = x.key.parts.1 ∧
        Renders (word,a) (e,s) at h
      obtain ⟨ok,g,rfl,f⟩ := h
      have eq : k = sourceCase m := (constraints _ _ _ g).1
      subst k
      exact ⟨a,e,s,ok,g,f,rfl⟩
    · rintro ⟨a,e,s,h,g,f,rfl⟩
      have eq : c = sourceCase m := (constraints _ _ _ g).1
      exact ⟨⟨s,⟨(c,(x.key.parts.1,a),e),h,g,rfl,f⟩,rfl⟩,eq.symm⟩
  | capacity s i =>
    simp only [trials,give_iff,fits_iff,List.mem_map,Worthy.complete,View.role,ReadingOf]
    constructor
    · rintro ⟨⟨h,t,⟨p,g,e,f⟩,rfl⟩,rfl⟩
      exact ⟨rfl,h,p,g,e,t,f,rfl⟩
    · rintro ⟨rfl,h,p,g,e,t,f,rfl⟩
      exact ⟨⟨h,t,⟨p,g,e,f⟩,rfl⟩,rfl⟩

def recover (x : Source) (vs : List View) (w : String) :=
  (vs.filter fun v => (trials x v).contains w).map fun v => (v.role,v)

-- connects: Panini.Whole.Worthy | Panini.Certified.Fitness | recover_iff | Recover exactly the licensed case and meaning for an observed derivative, including the locative competitor on pathin.
theorem recover_iff (x : Source) (vs : List View) (w : String) (c : Case) (v : View) :
    (c,v) ∈ recover x vs w ↔ v ∈ vs ∧ ReadingOf x w c v := by
  simp only [recover,List.mem_map,List.mem_filter,List.contains_iff_mem,Prod.mk.injEq,
    ← trials_iff]
  constructor
  · rintro ⟨_,⟨h,k⟩,rfl,rfl⟩
    exact ⟨h,k,rfl⟩
  · rintro ⟨h,k,rfl⟩
    exact ⟨v,⟨h,k⟩,rfl,rfl⟩

theorem recovery_bound (x : Source) (vs : List View) (w : String) :
    (recover x vs w).length ≤ vs.length := by
  rw [recover,List.length_map]
  exact List.length_filter_le ..

/-! ## Controls -/

def simple (w : String) : Source := {key := .simple w}

def stems (w : String) (m : Meaning) :=
  grammar.outputs ⟨simple w,m⟩

def loan : Transfer := ⟨3,11,3,11,true,true⟩
def cowName : Fixed := ⟨"ṣuk",.ya,"dhenuṣyā",.finalHigh⟩

example : stems "anna" (.situation .acquires) = [.ordinary .Na "ānna"] := by decide
example : stems "anna" (.situation (.obeys 3 11)) = [] := by decide
example : stems "vaśa" (.situation (.obeys 3 11)) = [.ordinary .yat "vaśya"] := by decide
example : stems "vaśa" (.situation (.obeys 3 3)) = [] := by decide

example : stems "pada" (.situation (.imprint true true) .loc) =
    [.ordinary .yat "padya"] := by decide
example : stems "pada" (.situation (.imprint true true) .nom) = [] := by decide
example : stems "dhenu" (.security loan) = [.fixed cowName] := by decide
example : stems "dhenu" (.security {loan with recipient := 9}) = [] := by decide
example : stems "dhenu" (.security {loan with untilRepaid := false}) = [] := by decide
example : grammar.outputs ⟨{simple "dhenu" with use := .description},.security loan⟩ =
    [] := by decide

example : stems "gṛhapati" (.relation .associated .ordinary .householdFire) =
    [.ordinary .nya "gārhapatya"] := by decide
example : stems "gṛhapati" (.relation .associated .ordinary .offeringFire) = [] := by decide
example : stems "chandas" (.relation .produced .will) = [.ordinary .yat "chandasya"] := by decide
example : stems "chandas" (.relation .produced) = [] := by decide

def son : Meaning := .relation .produced .ordinary .son
example : stems "uras" son = [.ordinary .aN "aurasa",.ordinary .yat "urasya"] := by decide
example : stems "uras" (.relation .produced .ordinary .other) = [] := by decide
example : agrees "uras" .son .yat = false := by decide

/-- The penultimate site of the very same aṅga would pass 7.2.116.
The taddhita priority excludes that proposal. -/
def competing : VerbAlternation.Site :=
  ⟨"ur".toList,'a',['s'],follower .aN,"urAs".toList,false,false⟩

example : VerbAlternation.penultRun competing ∧ ¬ VerbAlternation.preferred competing ∧
    VerbAlternation.preferred (site .son .aN) := by decide

def harvest : View := .use (.situation (.gather true false) .gen)
def cost : View := .use (.means .subordinated)
def value : View := .use (.means .equalValue)
def rootsViews := [harvest,cost,value,.use (.situation (.gather true true) .gen)]

example : recover (simple "mūla") rootsViews "mūlya" =
    [(.nom,harvest),(.ins,cost),(.ins,value)] := by decide
example : recover {simple "mūla" with known := some .ins} rootsViews "mūlya" =
    [(.ins,cost),(.ins,value)] := by decide

def attainment : View := .use (.means .attainable)
def adherence : View := .use (.relation .follows)
example : recover (simple "dharma") [attainment,adherence] "dharmya" =
    [(.ins,attainment),(.abl,adherence)] := by decide

def pleasing : View := .use (.relation .dear)
def charm : View := .use (.relation .bindsAnotherHeart .ordinary .vedicMantra)
def heartViews := [pleasing,charm,.use (.relation .dear .ordinary .son),
  .use (.relation .bindsAnotherHeart)]
example : recover (simple "hṛdaya") heartViews "hṛdya" =
    [(.gen,pleasing),(.gen,charm)] := by decide
example : recover (simple "hṛdaya") heartViews "hṛdayya" = [] := by decide

def guidance : View := .use (.relation .follows .prescribedPath)
def provisionsView : View := .capacity .suitable
def paths := [guidance,adherence,provisionsView]
example : recover (simple "pathin") paths "pathya" = [(.abl,guidance)] := by decide
example : recover (simple "pathin") paths "pātheya" = [(.loc,provisionsView)] := by decide
example : recover {simple "pathin" with known := some .loc} paths "pathya" = [] := by decide

example : grammar.outputs ⟨{key := .furrow "dvi"},.means .joined⟩ =
    [.ordinary .yat "dvisītya"] := by decide
example : grammar.outputs ⟨{key := .plough "tri"},.effect .ploughingMeans⟩ =
    [.ordinary .yat "trihalya"] := by decide
example : grammar.outputs ⟨{key := .plough "tri"},.effect .chatter⟩ = [] := by decide
example : stems "trihala" (.effect .ploughingMeans) = [] := by decide

end Panini.Whole.WorthyUse
