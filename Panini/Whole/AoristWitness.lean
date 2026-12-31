import Panini.Derivation.AoristOverrides
import Panini.Whole.StudyStem
import Panini.Certified.AugmentChoices
import Panini.Certified.FinalConsonants

/-!
# Two sources of i in the middle aorist

The test is ordinary unprefixed kartari, a licensed third-person middle
and an unmodified numerical controller. Five lexical entries of 3.1.61
share the regular seṭ analysis before sic. Budh has a different junction
and is excluded. We take the same disambiguated entries, ciṇ grades and
augment environment as AoristOverrides (in particular jan 'arise', short
a by 7.3.35). No māṅ, Vedic alternatives, other senses, accent, external
sandhi or inference of voice, root or tense from a string.

In AoristOverrides.sicBody the five singular tails are supplied. Here the
same choice of cli substitute controls whether i is ciṇ with ta-luk or
iṭ before an overt sic. The latter feeds the middle ending and contact
functions of StudyStem with a *new* left edge. We retain the identity
of iṭ at the deletion test. Counting two or more removes the ciṇ branch
and places a vowel between ṣ and the dental.

Kāśikā, Puṣpā edition, 3.1.61, examples after the six root glosses.
The first two pairs are adīpi, adīpiṣṭa and ajani, ajaniṣṭa.
The fourth through sixth are apūri, apūriṣṭa, atāyi, atāyiṣṭa and
apyāyi, apyāyiṣṭa. These singulars agree with padAndJan. Dual
ajaniṣātām and plural ajaniṣata below are predictions for this model.
The near miss ajanita treats the augment as if it ended the aṅga.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
* 7.3.35, initial ajani example https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
* 6.4.71,104 https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
* 7.2.35 https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
* 7.1.5 https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
* 8.2.27, aṅgād iti kim and 28, īṭi iti kim, both with alāviṣṭām
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
* 8.3.57–59 https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
* 8.4.41, tavargasya ṣakāreṇa https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
-/

namespace Panini.Whole.AoristWitness
open Batch Certified Grammar
open B018 (Vacana)
open B126 (Phone)
open B034 (Substitute)
open Derivation

inductive Entry where
  | dip | jan | pur | tay | pyay
  deriving DecidableEq

def Entry.stem : Entry → B034.Stem
  | .dip => .dip | .jan => .jan | .pur => .pur | .tay => .tay | .pyay => .pyay

def Entry.host : Entry → List Phone
  | .dip => [.p .d,.ii,.p .p]
  | .jan => [.p .j,.p .a,.p .n]
  | .pur => [.p .p,.uu,.p .r]
  | .tay => [.p .t,.aa,.p .y]
  | .pyay => [.p .p,.p .y,.aa,.p .y]

def Entry.iast : Entry → String
  | .dip => "dīp" | .jan => "jan" | .pur => "pūr" | .tay => "tāy" | .pyay => "pyāy"

/-- Index in the two earlier six-entry statements, skipping budh. -/
def Entry.index : Entry → Nat
  | .dip => 0 | .jan => 1 | .pur => 3 | .tay => 4 | .pyay => 5

structure Input where
  root : Entry
  count : Nat
  tense : B034.Lakara := .lung

def Domain (x : Input) := x.tense = .lung ∧ 0 < x.count

def ending : Vacana → B034.Ending
  | .eka => .ta | .dvi => .atam | .bahu => .jha

def signs (r : Entry) (l : B034.Lakara) (n : Vacana) :=
  (B034.derive r.stem .ordinary l (ending n)).map (·.infixSlot)

theorem priority (r : Entry) (l : B034.Lakara) (n : Vacana) :
    signs r l n = if l = .lung then
      (if n = .eka then [.cin,.sic] else [.sic]) else [] := by
  have h := congrArg (fun xs => xs.getD r.index []) (B034.optionalCin .ordinary (ending n))
  have row : B034.choices r.stem .ordinary (ending n) =
      (if n = .eka then [.cin,.sic] else [.sic]) := by
    cases r <;> cases n <;> exact h
  cases l with
  | lung =>
    simp [signs,B034.derive,B034.insertCli,B034.resolve,row,Function.comp_def]
  | _ => rfl

structure Frame where
  entry : Entry
  number : Vacana
  sign : Substitute
  deriving DecidableEq

def Admissible (f : Frame) := (f.sign = .cin ∧ f.number = .eka) ∨ f.sign = .sic

def Issues (x : Input) (n : Vacana) (f : Frame) :=
  x.tense = .lung ∧ Personal.CountFits x.count n ∧
  f.entry = x.root ∧ f.number = n ∧ Admissible f

def frames (x : Input) : List (Vacana × Frame) :=
  (Personal.number x.count).toList.flatMap fun n =>
    (signs x.root x.tense n).map fun a => (n,⟨x.root,n,a⟩)

-- connects: Panini.Whole.StudyStem | Panini.Batch.B034 | frames_iff | The counted middle row exposes the optional ciṇ site only in the singular.
theorem frames_iff (x : Input) (n : Vacana) (f : Frame) :
    (n,f) ∈ frames x ↔ Issues x n f := by
  have eligible (a : Substitute) : a ∈ signs x.root x.tense n ↔
      x.tense = .lung ∧ ((a = .cin ∧ n = .eka) ∨ a = .sic) := by
    rw [priority]
    cases x.tense <;> cases n <;> simp
  simp only [frames,List.mem_flatMap,Option.mem_toList,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨m,hm,a,ha,rfl,rfl⟩
    obtain ⟨t,b⟩ := (eligible a).mp ha
    exact ⟨t,(StudyStem.number_iff ..).mp hm,rfl,rfl,b⟩
  · rcases f with ⟨r,m,a⟩
    rintro ⟨t,hn,hr,hf,ha⟩
    change r = x.root at hr
    change m = n at hf
    subst r m
    exact ⟨n,(StudyStem.number_iff ..).mpr hn,a,(eligible a).mpr ⟨t,ha⟩,rfl,rfl⟩

def start : Pass Input Vacana Frame where
  accepts := Domain
  allows := Issues
  run := frames
  checked := frames_iff
  progress := by
    intro x
    constructor
    · rintro ⟨ht,hc⟩
      obtain ⟨n,hn⟩ := (StudyStem.has_number _).mp hc
      exact ⟨n,⟨x.root,n,.sic⟩,ht,hn,rfl,rfl,.inr rfl⟩
    · rintro ⟨n,_,t,h,_⟩
      exact ⟨t,(StudyStem.has_number _).mpr ⟨n,h⟩⟩

/-! The two representations preserve short and long vowels. Keep iṭ
separate from the stem through the 8.2 deletion tests. -/

def oldPhone : Phone → B186.Phone
  | .p sym => .basic sym | .aa => .«ā» | .ii => .«ī» | .uu => .«ū» | .rr => .«ṝ»

def newPhone : B186.Phone → Phone
  | .basic sym => .p sym | .«ā» => .aa | .«ī» => .ii | .«ū» => .uu | .«ṝ» => .rr

def augment (r : Entry) : AugmentChoices.Query :=
  {root := String.mk (r.host.map PastContext.code), onset := 's', affix := .sic,
   category := if StudyStem.ardha then .ardha else .other, pada := .atma, out := ['i','s']}

def supply (r : Entry) : Option B186.Before :=
  if AugmentChoices.defaultRun (augment r) then some (.it (r.host.map oldPhone)) else none

-- connects: Panini.Whole.StudyStem | Panini.Certified.AugmentChoices | supply_eq | Apply the inherited ārdhadhātuka classification of sic to the seṭ site.
theorem supply_eq (r : Entry) : supply r = some (.it (r.host.map oldPhone)) := by
  have ok : AugmentChoices.defaultRun (augment r) = true := by
    apply (AugmentChoices.exactDefault.iff_spec _).mpr
    refine ⟨⟨rfl,by simp [augment,StudyStem.ardha_true],?_⟩,rfl⟩
    change AugmentChoices.Val 's'
    unfold AugmentChoices.Val
    decide
  rw [supply,if_pos ok]

def loss (b : B186.Before) (y : B186.Phone) (ys : B186.Form) :=
  let a := B186.After.suffix y ys
  let q : FinalConsonants.Proposal FinalConsonants.Sigmatic B186.Form :=
    ⟨⟨b,.sic,a⟩,b.sounds ++ a.sounds⟩
  FinalConsonants.test (FinalConsonants.dropS .short) q

/-- The distinction is invisible in the unsegmented sound stream.
The second input is a counterfactual resegmentation of i, with no claim
that this gives a second lexical analysis of any of the five roots. -/
theorem provenance (xs : B186.Form) (y : B186.Phone) (ys : B186.Form) :
    (B186.Before.it xs).sounds = (B186.Before.anga xs (.basic .i)).sounds ∧
    loss (.it xs) y ys = false ∧
    (loss (.anga xs (.basic .i)) y ys = true ↔ y.base ∈ decode .jh 14) := by
  refine ⟨rfl,Bool.eq_false_iff.mpr ?_,?_⟩
  · simp [loss,FinalConsonants.exactShort.iff_spec,FinalConsonants.lossSpec,
      FinalConsonants.environment]
  · have hi : Sound.i ∈ decode .a 2 := by decide
    simp [loss,FinalConsonants.exactShort.iff_spec,FinalConsonants.lossSpec,
      FinalConsonants.environment]
    exact ⟨fun ⟨_,_,_,_,h⟩ => h,fun h => ⟨xs,.i,⟨rfl,rfl⟩,hi,h⟩⟩

def survives (b : B186.Before) : List Phone → Bool
  | [] => false
  | p :: ps => !loss b (oldPhone p) (ps.map oldPhone)

-- connects: Panini.Certified.FinalConsonants | Panini.Whole.StudyStem | loss_iff | Only the hypothetical stem-final i before ta meets the short-vowel deletion condition.
theorem loss_iff (xs : B186.Form) (n : Vacana) :
    survives (.it xs) (StudyStem.after n) = true ∧
    (survives (.anga xs (.basic .i)) (StudyStem.after n) = false ↔ n = .eka) := by
  have a (y ys) := (provenance xs y ys).2.1
  have b (y ys) := (provenance xs y ys).2.2
  cases n <;> simp [survives,StudyStem.after,a,b] <;> decide

theorem before_s (xs : List Phone) :
    (B186.Before.it (xs.map oldPhone)).sounds.map newPhone = xs ++ [.p .i] := by
  have id' (p : Phone) : newPhone (oldPhone p) = p := by cases p <;> rfl
  simp only [B186.Before.sounds,List.map_append,List.map_map,
    show newPhone ∘ oldPhone = id from funext id',List.map_id]
  rfl

-- connects: Panini.Whole.StudyStem | Panini.Certified.Consonants | contact | The new iṭ supplies the ṣ trigger. Only the singular places t directly after the resulting ṣ.
theorem contact (ps : List Phone) (n : Vacana) :
    StudyStem.soundEnd (StudyStem.sibilant (ps ++ [.p .i]) (StudyStem.after n))
      (StudyStem.after n) = StudyStem.finalPhones n := by
  have sharp : StudyStem.sibilant (ps ++ [.p .i]) (StudyStem.after n) = .«ṣ» := by
    apply (StudyStem.sharp_iff ..).mpr
    exact .inl ⟨.simple (.p .i),(ps.map Retroflexion.Letter.simple).reverse,
      by simp,⟨.i,.head _,rfl⟩⟩
  have stop : Consonants.runRetro ⟨.t,.«ṣ»,true,.internal,false,.«ṭ»⟩ = true := by
    apply (Consonants.exactRetroflex.iff_spec _).mpr
    refine ⟨by decide,.head _,?_,by unfold Consonants.matchesRow; decide⟩
    simp [Consonants.veto42,Consonants.veto43]
  rw [sharp]
  cases n <;> simp only [StudyStem.after,StudyStem.soundEnd,stop,if_true] <;> rfl

def sigmatic (r : Entry) (n : Vacana) : Option String := do
  let b ← supply r
  let ps := b.sounds.map newPhone
  let ts ← StudyStem.tail ps n
  guard (survives b ts)
  let cs := ps ++ StudyStem.soundEnd (StudyStem.sibilant ps ts) ts
  AoristOverrides.finish .ordinary "" (String.mk (cs.map PastContext.code))

def cin (r : Entry) : List String :=
  (AoristOverrides.cinTa (AoristOverrides.cinGrades r.stem)).filterMap
    (AoristOverrides.finish .ordinary "")

def shortWord (r : Entry) := "a" ++ r.iast ++ "i"
def longWord (r : Entry) (n : Vacana) := shortWord r ++ StudyStem.endingText n

-- connects: Panini.Derivation.AoristOverrides | Panini.Whole.StudyStem | sigmatic_eq | Supply a computed seṭ body with its actual middle contact to the earlier aṭ and IAST operation.
theorem sigmatic_eq (r : Entry) (n : Vacana) : sigmatic r n = some (longWord r n) := by
  simp only [sigmatic,supply_eq,Option.bind_some,before_s,StudyStem.tail_eq,
    (loss_iff _ n).1,contact]
  cases r <;> cases n <;> rfl

theorem cin_eq (r : Entry) : cin r = [shortWord r] := by
  rw [cin,AoristOverrides.cinTa_eq]
  cases r <;> rfl

inductive Origin where
  | cinVowel | itAugment
  deriving DecidableEq

def close (f : Frame) : List (Origin × String) :=
  match f.sign with
  | .cin => if f.number = .eka then (cin f.entry).map (Origin.cinVowel,·) else []
  | .sic => (sigmatic f.entry f.number).toList.map (Origin.itAugment,·)
  | _ => []

def Spells (f : Frame) (o : Origin) (w : String) :=
  (f.sign = .cin ∧ f.number = .eka ∧ o = .cinVowel ∧ w = shortWord f.entry) ∨
  (f.sign = .sic ∧ o = .itAugment ∧ w = longWord f.entry f.number)

theorem close_iff (f : Frame) (o : Origin) (w : String) : (o,w) ∈ close f ↔ Spells f o w := by
  rcases f with ⟨r,n,a⟩
  cases a <;> simp [close,Spells,cin_eq,sigmatic_eq]

def finish : Pass Frame Origin String where
  accepts := Admissible
  allows := Spells
  run := close
  checked := close_iff
  progress := by
    intro f
    constructor
    · rintro (⟨h,k⟩|h)
      · exact ⟨_,_,.inl ⟨h,k,rfl,rfl⟩⟩
      · exact ⟨_,_,.inr ⟨h,rfl,rfl⟩⟩
    · rintro ⟨_,_,⟨h,k,_⟩|⟨h,_⟩⟩
      · exact .inl ⟨h,k⟩
      · exact .inr h

theorem feeds : start.Feeds finish := fun _ _ _ h => h.2.2.2.2

def grammar := start.chain finish feeds

theorem trace_iff (x : Input) (n : Vacana) (f : Frame) (o : Origin) (w : String) :
    ((n,f,o),w) ∈ grammar.run x ↔ Issues x n f ∧ Spells f o w :=
  grammar.checked x (n,f,o) w

/-- The external word criterion has no frames or sound-change queries. -/
def Reading (x : Input) (w : String) :=
  x.tense = .lung ∧ ∃ n, Personal.CountFits x.count n ∧
    ((n = .eka ∧ w = shortWord x.root) ∨ w = longWord x.root n)

theorem output_iff (x : Input) (w : String) : w ∈ grammar.outputs x ↔ Reading x w := by
  rw [grammar.realizes]
  change (∃ p : Vacana × Frame × Origin, Issues x p.1 p.2.1 ∧ Spells p.2.1 p.2.2 w) ↔ _
  constructor
  · rintro ⟨⟨n,f,o⟩,⟨ht,hc,he,hn,_⟩,h⟩
    change f.entry = x.root at he
    change f.number = n at hn
    refine ⟨ht,n,hc,?_⟩
    change Spells f o w at h
    rw [Spells,he,hn] at h
    exact h.imp (fun a => ⟨a.2.1,a.2.2.2⟩) fun a => a.2.2
  · rintro ⟨ht,n,hc,⟨h,hw⟩|hw⟩
    · exact ⟨(n,⟨x.root,n,.cin⟩,.cinVowel),⟨ht,hc,rfl,rfl,.inl ⟨rfl,h⟩⟩,
        .inl ⟨rfl,h,rfl,hw⟩⟩
    · exact ⟨(n,⟨x.root,n,.sic⟩,.itAugment),⟨ht,hc,rfl,rfl,.inr rfl⟩,.inr ⟨rfl,rfl,hw⟩⟩

theorem progress (x : Input) : Domain x ↔ grammar.run x ≠ [] := grammar.productive x

theorem every_branch (x : Input) (n : Vacana) (f : Frame) (h : (n,f) ∈ frames x) :
    ∃ o w, ((n,f,o),w) ∈ grammar.run x := start.continues finish feeds h

/-- One count lookup, at most two sign choices and one finite contact
calculation per sign. Each chosen sign contributes exactly one word. -/
theorem rows (x : Input) :
    grammar.outputs x = if x.tense = .lung then
      match Personal.number x.count with
      | none => []
      | some n => (if n = .eka then [shortWord x.root] else []) ++ [longWord x.root n]
    else [] := by
  rw [grammar,Pass.outputs_chain]
  cases a : Personal.number x.count with
  | none => simp [Pass.outputs,start,frames,a]
  | some n =>
    by_cases t : x.tense = .lung
    · cases n <;> simp [Pass.outputs,start,frames,priority,a,t,finish,close,cin_eq,sigmatic_eq]
    · simp [Pass.outputs,start,frames,priority,a,t]

theorem bound (x : Input) : (grammar.run x).length ≤ 2 ∧
    ((grammar.run x).length = 2 ↔ x.tense = .lung ∧ x.count = 1) := by
  have eq : (grammar.run x).length = (grammar.outputs x).length := by simp [Pass.outputs]
  have one : x.count = 1 ↔ Personal.number x.count = some .eka :=
    (StudyStem.number_iff x.count .eka).symm
  rw [eq,rows,one]
  cases a : Personal.number x.count with
  | none => simp
  | some n => cases n <;> by_cases t : x.tense = .lung <;> simp [t]

-- connects: Panini.Derivation.AoristOverrides | Panini.Certified.AugmentChoices | agreement | The reconstructed five singular pairs match the earlier partly supplied forms, in order.
theorem agreement (r : Entry) :
    grammar.outputs ⟨r,1,.lung⟩ = AoristOverrides.words r.stem .ordinary .ta := by
  have old := congrArg (fun xs => xs.getD r.index []) AoristOverrides.padAndJan.2
  rw [rows]
  cases r <;> exact old.symm

example : grammar.outputs ⟨.jan,1,.lung⟩ = ["ajani","ajaniṣṭa"] ∧
    grammar.outputs ⟨.jan,2,.lung⟩ = ["ajaniṣātām"] ∧
    grammar.outputs ⟨.jan,6,.lung⟩ = ["ajaniṣata"] := by
  simp only [rows]
  decide

example : "ajanita" ∉ grammar.outputs ⟨.jan,1,.lung⟩ ∧
    "ajaniṣta" ∉ grammar.outputs ⟨.jan,1,.lung⟩ ∧
    "ajani" ∉ grammar.outputs ⟨.jan,2,.lung⟩ ∧
    "ajāni" ∉ grammar.outputs ⟨.jan,1,.lung⟩ ∧
    grammar.outputs ⟨.dip,0,.lung⟩ = [] ∧ grammar.outputs ⟨.dip,1,.lat⟩ = [] := by
  simp only [rows]
  decide

end Panini.Whole.AoristWitness
