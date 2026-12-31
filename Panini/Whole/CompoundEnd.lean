import Panini.Certified.CompoundSuffixes
import Panini.Certified.CompoundTails
import Panini.Certified.ItMarkers
import Panini.Certified.StemEndings
import Panini.Whole.Pass

/-!
# The samāsānta at a change of compound class

Input is a formed node with SLP1 lexical keys, the immediately adjacent
pair, any earlier members, and independently supplied semantic features.
We compute prādi from the predecessor (lexical keys exclude homonyms).
The search joins 5.4.106–120 on this one analysis. It keeps separate
histories, including the choice of *no* affix. No result means that this
fragment contributes nothing. This is before other general vetoes and
later rules. We reserve the nañ/dus/su + sakthi intersection for 5.4.121.

We follow the Puṣpā inventory and the local readings of the imported
certificates, including the gaṇa changes for jarā and akṣi.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
Kāśikā and Bālamanoramā give obligatory ṭac for list members even
among stops. The right member's neuter gender reopens the an option.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.107.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.109.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.111.htm
For nāsikā we use the prādi history when both naming and a preverb
apply. This attribution avoids duplicate nas and makes explicit the
reading that the vi supplement selects gra even in the overlap.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.119.htm
-/

namespace Panini.Whole.CompoundEnd

open Certified
open CompoundsFinal (Frame Result Suffix attach bare)
open CompoundTails (Facts Output Substitute)

structure Input where
  f : Frame
  semantic : Facts := {}

def features (i : Input) : Facts :=
  { i.semantic with pradi := CompoundSuffixes.prefixes.contains i.f.left }

inductive Ground where
  | collective | autumn | an | neuter | river | stop | mountain
  | limb | wood | head | principal | hair | name | preverb | fixed
  deriving DecidableEq, Repr

def grounds : List Ground :=
  [.collective,.autumn,.an,.neuter,.river,.stop,.mountain,.limb,
   .wood,.head,.principal,.hair,.name,.preverb,.fixed]

inductive Mark where
  | tac | sac | sa | ap | ac
  deriving DecidableEq, Repr

def tag : Mark → Suffix
  | .tac => .tac
  | .sac => CompoundTails.sac
  | .sa => CompoundTails.sa
  | .ap => CompoundTails.ap
  | .ac => .ac

/-- The varying part of the same compound. A bare result still records
the final member. A nasal replacement retains its derivational identity. -/
structure Edge where
  stem : String
  affix : Option Mark
  change : Option Substitute := none
  deriving DecidableEq, Repr

def present (i : Input) (e : Edge) : Output :=
  let f := {i.f with right := e.stem}
  (match e.affix with
    | none => bare f
    | some m => attach f (tag m), e.change)

private theorem tag_inj (a b : Mark) : tag a = tag b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem faithful (i : Input) (e d : Edge) : present i e = present i d ↔ e = d := by
  rcases e with ⟨x,(_|a),u⟩ <;> rcases d with ⟨y,(_|b),v⟩ <;>
    simp [present,attach,bare,Result.ext_iff,CompoundsFinal.members,
      List.append_assoc,tag_inj,and_assoc]

/-- Independent evidence checks a proposed *whole* output at the original
node, by the respective reverse-edge conditions of the local readings. -/
def Evidence (i : Input) (g : Ground) (o : Output) : Prop :=
  let q : CompoundsFinal.Query := ⟨i.f,o.1⟩
  let t : CompoundTails.Query := ⟨i.f,o,features i⟩
  match g with
  | .collective => CompoundsFinal.collectiveSpec q ∧ o.2 = none
  | .autumn => CompoundSuffixes.autumnSpec q ∧ o.2 = none
  | .an => CompoundsFinal.adverbSpec q ∧ o.2 = none
  | .neuter => CompoundsFinal.neuterAdverbSpec q ∧ o.2 = none
  | .river => CompoundsFinal.riverSpec q ∧ o.2 = none
  | .stop => CompoundTails.stopsSpec t
  | .mountain => CompoundTails.giriSpec t
  | .limb => ¬ (i.f.right = "sakTi" ∧ CompoundTails.FirstOfThree i.f.left) ∧
      CompoundTails.limbsSpec t
  | .wood => CompoundTails.fingersSpec t
  | .head => CompoundTails.headsSpec t
  | .principal => CompoundTails.principalSpec t
  | .hair => CompoundTails.hairSpec t
  | .name => CompoundTails.noseSpec t
  | .preverb => CompoundTails.preverbSpec t
  | .fixed => CompoundTails.fixedSpec t

def enabled (i : Input) : Ground → Bool
  | .collective => CompoundsFinal.collective i.f
  | .autumn => i.f.kind == .avyayi &&
      (CompoundSuffixes.autumnFree.contains i.f.right || i.f.right == "jarA" ||
       (i.f.right == "akzi" && ["prati","para","sam","anu"].contains i.f.left))
  | .an => CompoundsFinal.adverb i.f
  | .neuter => CompoundsFinal.neuterAdverb i.f
  | .river => CompoundsFinal.river i.f
  | .stop => i.f.kind == .avyayi && CompoundTails.stop i.f (features i)
  | .mountain => i.f.kind == .avyayi && CompoundTails.rightIs "giri" i.f (features i)
  | .limb => !(i.f.right == "sakTi" && CompoundTails.trio.contains i.f.left) &&
      (i.f.kind == .bahu && CompoundTails.limbs i.f (features i))
  | .wood => i.f.kind == .bahu && CompoundTails.fingers i.f (features i)
  | .head => i.f.kind == .bahu &&
      CompoundTails.fromPair ["dvi","tri"] ["mUrDan"] i.f (features i)
  | .principal => i.f.kind == .bahu && CompoundTails.principal i.f (features i)
  | .hair => i.f.kind == .bahu &&
      CompoundTails.fromPair ["antar","bahis"] ["loman"] i.f (features i)
  | .name => i.f.kind == .bahu && CompoundTails.nasalName i.f (features i)
  | .preverb => i.f.kind == .bahu && ((features i).pradi && i.f.right == "nAsikA")
  | .fixed => i.f.kind == .bahu && i.f.earlier.isEmpty &&
      CompoundTails.fixedPair i.f (features i)

def extension (i : Input) : Ground → Edge
  | .autumn => ⟨if i.f.right == "jarA" then "jaras" else i.f.right,some .tac,none⟩
  | .limb | .wood => ⟨i.f.right,some .sac,none⟩
  | .head => ⟨i.f.right,some .sa,none⟩
  | .principal | .hair => ⟨i.f.right,some .ap,none⟩
  | .name => ⟨"nas",some .ac,some .nas⟩
  | .preverb =>
      let m : Substitute := if i.f.left == "vi" then .gra else .nas
      ⟨CompoundTails.replace i.f.right m,some .ac,some m⟩
  | .fixed => ⟨CompoundTails.reduced i.f.right,some .ac,none⟩
  | _ => ⟨i.f.right,some .tac,none⟩

def optional : Ground → Bool
  | .neuter | .river | .stop | .mountain => true
  | _ => false

def unchanged (i : Input) : Edge := ⟨i.f.right,none,none⟩

private theorem proposal (i : Input) (g : Ground) (o : Output) :
    Evidence i g o ↔ enabled i g = true ∧
      (o = present i (extension i g) ∨ optional g = true ∧ o = present i (unchanged i)) := by
  rcases o with ⟨r,m⟩
  cases g <;>
    simp only [Evidence,← CompoundsFinal.exactCollective.iff_spec,
      ← CompoundSuffixes.exactAutumn.iff_spec,← CompoundsFinal.exactAdverb.iff_spec,
      ← CompoundsFinal.exactNeuterAdverb.iff_spec,← CompoundsFinal.exactRiver.iff_spec,
      ← CompoundTails.exactStops.iff_spec,← CompoundTails.exactGiri.iff_spec,
      ← CompoundTails.exactLimbs.iff_spec,← CompoundTails.exactFingers.iff_spec,
      ← CompoundTails.exactHeads.iff_spec,← CompoundTails.exactPrincipal.iff_spec,
      ← CompoundTails.exactHair.iff_spec,← CompoundTails.exactNose.iff_spec,
      ← CompoundTails.exactNasalPreverb.iff_spec,← CompoundTails.exactStipulated.iff_spec]
  all_goals
    simp [enabled,extension,optional,present,unchanged,tag,CompoundsFinal.run,
      CompoundsFinal.generate,CompoundSuffixes.autumn,CompoundTails.run,
      CompoundTails.proposals,CompoundTails.applyStep,CompoundTails.retain,
      CompoundTails.nasalPreverb,CompoundTails.fixed,CompoundTails.FirstOfThree,
      CompoundTails.trio,CompoundTails.replace,and_assoc,or_and_right]
  all_goals by_cases h : i.f.right = "sakTi" <;>
    simp [h,and_assoc,attach,bare,CompoundsFinal.members]

def options (i : Input) (g : Ground) : List Edge :=
  if enabled i g then extension i g :: (if optional g then [unchanged i] else []) else []

theorem options_iff (i : Input) (g : Ground) (e : Edge) :
    e ∈ options i g ↔ Evidence i g (present i e) := by
  rw [proposal,faithful,faithful]
  cases he : enabled i g <;> cases ho : optional g <;> simp [options,he,ho]

theorem possible (i : Input) (g : Ground) :
    enabled i g = true ↔ ∃ o, Evidence i g o := by
  constructor
  · exact fun h => ⟨_, (proposal i g _).mpr ⟨h,.inl rfl⟩⟩
  · rintro ⟨o,h⟩
    exact ((proposal i g o).mp h).1

/-- We compare *grounds*, not their output strings. One winning ground
can authorize both the attached and the bare result. -/
def Better (a b : Ground) :=
  (a = .autumn ∧ b = .stop) ∨ (a = .neuter ∧ b = .an) ∨
  (a = .preverb ∧ b = .name)

def rival : Ground → Option Ground
  | .stop => some .autumn
  | .an => some .neuter
  | .name => some .preverb
  | _ => none

private theorem rival_iff (g h : Ground) : rival g = some h ↔ Better h g := by
  cases g <;> simp [rival,Better,eq_comm]

def Free (i : Input) (g : Ground) :=
  ¬ ∃ h o, Better h g ∧ Evidence i h o

def blocked (i : Input) (g : Ground) := (rival g).any (enabled i)

theorem free_iff (i : Input) (g : Ground) : blocked i g = false ↔ Free i g := by
  unfold Free
  simp only [← rival_iff, exists_and_left, ← possible]
  unfold blocked
  cases rival g <;> simp

def Domain (i : Input) : Prop := ∃ g o, Evidence i g o

def Winning (i : Input) (g : Ground) (e : Edge) :=
  Evidence i g (present i e) ∧ Free i g

def winners (i : Input) :=
  (grounds.filter fun g => !(blocked i g)).flatMap fun g =>
    (options i g).map fun e => (g,e)

-- connects: Panini.Certified.CompoundSuffixes | Panini.Certified.CompoundTails | winners_iff | Compare lexical śarad membership with the stop option and retain precisely the authorized branches at this node, including substituted stems.
theorem winners_iff (i : Input) (g : Ground) (e : Edge) :
    (g,e) ∈ winners i ↔ Winning i g e := by
  have all (x : Ground) : x ∈ grounds := by cases x <;> decide
  simp only [winners,List.mem_flatMap,List.mem_filter,List.mem_map,all,true_and,
    Bool.not_eq_true',free_iff,options_iff,Prod.mk.injEq,Winning]
  constructor
  · rintro ⟨a,h,d,k,rfl,rfl⟩
    exact ⟨k,h⟩
  · rintro ⟨k,h⟩
    exact ⟨g,h,e,k,rfl,rfl⟩

theorem progress (i : Input) : Domain i ↔ ∃ g e, Winning i g e := by
  constructor
  · rintro ⟨g,o,h⟩
    have maximal : ∃ a, enabled i a = true ∧ Free i a := by
      by_cases f : Free i g
      · exact ⟨g,(possible i g).mpr ⟨o,h⟩,f⟩
      unfold Free at f
      obtain ⟨a,v,r,k⟩ := Classical.byContradiction f
      refine ⟨a,(possible i a).mpr ⟨v,k⟩,?_⟩
      rcases r with (⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩) <;> simp [Free,Better]
    obtain ⟨a,ha,fa⟩ := maximal
    exact ⟨a,extension i a,(proposal _ _ _).mpr ⟨ha,.inl rfl⟩,fa⟩
  · rintro ⟨g,e,h,_⟩
    exact ⟨g,_,h⟩

def selectPass : Pass Input Ground Edge :=
  ⟨Domain,Winning,winners,winners_iff,progress⟩

/-!
## Realizing the winning edge

Read the normalized non-inflectional taddhita with its own markers at
the original sites. The bare option contributes no teaching form and
cannot trigger suffix-conditioned loss. When a suffix is selected we
work in the ordinary bha environment, with no independent preservation,
substitution or accent instructions. Apply only the general 6.4.144
cut when n is immediately preceded by a vowel, and 6.4.148 on a/ā/i/ī.
These are immediate junctions, before final phonology and inflection.
No claim is made about other n clusters or specialized exceptions.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.9.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.144.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
-/

open Batch.B008 (Phone oral analyse surface)
open StemEndings (Next Junction)

def teaching : Mark → List Phone
  | .tac => [.c (.stop .retroflex .voiceless),oral .a,.c (.stop .palatal .voiceless)]
  | .sac => [.c .ss,oral .a,.c (.stop .palatal .voiceless)]
  | .sa => [.c .ss,oral .a]
  | .ap => [oral .a,.c (.stop .labial .voiceless)]
  | .ac => [oral .a,.c (.stop .palatal .voiceless)]

def blocks (m : Mark) :=
  (analyse (.affix true false) (teaching m)).map ItMarkers.block

def surviving (m : Mark) := surface (.affix true false) (teaching m)

theorem deletion_iff (m : Mark) (ys : List Phone) :
    surviving m = ys ↔ ItMarkers.deletionSpec ⟨blocks m,ys⟩ := by
  rw [← ItMarkers.exactDeletion.iff_spec]
  simp only [ItMarkers.erase,Bool.and_eq_true,decide_eq_true_eq]
  cases m <;> exact (iff_and_self.mpr fun _ => rfl)

theorem sole_vowel (m : Mark) : surviving m = [oral .a] := by cases m <;> rfl

def next (m : Mark) : Next :=
  { tag := if m == .tac then .tac else .any
    exposed := (surviving m).map fun _ => 'a' }

def afterN (m : Mark) (front : List Char) (v : Char) : Junction :=
  ⟨true,front ++ [v],'n',next m,front⟩

def afterV (m : Mark) (front : List Char) (v : Char) : Junction :=
  ⟨true,front,v,next m,front⟩

private theorem cut_n (m : Mark) (front : List Char) (v : Char) :
    StemEndings.nasalCut (afterN m front v) = true ↔ v ∈ StemEndings.vowels := by
  rw [StemEndings.exactNasalCut.iff_spec]
  simp [afterN,next,StemEndings.RemovedTi,List.append_assoc,
    show 'n' ∉ StemEndings.vowels by decide]
  constructor
  · rintro ⟨c,t,⟨rfl,rfl⟩,k,_⟩
    exact k
  · exact fun h => ⟨v,['n'],⟨rfl,rfl⟩,h,by simp [show 'n' ∉ StemEndings.vowels by decide]⟩

private theorem cut_v (m : Mark) (front : List Char) (v : Char) :
    StemEndings.elideAI (afterV m front v) = true ↔ v ∈ ['a','A','i','I'] := by
  rw [StemEndings.exactAI.iff_spec]
  simp [afterV,next]

def edit (m : Mark) (s : List Char) : List Char :=
  match s.reverse with
  | 'n' :: c :: xs => if StemEndings.nasalCut (afterN m xs.reverse c) then xs.reverse else s
  | c :: xs => if StemEndings.elideAI (afterV m xs.reverse c) then xs.reverse else s
  | [] => s

/-- Left-to-right specification with explicit evidence for a loss.
The final disjunct retains the stem only if both changes are unavailable. -/
def Loss (s b : List Char) : Prop :=
  (∃ v, s = b ++ [v,'n'] ∧ v ∈ StemEndings.vowels) ∨
  (∃ v, s = b ++ [v] ∧ v ∈ ['a','A','i','I'])

def Boundary (s b : List Char) : Prop :=
  Loss s b ∨ ((¬ ∃ z, Loss s z) ∧ s = b)

private theorem reversed (s b : List Char) :
    Loss s b ↔
      (∃ v, s.reverse = 'n' :: v :: b.reverse ∧ v ∈ StemEndings.vowels) ∨
      (∃ v, s.reverse = v :: b.reverse ∧ v ∈ ['a','A','i','I']) := by
  unfold Loss
  have rev (z : List Char) : s = z ↔ s.reverse = z.reverse := List.reverse_inj.symm
  simp only [rev,List.reverse_append,List.reverse_cons,
    List.reverse_nil,List.cons_append,List.nil_append]

private theorem reverse_eq (xs ys : List Char) : xs.reverse = ys ↔ xs = ys.reverse := by
  constructor
  · rintro rfl
    simp
  · intro h
    simp [h]

theorem edit_iff (m : Mark) (s b : List Char) :
    edit m s = b ↔ Boundary s b := by
  unfold Boundary edit
  simp only [reversed]
  cases h : s.reverse with
  | nil => simp
  | cons c cs =>
    by_cases hn : c = 'n'
    · subst c
      cases cs with
      | nil => simp [cut_v,and_assoc]
      | cons d ds =>
        by_cases hd : d ∈ StemEndings.vowels <;>
          simp [cut_n,hd,and_assoc,reverse_eq (xs := ds) (ys := b)]
        intro contra
        exact False.elim (contra ds.reverse (List.reverse_reverse _).symm)
    · by_cases hv : c ∈ ['a','A','i','I'] <;>
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv <;>
        simp [hn,cut_v,hv,and_assoc,reverse_eq (xs := cs) (ys := b)]
      intro contra
      exact False.elim (contra cs.reverse (List.reverse_reverse _).symm)

structure Reading where
  body : List Char
  ending : List Phone
  deriving DecidableEq, Repr

def spell (e : Edge) : Reading :=
  match e.affix with
  | none => ⟨e.stem.toList,[]⟩
  | some m => ⟨edit m e.stem.toList,surviving m⟩

def Realization (e : Edge) (r : Reading) : Prop :=
  match e.affix with
  | none => e.stem.toList = r.body ∧ [] = r.ending
  | some m => Boundary e.stem.toList r.body ∧
      ItMarkers.deletionSpec ⟨blocks m,r.ending⟩

theorem spell_iff (e : Edge) (r : Reading) : spell e = r ↔ Realization e r := by
  rcases r with ⟨b,t⟩
  cases h : e.affix <;> simp [spell,Realization,h,edit_iff,deletion_iff]

def junctionPass : Pass Edge Unit Reading where
  accepts _ := True
  allows e _ r := Realization e r
  run e := [((),spell e)]
  checked := by rintro e ⟨⟩ r; simp [← spell_iff,eq_comm]
  progress := by
    intro e
    exact iff_of_true trivial ⟨(),spell e,(spell_iff _ _).mp rfl⟩

def grammar := selectPass.chain junctionPass (by intro _ _ _ _; exact True.intro)

-- connects: Panini.Certified.CompoundsFinal | Panini.Certified.StemEndings | complete | A surviving collective or adverbial proposal, including each optional omission, feeds the precise replacement member and suffix into the local stem junction.
-- connects: Panini.Certified.CompoundTails | Panini.Certified.ItMarkers | complete | Retain the selected ṣac, ṣa, ap or ac in the history and remove every indicator of that actual winning affix.
theorem complete (i : Input) (g : Ground) (e : Edge) (r : Reading) :
    ((g,e,()),r) ∈ grammar.run i ↔
      Evidence i g (present i e) ∧ Free i g ∧ Realization e r := by
  rw [grammar.checked]
  change (Winning i g e ∧ Realization e r) ↔ _
  rw [Winning,and_assoc]

/-- No unsupported node can have a derivation. No node with even one
raw proposal can get stuck when a rival is preferred. -/
theorem productive (i : Input) : Domain i ↔ grammar.run i ≠ [] :=
  grammar.productive i

/-- Completeness also holds when the query is an arbitrary entire node
with derivational history, rather than a pre-encoded edge. -/
theorem recover (i : Input) (g : Ground) (o : Output) :
    (∃ e r, ((g,e,()),r) ∈ grammar.run i ∧ present i e = o) ↔
    Evidence i g o ∧ Free i g := by
  constructor
  · rintro ⟨e,r,h,rfl⟩
    obtain ⟨cert,safe,_⟩ := (complete _ _ _ _).mp h
    exact ⟨cert,safe⟩
  · rintro ⟨cert,safe⟩
    have enc : ∃ e, present i e = o := by
      rcases ((proposal i g o).mp cert).2 with h | ⟨_,h⟩
      · exact ⟨_,h.symm⟩
      · exact ⟨_,h.symm⟩
    obtain ⟨e,rfl⟩ := enc
    exact ⟨e,spell e,(complete _ _ _ _).mpr ⟨cert,safe,(spell_iff _ _).mp rfl⟩,rfl⟩

private theorem extended (i : Input) (g : Ground) : extension i g ≠ unchanged i := by
  cases g <;> simp [extension,unchanged]

theorem bare_criterion (i : Input) (g : Ground) :
    ((g,unchanged i,()),⟨i.f.right.toList,[]⟩) ∈ grammar.run i ↔
    enabled i g = true ∧ optional g = true ∧ Free i g := by
  have bareOK : Realization (unchanged i) ⟨i.f.right.toList,[]⟩ := ⟨rfl,rfl⟩
  rw [complete,proposal,faithful]
  simp [Ne.symm (extended i g),and_assoc]
  exact fun _ _ _ => bareOK

theorem attached_criterion (i : Input) (g : Ground) :
    ((g,extension i g,()),spell (extension i g)) ∈ grammar.run i ↔
      enabled i g = true ∧ Free i g := by
  rw [complete,proposal,← spell_iff]
  simp

/-- No assumption of a non-overlapping lexicon. The same stop that can
give two branches elsewhere loses the bare branch precisely on the
śarad list. This uses the actual local stop and lexical evidence. -/
-- connects: Panini.Certified.CompoundTails | Panini.Certified.CompoundSuffixes | stop_choice | Characterize survival of bare jhay in terms of the right phoneme and absence from all applicable śarad prescriptions.
theorem stop_choice (i : Input) :
    ((.stop,unchanged i,()),⟨i.f.right.toList,[]⟩) ∈ grammar.run i ↔
    i.f.kind = .avyayi ∧ CompoundTails.Jhay i.f.right ∧
      ¬ (i.f.right = "jarA" ∨ CompoundSuffixes.OrdinaryAutumn i.f) := by
  have stop : enabled i .stop = true ↔
      i.f.kind = .avyayi ∧ CompoundTails.Jhay i.f.right := by
    rw [possible]
    constructor
    · rintro ⟨o,h⟩
      exact ⟨h.1,h.2.1⟩
    · rintro ⟨h,k⟩
      refine ⟨CompoundTails.retain i.f,h,k,.inr ?_⟩
      simp [CompoundTails.Unchanged,CompoundTails.Realizes,CompoundTails.retain,
        bare,CompoundsFinal.members,List.map_reverse]
  have autumn : enabled i .autumn = true ↔ i.f.kind = .avyayi ∧
      (i.f.right = "jarA" ∨ CompoundSuffixes.OrdinaryAutumn i.f) := by
    rw [possible]
    constructor
    · rintro ⟨o,h⟩
      refine ⟨h.1.1,?_⟩
      rcases h.1.2 with ⟨j,_⟩ | ⟨e,_⟩
      · exact .inl j
      · exact .inr e
    · rintro ⟨a,j|e⟩
      · exact ⟨(attach {i.f with right := "jaras"} .tac,none),
          ⟨a,.inl ⟨j,(CompoundSuffixes.extension_iff _ _ _).mp rfl⟩⟩,rfl⟩
      · exact ⟨(attach i.f .tac,none),
          ⟨a,.inr ⟨e,(CompoundSuffixes.extension_iff _ _ _).mp rfl⟩⟩,rfl⟩
  have drop : blocked i .stop = false ↔ ¬ (i.f.kind = .avyayi ∧
      (i.f.right = "jarA" ∨ CompoundSuffixes.OrdinaryAutumn i.f)) := by
    change enabled i .autumn = false ↔ _
    rw [Bool.eq_false_iff,ne_eq,autumn]
  rw [bare_criterion,stop,← free_iff,drop]
  constructor
  · rintro ⟨⟨a,j⟩,_,n⟩
    exact ⟨a,j,fun v => n ⟨a,v⟩⟩
  · rintro ⟨a,j,n⟩
    exact ⟨⟨a,j⟩,rfl,fun h => n h.2⟩

/-- The two nasal instructions cannot generate conflicting replacements
when an analyzed vi + nāsikā is also a name. -/
theorem vi_dominates (i : Input) (kind : i.f.kind = .bahu)
    (left : i.f.left = "vi") (right : i.f.right = "nAsikA") :
    ((.preverb,⟨"gra",some .ac,some .gra⟩,()),⟨"gr".toList,[oral .a]⟩) ∈ grammar.run i ∧
    ∀ e r, ((.name,e,()),r) ∉ grammar.run i := by
  have p : enabled i .preverb = true := by
    simp [enabled,features,kind,left,right,CompoundSuffixes.prefixes]
  constructor
  · have chosen := (attached_criterion i .preverb).mpr ⟨p,by simp [Free,Better]⟩
    rw [show extension i .preverb = ⟨"gra",some .ac,some .gra⟩ by
      simp [extension,left,CompoundTails.replace]] at chosen
    exact chosen
  · intro e r h
    have free := ((complete i .name e r).mp h).2.1
    exact free ⟨.preverb,_,.inr (.inr ⟨rfl,rfl⟩), (proposal _ _ _).mpr ⟨p,.inl rfl⟩⟩

/-! All runs traverse fifteen grounds once, visit at most nineteen
alternative edges, and perform one total junction computation per edge.
String scans recurse on finite sound lists. No search uses fuel. -/

private def capacity (gs : List Ground) : Nat :=
  (gs.map fun g => if optional g then 2 else 1).sum

private theorem budget (i : Input) (gs : List Ground) :
    ((gs.filter fun g => !(blocked i g)).flatMap fun g =>
      (options i g).map fun e => (g,e)).length ≤ capacity gs := by
  induction gs with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
    have limited : (options i g).length ≤ if optional g then 2 else 1 := by
      cases he : enabled i g <;> cases ho : optional g <;> simp [options,he,ho]
    rw [show capacity (g::gs) = (if optional g then 2 else 1) + capacity gs by
      simp [capacity],List.filter_cons]
    split
    · rw [List.flatMap_cons,List.length_append,List.length_map]
      exact Nat.add_le_add limited ih
    · exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem bound (i : Input) : (grammar.run i).length ≤ 19 := by
  have length (xs : List (Ground × Edge)) :
      (xs.flatMap fun p => [((p.1,p.2,()),spell p.2)]).length = xs.length := by
    induction xs <;> simp_all
  exact Nat.le_trans (Nat.le_of_eq (length (winners i))) (budget i grounds)

/-! Examples keep the right member separate from the unmodified left
context. A short a in the second column is the surviving affix. -/

private def sample (k : CompoundsFinal.Kind) (l r : String) : Input :=
  {f := {kind := k,left := l,right := r}}

private def readings (i : Input) := grammar.outputs i

example : readings {f := {kind := .dvandva,left := "vAc",right := "tvac",aggregate := true}} =
    [⟨"tvac".toList,[oral .a]⟩] := by decide
example : readings (sample .dvandva "vAc" "tvac") = [] := by decide

example : readings (sample .avyayi "upa" "Sarad") = [⟨"Sarad".toList,[oral .a]⟩] := by decide
example : readings (sample .avyayi "upa" "samiD") =
    [⟨"samiD".toList,[oral .a]⟩,⟨"samiD".toList,[]⟩] := by decide
example : readings (sample .avyayi "upa" "jarA") = [⟨"jaras".toList,[oral .a]⟩] := by decide
example : readings (sample .avyayi "prati" "akzi") = [⟨"akz".toList,[oral .a]⟩] := by decide
example : readings (sample .avyayi "upa" "akzi") = [] := by decide
example : readings {f := {kind := .avyayi,left := "upa",right := "carman",rightNeuter := true}} =
    [⟨"carm".toList,[oral .a]⟩,⟨"carman".toList,[]⟩] := by decide
example : readings {f := {kind := .avyayi,left := "upa",right := "rAjan",neuter := true}} =
    [⟨"rAj".toList,[oral .a]⟩] := by decide

example : readings (sample .bahu "tri" "mUrDan") = [⟨"mUrD".toList,[oral .a]⟩] := by decide
example : readings (sample .bahu "catur" "mUrDan") = [] := by decide
example : readings {(sample .bahu "lohita" "akzi") with semantic := {svanga := true}} =
    [⟨"akz".toList,[oral .a]⟩] := by decide
example : readings (sample .bahu "lohita" "akzi") = [] := by decide
example : readings (sample .bahu "antar" "loman") = [⟨"lom".toList,[oral .a]⟩] := by decide
example : readings {f := {kind := .bahu,left := "sTUla",right := "nAsikA",name := true}} =
    [] := by decide
example : readings {f := {kind := .bahu,left := "vi",right := "nAsikA",name := true}} =
    [⟨"gr".toList,[oral .a]⟩] := by decide
example : readings {(sample .bahu "su" "prAtar") with semantic := {goodActivity := true}} =
    [⟨"prAt".toList,[oral .a]⟩] := by decide
example : readings (sample .bahu "su" "prAtar") = [] := by decide

example : readings (sample .avyayi "upa" "nadI") =
    [⟨"nad".toList,[oral .a]⟩,⟨"nadI".toList,[]⟩] := by decide
example : readings (sample .avyayi "antar" "giri") =
    [⟨"gir".toList,[oral .a]⟩,⟨"giri".toList,[]⟩] := by decide
example : readings {(sample .bahu "dvi" "aNguli") with
    semantic := {timber := true,fingerLikeParts := true}} =
    [⟨"aNgul".toList,[oral .a]⟩] := by decide
example : readings {(sample .bahu "dvi" "aNguli") with
    semantic := {timber := true}} = [] := by decide
example : readings {(sample .bahu "kalyARI" "paYcamI") with
    semantic := {ordinalAffix := true,finalFeminine := true,ordinalInReferent := true}} =
    [⟨"paYcam".toList,[oral .a]⟩] := by decide
example : readings {(sample .bahu "kalyARI" "paYcamI") with
    semantic := {ordinalAffix := true,finalFeminine := true}} = [] := by decide
example : readings {f := {kind := .bahu,left := "dru",right := "nAsikA",name := true}} =
    [⟨"nas".toList,[oral .a]⟩] := by decide
example : readings (sample .bahu "pra" "nAsikA") =
    [⟨"nas".toList,[oral .a]⟩] := by decide

end Panini.Whole.CompoundEnd
