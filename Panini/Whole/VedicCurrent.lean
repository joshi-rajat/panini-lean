import Panini.Whole.VedicName
import Panini.Certified.FirstMembers

/-!
# Vedic designations beyond VedicName

Kāśikā and Nyāsa, using the wording in each commentary where numbering
differs. We keep the technical affixes, including choices lost on erasing
accent. Number, lexical sense, designation and syntactic roles are analyses.
A relation is always between the selected source and result. The finite
fact lists are exhaustive for a given analysis, including the classification
of property as māyā. Absence of a result is relative to the fragment.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.113.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.117.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.119.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/04/

In the locative branch a compound is supplied as two morphological members,
the first in base.word and the second separately. We take the karmadhāraya
analysis of all three samāna compounds. Only these junctions, the named
simple terms, and the given-on-barhis reading are in scope. Value selects
the contextual sense of tugra. No unrestricted bhava, other Vedic spellings,
general accent, gender, or subsequent inflection.
-/

namespace Panini.Whole.VedicCurrent

open Batch Certified Fitness
open B093 (Affix Form)

private theorem issued {I O : Type} [DecidableEq O] {ref : String}
    {build : I → List O} {spec : Query I O → Prop}
    (law : RuleExact ref (run build) spec) (x : I) (y : O) :
    y ∈ build x ↔ spec ⟨x,y⟩ :=
  (run_iff build ⟨x,y⟩).symm.trans (law.iff_spec _)

/-! ## 4.4.113–119. A new input to occurrence, through 6.3.84. -/

structure Place where
  source : Location
  second : Option String := none

def plain (x : Place) := x.source.base.word

def key (x : Place) : String :=
  match x.second with
  | some r => "sa" ++ r
  | none => plain x

def reduced (x : Place) : Location :=
  {x.source with base := {x.source.base with word := key x}}

def abbreviate (x : Place) (r : String) :=
  FirstMembers.form "samāna" FirstMembers.hymn "sa" false
    ⟨{left := plain x, right := r, vedic := x.source.base.register == .vedic},"sa"⟩

def Triple (r : String) := r = "garbha" ∨ r = "yūtha" ∨ r = "nuta"

def Same (x : Place) (r : String) :=
  plain x = "samāna" ∧ Triple r ∧ Located x.source

def companion (x : Place) (r : String) :=
  give (abbreviate x r && ["garbha","yūtha","nuta"].contains r)
    (onTerms ["sagarbha","sayūtha","sanuta"] [.yan] (reduced x))

-- connects: Panini.Certified.FirstMembers | Panini.Certified.Fitness | compound_iff | Shorten the actual first member before testing the resulting Vedic compound for yan.
theorem compound_iff (x : Place) (r : String) (hr : x.second = some r) (a : Affix) :
    a ∈ companion x r ↔ Same x r ∧ a = .yan := by
  simp only [companion,give_iff,Bool.and_eq_true,abbreviate,FirstMembers.exactHymn.iff_spec,
    issued exactShared,sharedSpec,Same,FirstMembers.Hymn,FirstMembers.Takes,
    FirstMembers.Inside,beq_iff_eq]
  have named : Located (reduced x) ↔ Located x.source := Iff.rfl
  rw [named]
  constructor
  · rintro ⟨⟨⟨⟨hl,_⟩,_⟩,ht⟩,hx,_,ha⟩
    exact ⟨⟨hl,by simpa [Triple] using ht,hx⟩,ha⟩
  · rintro ⟨⟨hl,ht,hx⟩,ha⟩
    rcases ht with rfl | rfl | rfl <;>
      simp [hl,hx.1.1,hx,ha,reduced,key,hr] <;> exact hx

def Tugra (v : Value) :=
  v = .food ∨ v = .sky ∨ v = .sacrifice ∨ v = .foremost

def Simple (p : Location) (a : Affix) :=
  (Located p ∧
   ((p.base.word = "srotas" ∧ (a = .«ḍyat» ∨ a = .«ḍya» ∨ a = .yat)) ∨
    (p.base.word = "tugra" ∧ Tugra p.value ∧ a = .ghan) ∨
    (p.base.word = "agra" ∧ (a = .yat ∨ a = .gha ∨ a = .cha ∨ a = .ghan)) ∨
    ((p.base.word = "samudra" ∨ p.base.word = "abhra") ∧ a = .gha))) ∨
  (Vedic .loc p.base ∧ p.sense = .given ∧ p.base.word = "barhis" ∧ a = .yat)

/-- Test the underlying occurrence grant. For agra take yat only
from the renewed prescription, then add the other choices once.
The new gift reading is outside the occurrence test. -/
def simple (p : Location) : List Affix :=
  give (run (localGrant (fun _ => true) [.yat]) ⟨p,.yat⟩)
    (onTerms ["srotas"] [.«ḍyat»,.«ḍya»,.yat] p ++ tugra p ++
     onTerms ["agra"] [.yat] p ++ (agra p).filter (· != .yat) ++
     onTerms ["samudra","abhra"] [.gha] p) ++ grass p

theorem simple_iff (p : Location) (a : Affix) : a ∈ simple p ↔ Simple p a := by
  rw [simple,List.mem_append,give_iff,exactBhava.iff_spec,issued exactGrass]
  simp only [List.mem_append,List.mem_filter,bne_iff_ne,issued exactStream,
    issued exactTugra,issued exactFront,issued exactFrontChoices,issued exactOcean,
    streamSpec,tugraSpec,foremostSpec,agraSpec,oceanSpec,generalSpec,and_true,Simple,Tugra]
  apply or_congr_left
  refine and_congr_right fun hp => ?_
  simp only [hp,true_and]
  by_cases h : a = .yat <;> simp [h,or_assoc]

def alternatives (x : Place) :=
  match x.second with
  | none => simple x.source
  | some r => companion x r

def Local (x : Place) (a : Affix) : Prop :=
  match x.second with
  | none => Simple x.source a
  | some r => Same x r ∧ a = Affix.yan

theorem alternatives_iff (x : Place) (a : Affix) : a ∈ alternatives x ↔ Local x a := by
  cases h : x.second with
  | none => simpa only [alternatives,Local,h] using simple_iff x.source a
  | some r => simpa only [alternatives,Local,h] using compound_iff x r h a

def inputScope (x : Place) : Prop :=
  match x.second with
  | some r => Same x r
  | none =>
    let p := x.source
    (Located p ∧ (p.base.word = "srotas" ∨ (p.base.word = "tugra" ∧ Tugra p.value) ∨
      p.base.word = "agra" ∨ p.base.word = "samudra" ∨ p.base.word = "abhra")) ∨
    (Vedic .loc p.base ∧ p.sense = .given ∧ p.base.word = "barhis")

theorem has_affix (x : Place) : inputScope x ↔ ∃ a, Local x a := by
  cases h : x.second <;> simp [inputScope,Local,h,Simple,exists_and_left,exists_or]

abbrev Pair := String × Affix

def propose : Pass Place Unit Pair where
  accepts := inputScope
  allows x _ t := t.1 = key x ∧ Local x t.2
  run x := (alternatives x).map fun a => ((),key x,a)
  checked := by
    rintro x ⟨⟩ ⟨w,a⟩
    simp only [List.mem_map,alternatives_iff,Prod.mk.injEq,true_and]
    constructor
    · rintro ⟨_,h,e,rfl⟩
      exact ⟨e.symm,h⟩
    · rintro ⟨e,h⟩
      exact ⟨a,h,e.symm,rfl⟩
  progress := by
    intro x
    simp [has_affix]

/-- The second pass accepts exactly the marked bases with a spelling in
this restricted domain. The specification lists the independent stem
and accent evidence for each pair. -/
inductive Spelling : Pair → Form → Prop where
  | stream : Spelling ("srotas",.«ḍyat») ⟨.«ḍyat»,"srotya",.finalSvarita⟩
  | water : Spelling ("srotas",.«ḍya») ⟨.«ḍya»,"srotya",.finalHigh⟩
  | long : Spelling ("srotas",.yat) ⟨.yat,"srotasya",.unspecified⟩
  | womb : Spelling ("sagarbha",.yan) ⟨.yan,"sagarbhya",.initialHigh⟩
  | herd : Spelling ("sayūtha",.yan) ⟨.yan,"sayūthya",.initialHigh⟩
  | hymn : Spelling ("sanuta",.yan) ⟨.yan,"sanutya",.initialHigh⟩
  | food : Spelling ("tugra",.ghan) ⟨.ghan,"tugriya",.initialHigh⟩
  | first : Spelling ("agra",.yat) ⟨.yat,"agrya",.unspecified⟩
  | high : Spelling ("agra",.gha) ⟨.gha,"agriya",.finalHigh⟩
  | front : Spelling ("agra",.cha) ⟨.cha,"agrīya",.unspecified⟩
  | early : Spelling ("agra",.ghan) ⟨.ghan,"agriya",.initialHigh⟩
  | sea : Spelling ("samudra",.gha) ⟨.gha,"samudriya",.unspecified⟩
  | cloud : Spelling ("abhra",.gha) ⟨.gha,"abhriya",.unspecified⟩
  | grass : Spelling ("barhis",.yat) ⟨.yat,"barhiṣya",.unspecified⟩

def inventory : List Pair :=
  [("srotas",.«ḍyat»),("srotas",.«ḍya»),("srotas",.yat),
   ("sagarbha",.yan),("sayūtha",.yan),("sanuta",.yan),("tugra",.ghan),
   ("agra",.yat),("agra",.gha),("agra",.cha),("agra",.ghan),
   ("samudra",.gha),("abhra",.gha),("barhis",.yat)]

theorem in_inventory (p : Pair) (h : p ∈ inventory) :
    Spelling p (B093.realize p.1 p.2) := by
  simp only [inventory,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst p <;> constructor

def realize : Pass Pair Unit Form where
  accepts p := p ∈ inventory
  allows p _ f := Spelling p f
  run p := give (inventory.contains p) [((),B093.realize p.1 p.2)]
  checked := by
    rintro p ⟨⟩ f
    simp only [give_iff,List.contains_iff_mem,List.mem_singleton,Prod.mk.injEq,true_and]
    constructor
    · rintro ⟨hp,rfl⟩
      exact in_inventory p hp
    · intro h
      cases h <;> decide
  progress := by
    intro p
    constructor
    · exact fun h => ⟨(),_,in_inventory p h⟩
    · rintro ⟨_,_,h⟩
      cases h <;> decide

theorem safe : propose.Feeds realize := by
  rintro x _ ⟨w,a⟩ ⟨hw,h⟩
  change w = key x at hw
  subst w
  change Local x a at h
  change (key x,a) ∈ inventory
  cases e : x.second with
  | some r =>
    simp only [Local,e,Same,Triple] at h
    rcases h with ⟨⟨_,rfl | rfl | rfl,_⟩,rfl⟩ <;> simp [key,e] <;> decide
  | none =>
    simp only [Local,e,Simple] at h
    simp only [key,e,plain]
    rcases h with ⟨_,⟨hw,ha | ha | ha⟩ | ⟨hw,_,ha⟩ | ⟨hw,ha | ha | ha | ha⟩ |
      ⟨hw | hw,ha⟩⟩ | ⟨_,_,hw,ha⟩ <;> rw [hw,ha] <;> decide

def places := propose.chain realize safe

-- connects: Panini.Certified.Fitness | Panini.Batch.B093 | local_iff | All lexical alternatives have a checked accent and stem with the same marker, including both homographic pairs.
theorem local_iff (x : Place) (p : Pair) (f : Form) :
    (((),p,()),f) ∈ places.run x ↔
      (p.1 = key x ∧ Local x p.2) ∧ Spelling p f := by
  rw [places.checked]
  rfl

theorem local_progress (x : Place) : inputScope x ↔ places.run x ≠ [] := places.productive x

def hear (x : Place) (s : String) : List (Affix × B093.Accent) :=
  ((places.outputs x).filter (·.stem == s)).map fun f => (f.affix,f.accent)

theorem hear_iff (x : Place) (s : String) (a : Affix) (k : B093.Accent) :
    (a,k) ∈ hear x s ↔ Local x a ∧ Spelling (key x,a) ⟨a,s,k⟩ := by
  simp only [hear,List.mem_map,List.mem_filter,beq_iff_eq,places.realizes]
  constructor
  · rintro ⟨⟨b,w,l⟩,⟨⟨⟨_,⟨v,c⟩,_⟩,⟨hv,hc⟩,hs⟩,hw⟩,he⟩
    change w = s at hw
    change (b,l) = (a,k) at he
    cases he
    subst w
    change v = key x at hv
    subst v
    have mark {p : Pair} {f : Form} (h : Spelling p f) : f.affix = p.2 := by
      cases h <;> rfl
    have e : a = c := mark hs
    subst c
    exact ⟨hc,hs⟩
  · rintro ⟨ha,hs⟩
    exact ⟨⟨a,s,k⟩,⟨⟨((),(key x,a),()),⟨rfl,ha⟩,hs⟩,rfl⟩,rfl⟩

example : hear ⟨inPlace "srotas",none⟩ "srotya" =
    [(.«ḍyat»,.finalSvarita),(.«ḍya»,.finalHigh)] := by decide
example : hear ⟨inPlace "agra",none⟩ "agriya" =
    [(.gha,.finalHigh),(.ghan,.initialHigh)] := by decide
example : (places.outputs ⟨inPlace "agra",none⟩).length = 4 := by decide
example : hear ⟨inPlace "samāna",some "garbha"⟩ "sagarbhya" = [(.yan,.initialHigh)] := by decide
example : places.outputs ⟨inPlace "sa",some "garbha"⟩ = [] := by decide
example : places.outputs ⟨inPlace "tugra",none⟩ = [] := by decide
example : hear ⟨inPlace "tugra" .food,none⟩ "tugriya" = [(.ghan,.initialHigh)] := by decide
example : places.outputs ⟨{inPlace "barhis" with sense := .given},none⟩ =
    [⟨.yat,"barhiṣya",.unspecified⟩] := by decide
example : places.outputs ⟨{inPlace "samudra" with sense := .given},none⟩ = [] := by decide

/-! ## 4.4.125–127. The matup which will undergo luk has to exist.

Generate the inner grant via VedicName on the selected lemma's actual
occurrences in the same mantra. Then require the intended *index* as a
separate condition. The output records both deletion and the fresh
marked suffix. The intact underlying lexical key includes in of aśvin.
The scope is a selected lexical component, with that grant as the only
outer layer. The caller supplies the ritual analysis and target number.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.125.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.126.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.127.htm
-/

structure Rite where
  base : Base
  words : List String
  index : Nat
  bearer : B092.Case := .loc
  aspect : Certified.Possession.Aspect := .explicitBeing
  medium : B094.Medium := .layingMantra
  bricks : Bool := true
  possessor : B092.Case := .gen
  number : Count := .many

def portion (x : Rite) : VedicName.Scene :=
  {base := x.base,item := 0,target := 1,bearer := x.bearer,aspect := x.aspect
   edges := (x.words.filter (· == x.base.word)).map (fun _ => (0,.present,1))}

def laying (x : Rite) : Laying :=
  {base := x.base,words := x.words,focus := some x.index
   prior := if VedicName.matup (portion x) then some .matup else none
   mantra := x.medium != .hand, placement := x.medium != .invocation
   bricks := x.bricks,possessor := x.possessor,number := x.number}

def Ritual (x : Rite) :=
  Vedic .nom x.base ∧ (x.bearer = .gen ∨ x.bearer = .loc) ∧
  x.aspect ≠ .incidental ∧ x.medium = .layingMantra ∧ x.bricks ∧
  x.possessor = .gen ∧ x.number = .many ∧ x.words[x.index]? = some x.base.word

theorem inner_iff (x : Rite) :
    (laying x).prior = some .matup ↔ x.base.role = .nom ∧
      (x.bearer = .gen ∨ x.bearer = .loc) ∧
      x.base.word ∈ x.words ∧ x.aspect ≠ .incidental := by
  simp [laying,VedicName.standing,VedicName.Standing,VedicName.Related,portion]

-- connects: Panini.Whole.VedicName | Panini.Certified.Fitness | frame_iff | Construct the inner possessive from the mantra tokens before checking that the intended occurrence describes the laying of these bricks.
theorem frame_iff (x : Rite) : MantraFrame (laying x) ↔ Ritual x := by
  have medium : (laying x).mantra ∧ (laying x).placement ↔ x.medium = .layingMantra := by
    cases h : x.medium <;> simp [laying,h]
  rw [MantraFrame,inner_iff,← and_assoc (a := (laying x).mantra = true),medium]
  constructor
  · rintro ⟨v,⟨_,b,_,a⟩,m,br,p,n,i,hi,hw⟩
    change some x.index = some i at hi
    cases hi
    exact ⟨v,b,a,m,br,p,n,hw⟩
  · rintro ⟨v,b,a,m,br,p,n,hw⟩
    exact ⟨v,⟨v.2.2,b,List.mem_of_getElem? hw,a⟩,m,br,p,n,x.index,rfl,hw⟩

def layers (x : Rite) :=
  let p := laying x
  genericBrick p ++ twins p ++ headBrick p

def outer (x : Rite) : B094.Affix :=
  if x.base.word = "aśvin" then .aN
  else if x.base.word = "mūrdhan" ∧ "vayas" ∈ x.words then .matup
  else .yat

-- connects: Panini.Whole.VedicName | Panini.Certified.Fitness | brick_iff | A genuine inner matup is deleted once and the outer grant is determined by the selected word and the rest of the same mantra.
theorem brick_iff (x : Rite) (l : Layer) :
    l ∈ layers x ↔ Ritual x ∧ l = ⟨⟨x.base.word,[outer x]⟩,some .matup⟩ := by
  simp only [layers,List.mem_append,issued exactBrick,issued exactTwins,issued exactHead,
    genericSpec,twinsSpec,headSpec,frame_iff,Outer]
  change ((Ritual x ∧ x.base.word ≠ "aśvin" ∧ (x.base.word ≠ "mūrdhan" ∨ "vayas" ∉ x.words) ∧
         l = ⟨⟨x.base.word,[.yat]⟩,some .matup⟩) ∨
        (Ritual x ∧ x.base.word = "aśvin" ∧ l = ⟨⟨x.base.word,[.aN]⟩,some .matup⟩)) ∨
        (Ritual x ∧ x.base.word = "mūrdhan" ∧ "vayas" ∈ x.words ∧
         l = ⟨⟨x.base.word,[.matup]⟩,some .matup⟩) ↔ _
  by_cases ha : x.base.word = "aśvin"
  · simp [ha,outer]
  · by_cases hm : x.base.word = "mūrdhan" <;>
      by_cases hv : "vayas" ∈ x.words <;> simp [ha,hm,hv,outer]

theorem brick_progress (x : Rite) : Ritual x ↔ layers x ≠ [] := by
  constructor
  · intro h
    exact List.ne_nil_of_mem ((brick_iff x _).mpr ⟨h,rfl⟩)
  · intro h
    cases e : layers x with
    | nil => exact False.elim (h e)
    | cons l ls => exact ((brick_iff x l).mp (by rw [e]; simp)).1

def rite : Rite :=
  {base := hymn "mūrdhan" .nom,words := ["mūrdhan","vayas","aśvin"],index := 0}

example : layers rite = [onBrick "mūrdhan" .matup] := by decide
example : layers {rite with words := ["mūrdhan"]} = [onBrick "mūrdhan" .yat] := by decide
example : layers {rite with base := hymn "aśvin" .nom,index := 2} = [onBrick "aśvin" .aN] := by decide
example : layers {rite with index := 2} = [] := by decide
example : layers {rite with medium := .invocation} = [] := by decide
example : layers {rite with aspect := .incidental} = [] := by decide

/-! ## Other readings, 4.4.120–124, 131–136 and 141–144

Use VedicName's actual item, target, possession edges and aspect. A fact
relates the item to the target, so an unrelated owner's property or
another object's classification cannot license this derivation. A magic
classification by itself is insufficient. Number belongs to the source
in these paraphrases. In the own-sense construction the two independent
semantic IDs are compared, without requiring identical token IDs.

For bhaga we require exactly the two analysed members and their normalized
joint form. We take yal as in Fitness and the Nyāsa discussion, retaining
kha beside it. The printed yat gloss at 132 is outside this reading.
For sahasra we compute the competing possessive menu before the Vedic
specialization. The comparison on the instrumental is a separate ground.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.120.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.121.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.122.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.124.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.4.131.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.132.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.133.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.136.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.143.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.144.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/

The output retains the source inventory along with each technical suffix.
We stop before gender, accent and inflection. The readings of 128–130 and
137–140 in VedicName are excluded. No supplementary svārtha of vasu.
-/

inductive Link where
  | share | activity | meansOfSlaying | praise | owns
  | made | prepared | equivalent | produces | state
  deriving DecidableEq

structure Analysis where
  scene : VedicName.Scene
  facts : List (Nat × Link × Nat) := []
  magic : List Nat := []
  number : Count := .one
  senses : Nat × Nat := (0,1)
  first : Option String := none
  strength : Bool := false
  fortune : String := ""

def b (x : Analysis) := x.scene.base

def matched (x : Analysis) (e : Link) :=
  x.facts.contains (x.scene.item,e,x.scene.target)

def Connected (x : Analysis) (e : Link) :=
  (x.scene.item,e,x.scene.target) ∈ x.facts

def bundle (x : Analysis) : Fitness.Possession :=
  {VedicName.bearerInput x.scene with
    firstMember := x.first, strength := x.strength, fortune := x.fortune}

def coherent (x : Analysis) :=
  (x.first == some "veśas" && (b x).word == "veśobhaga") ||
  (x.first == some "yaśas" && (b x).word == "yaśobhaga")

def Coherent (x : Analysis) :=
  (x.first = some "veśas" ∧ (b x).word = "veśobhaga") ∨
  (x.first = some "yaśas" ∧ (b x).word = "yaśobhaga")

def priorMenu (x : Analysis) :=
  [B107.Operation.matup,.ini,.an].filter fun a =>
    Certified.Possession.offer (Certified.Possession.pairMenu true)
      ⟨VedicName.support x.scene,(b x).word,a⟩

theorem appropriate (x : Analysis) :
    Certified.Possession.Appropriate (VedicName.support x.scene) ↔
      VedicName.Standing x.scene := by
  rw [← VedicName.standing,VedicName.matup,Certified.Possession.exactMatup.iff_spec]
  exact ⟨fun h => ⟨h,rfl⟩,fun h => h.1⟩

theorem paired (x : Analysis) :
    .ini ∈ priorMenu x ↔ VedicName.Standing x.scene ∧ (b x).word = "sahasra" := by
  simp only [priorMenu,List.mem_filter,Certified.Possession.exactBoth.iff_spec,
    Certified.Possession.scope,appropriate,Certified.Possession.pairSpec]
  simp

def possessions (x : Analysis) :=
  let p := bundle x
  give (VedicName.matup x.scene)
    (give (coherent x)
       (possess fortune [.yal] p ++ (possess fortune [.yal,.kha] p).filter (· == .kha)) ++
     give ((priorMenu x).contains .ini && (b x).lastMember.isNone && x.first.isNone)
       (possess (fun y => y.base.word == "sahasra") [.gha] p))

def Wealth (x : Analysis) (a : B094.Affix) :=
  VedicName.Standing x.scene ∧ Vedic .nom (b x) ∧
   ((Coherent x ∧ Fortune (bundle x) ∧ (a = .yal ∨ a = .kha)) ∨
    ((b x).word = "sahasra" ∧ (b x).lastMember = none ∧ x.first = none ∧ a = .gha))

-- connects: Panini.Certified.Possession | Panini.Certified.Fitness | possessions_iff | An actual matup grant opens the compound alternatives and the paired ini proposal identifies the single sahasra overridden by gha.
-- connects: Panini.Whole.VedicName | Panini.Certified.Fitness | possessions_iff | The bearer relation and compound analysis are checked on one source, with both suffixes retained for each bhaga compound.
theorem possessions_iff (x : Analysis) (a : B094.Affix) :
    a ∈ possessions x ↔ Wealth x a := by
  simp only [possessions,give_iff,List.mem_append,List.mem_filter,issued exactFortune,
    issued exactFortuneChoices,issued exactMultitude,fortuneSpec,fortuneBothSpec,
    multitudeSpec,VedicName.standing,List.contains_iff_mem,paired,Bool.and_eq_true,
    Option.isNone_iff_eq_none,beq_iff_eq,Wealth]
  refine and_congr_right fun h => ?_
  have pos : Possessive (bundle x) ↔ Vedic .nom (b x) := by
    simp [Possessive,bundle,VedicName.bearerInput,VedicName.related_iff,h.2.2.1,h.2.1,b]
  have code : coherent x ↔ Coherent x := by simp [coherent,Coherent]
  have w : (bundle x).base.word = (b x).word := rfl
  simp only [pos,h,code,w,true_and]
  constructor
  · rintro (⟨hc,⟨hv,hf,ha⟩ | ⟨⟨hv,hf,_⟩,ha⟩⟩ | ⟨⟨⟨hw,hl⟩,hi⟩,hv,_,ha⟩)
    · exact ⟨hv,.inl ⟨hc,hf,.inl ha⟩⟩
    · exact ⟨hv,.inl ⟨hc,hf,.inr ha⟩⟩
    · exact ⟨hv,.inr ⟨hw,hl,hi,ha⟩⟩
  · rintro ⟨hv,⟨hc,hf,ha | ha⟩ | ⟨hw,hl,hi,ha⟩⟩
    · exact .inl ⟨hc,.inl ⟨hv,hf,ha⟩⟩
    · exact .inl ⟨hc,.inr ⟨⟨hv,hf,.inr ha⟩,ha⟩⟩
    · exact .inr ⟨⟨⟨hw,hl⟩,hi⟩,hv,hw,ha⟩

/-- The same evidence reconstructs the displaced alternatives. -/
theorem displaced (x : Analysis) (h : B094.Affix.gha ∈ possessions x)
    (a : B107.Operation) :
    a ∈ priorMenu x ↔ a = .matup ∨ a = .ini ∨ a = .an := by
  obtain ⟨hp,_,hw⟩ := (possessions_iff _ _).mp h
  have hs : (b x).word = "sahasra" := by
    rcases hw with ⟨_,_,ha⟩ | ⟨e,_⟩
    · simp at ha
    · exact e
  simp only [priorMenu,List.mem_filter,Certified.Possession.exactBoth.iff_spec,
    Certified.Possession.scope,appropriate,Certified.Possession.pairSpec,hp,hs]
  simp [or_comm,or_left_comm,or_assoc]

inductive Mark where
  | first (a : B094.Affix)
  | last (a : B095.Affix)
  deriving DecidableEq

def focus (x : Analysis) (s : B094.Sense) : VedicWord := ⟨b x,s,x.number⟩

def proposal (x : Analysis) : Link → List Mark
  | .share => (envoy (focus x .share)).map .first
  | .activity => (envoy (focus x .activity)).map .first
  | .meansOfSlaying => (slaying (focus x .meansOfSlaying)).map .first
  | .praise => (praise (focus x .praise)).map .first
  | .owns =>
    let m := x.magic.contains x.scene.target
    let y := focus x (.property m)
    (property false y ++ property true y).map .first
  | .made => (previous (focus x .made)).map .first
  | .prepared => (water (focus x .prepared)).map .first
  | .equivalent => (thousand (focus x .equal)).map .first
  | .produces => (wellBeing .maker (b x,.maker)).map .last
  | .state => (wellBeing .state (b x,.state)).map .last

def Basis (x : Analysis) (m : Mark) : Link → Prop
  | .share | .activity => Vedic .gen (b x) ∧ (b x).word = "dūta" ∧ m = .first .yat
  | .meansOfSlaying => Vedic .gen (b x) ∧
      ((b x).word = "rakṣas" ∨ (b x).word = "yātu") ∧ x.number = .many ∧ m = .first .yat
  | .praise => Vedic .gen (b x) ∧
      ((b x).word = "revatī" ∨ (b x).word = "jagatī" ∨ (b x).word = "haviṣyā") ∧ m = .first .yat
  | .owns => Vedic .gen (b x) ∧ (b x).word = "asura" ∧
      ((x.scene.target ∉ x.magic ∧ m = .first .yat) ∨
       (x.scene.target ∈ x.magic ∧ m = .first .aN))
  | .made => Vedic .ins (b x) ∧ (b x).word = "pūrva" ∧ x.number = .many ∧
      (m = .first .ina ∨ m = .first .ya ∨ m = .first .kha)
  | .prepared => Vedic .ins (b x) ∧ (b x).word = "ap" ∧ x.number = .many ∧ m = .first .yat
  | .equivalent => Vedic .ins (b x) ∧ (b x).word = "sahasra" ∧ x.number = .one ∧ m = .first .gha
  | .produces | .state => Vedic .gen (b x) ∧ GoodTerm (b x) ∧ m = .last .tatil

theorem basis_iff (x : Analysis) (e : Link) (m : Mark) :
    m ∈ proposal x e ↔ Basis x m e := by
  cases e <;> cases m <;>
    simp only [proposal,Basis,List.mem_map,List.mem_append,issued exactEnvoy,
      issued exactSlaying,issued exactPraise,issued exactProperty,issued exactMagic,
      issued exactAncestors,issued exactWater,issued exactThousand,issued exactMaker,
      issued exactState,envoySpec,slayingSpec,praiseSpec,propertySpec,magicSpec,
      previousSpec,waterSpec,thousandSpec,makerSpec,stateSpec,focus] <;>
    simp [Bool.eq_false_iff] <;>
    by_cases h : x.scene.target ∈ x.magic <;> simp [h]

inductive Reading where
  | related (e : Link)
  | bearing
  | unchanged
  deriving DecidableEq

def terms (x : Analysis) : Reading → List Mark
  | .related e => give (matched x e) (proposal x e)
  | .bearing => (possessions x).map .first
  | .unchanged =>
    let y : SameSense := ⟨b x,x.senses.1,x.senses.2⟩
    (Fitness.self ["nakṣatra"] .gha y ++ Fitness.self ["sarva","deva"] .tatil y).map .last

def Granted (x : Analysis) (m : Mark) : Reading → Prop
  | .related e => Connected x e ∧ Basis x m e
  | .bearing => ∃ a, Wealth x a ∧ m = .first a
  | .unchanged => Vedic .citation (b x) ∧ x.senses.1 = x.senses.2 ∧
      (((b x).word = "nakṣatra" ∧ m = .last .gha) ∨
       (((b x).word = "sarva" ∨ (b x).word = "deva") ∧ m = .last .tatil))

theorem terms_iff (x : Analysis) (r : Reading) (m : Mark) :
    m ∈ terms x r ↔ Granted x m r := by
  cases r with
  | related e => simp [terms,give_iff,matched,Connected,basis_iff,Granted]
  | bearing =>
    simp only [terms,List.mem_map,possessions_iff,Granted]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  | unchanged =>
    cases m <;>
      simp [terms,List.mem_map,issued exactStar,issued exactAll,starSpec,allSpec,Granted,
        ← and_or_left]

def readings : List Reading :=
  [.related .share,.related .activity,.related .meansOfSlaying,.related .praise,
   .related .owns,.bearing,.related .made,.related .prepared,.related .equivalent,
   .unchanged,.related .produces,.related .state]

theorem enumerated (r : Reading) : r ∈ readings := by
  cases r with
  | related e => cases e <;> decide
  | _ => decide

/-- What has to be established about the source before any suffix is known.
The māyā distinction determines the result but never cancels ownership. -/
def Source (x : Analysis) : Link → Prop
  | .share | .activity => Vedic .gen (b x) ∧ (b x).word = "dūta"
  | .meansOfSlaying => Vedic .gen (b x) ∧
      ((b x).word = "rakṣas" ∨ (b x).word = "yātu") ∧ x.number = .many
  | .praise => Vedic .gen (b x) ∧
      ((b x).word = "revatī" ∨ (b x).word = "jagatī" ∨ (b x).word = "haviṣyā")
  | .owns => Vedic .gen (b x) ∧ (b x).word = "asura"
  | .made => Vedic .ins (b x) ∧ (b x).word = "pūrva" ∧ x.number = .many
  | .prepared => Vedic .ins (b x) ∧ (b x).word = "ap" ∧ x.number = .many
  | .equivalent => Vedic .ins (b x) ∧ (b x).word = "sahasra" ∧ x.number = .one
  | .produces | .state => Vedic .gen (b x) ∧ GoodTerm (b x)

def Eligible (x : Analysis) : Reading → Prop
  | .related e => Connected x e ∧ Source x e
  | .bearing => VedicName.Standing x.scene ∧ Vedic .nom (b x) ∧
      ((Coherent x ∧ Fortune (bundle x)) ∨
        ((b x).word = "sahasra" ∧ (b x).lastMember = none ∧ x.first = none))
  | .unchanged => Vedic .citation (b x) ∧ x.senses.1 = x.senses.2 ∧
      ((b x).word = "nakṣatra" ∨ (b x).word = "sarva" ∨ (b x).word = "deva")

theorem admission (x : Analysis) (r : Reading) :
    Eligible x r ↔ ∃ m, Granted x m r := by
  cases r with
  | related e =>
    cases e <;> simp [Granted,Eligible,Basis,Source,exists_and_left,exists_or] <;>
      by_cases h : x.scene.target ∈ x.magic <;> simp [h]
  | bearing =>
    have reduce : (∃ m : Mark, ∃ a, Wealth x a ∧ m = .first a) ↔ ∃ a, Wealth x a :=
      ⟨fun ⟨_,a,h,_⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨_,a,h,rfl⟩⟩
    rw [show (∃ m, Granted x m .bearing) ↔ _ from reduce]
    simp [Eligible,Wealth,exists_and_left,exists_or]
  | unchanged => simp [Eligible,Granted,exists_and_left,exists_or]

def names : Pass Analysis Reading (String × Mark) where
  accepts x := ∃ r, Eligible x r
  allows x r p := p.1 = (b x).word ∧ Granted x p.2 r
  run x := readings.flatMap fun r => (terms x r).map fun a => (r,(b x).word,a)
  checked := by
    rintro x r ⟨w,a⟩
    simp only [List.mem_flatMap,List.mem_map,terms_iff,enumerated,true_and,Prod.mk.injEq]
    constructor
    · rintro ⟨_,_,h,rfl,hw,rfl⟩
      exact ⟨hw.symm,h⟩
    · rintro ⟨rfl,h⟩
      exact ⟨r,a,h,rfl,rfl,rfl⟩
  progress := by
    intro x
    simp [admission]

-- connects: Panini.Whole.VedicName | Panini.Certified.Fitness | complete | Resolve possessive, instrumental, genitive and own-sense grounds on the same analysis and recover every surviving marked alternative.
theorem complete (x : Analysis) (r : Reading) (w : String) (m : Mark) :
    (r,w,m) ∈ names.run x ↔ w = (b x).word ∧ Granted x m r := names.checked x r (w,m)

theorem productive (x : Analysis) :
    (∃ r, Eligible x r) ↔ names.run x ≠ [] := names.productive x

theorem every_reading (x : Analysis) (r : Reading) :
    Eligible x r ↔ ∃ m, (r,(b x).word,m) ∈ names.run x := by
  simp [complete,admission]

/-- Twelve readings checked, with no retry or search-depth cutoff.
All token, fact and lexical traversals recurse on finite lists.
There are two finite passes for places. Each brick name uses the
same count and index in three disjoint outer grants. -/
theorem search_bound : readings.length = 12 ∧ inventory.length = 14 := by decide

/-- Equal and possessive sahasra have the same marker, but cannot be
recovered simultaneously for one fixed case analysis. -/
theorem incompatible (x : Analysis) (w : String) (a c : Mark)
    (h : (.related .equivalent,w,a) ∈ names.run x) :
    (.bearing,w,c) ∉ names.run x := by
  intro k
  obtain ⟨_,_,hv,_⟩ := (complete _ _ _ _).mp h
  obtain ⟨_,_,⟨_,hn,_⟩,_⟩ := (complete _ _ _ _).mp k
  exact (by decide : B092.Case.ins ≠ .nom) (hv.2.2.symm.trans hn.2.2)

theorem second_reading (x : Analysis) (w : String) (m : Mark) :
    ((.related .produces,w,m) ∈ names.run x ∧ (.related .state,w,m) ∈ names.run x) ↔
      w = (b x).word ∧ Connected x .produces ∧ Connected x .state ∧
      Vedic .gen (b x) ∧ GoodTerm (b x) ∧ m = .last .tatil := by
  simp only [complete,Granted,Basis]
  constructor
  · rintro ⟨⟨hw,hp,h⟩,_,hs,_⟩
    exact ⟨hw,hp,hs,h⟩
  · rintro ⟨hw,hp,hs,h⟩
    exact ⟨⟨hw,hp,h⟩,hw,hs,h⟩

def sample (w : String) (c : B092.Case) : Analysis :=
  {scene := {base := hymn w c,item := 0,target := 1,edges := [(0,.present,1)]}
   facts := [(0,.share,1),(0,.activity,1),(0,.owns,1),(0,.equivalent,1),
             (0,.made,1),(0,.produces,1),(0,.state,1)]}

example : names.run (sample "dūta" .gen) =
    [(.related .share,"dūta",.first .yat),(.related .activity,"dūta",.first .yat)] := by decide
example : names.run {sample "rakṣas" .gen with facts := [(0,.meansOfSlaying,1)],number := .many} =
    [(.related .meansOfSlaying,"rakṣas",.first .yat)] := by decide
example : names.run {sample "rakṣas" .gen with facts := [(0,.meansOfSlaying,1)],number := .two} =
    [] := by decide
example : names.run {sample "jagatī" .gen with facts := [(0,.praise,1)]} =
    [(.related .praise,"jagatī",.first .yat)] := by decide
example : names.run {sample "asura" .gen with magic := [2]} =
    [(.related .owns,"asura",.first .yat)] := by decide
example : names.run {sample "asura" .gen with magic := [1]} =
    [(.related .owns,"asura",.first .aN)] := by decide
example : names.run {sample "asura" .gen with magic := [1],facts := [(2,.owns,1)]} = [] := by decide
example : names.run (sample "pūrva" .ins) = [] := by decide
example : (terms {sample "pūrva" .ins with number := .many} (.related .made)) =
    [.first .ina,.first .ya,.first .kha] := by decide
example : names.run {sample "ap" .ins with number := .many,facts := [(0,.prepared,1)]} =
    [(.related .prepared,"ap",.first .yat)] := by decide
example : names.run {sample "ap" .ins with number := .many} = [] := by decide
example : names.run (sample "sahasra" .nom) = [(.bearing,"sahasra",.first .gha)] := by decide
example : names.run (sample "sahasra" .ins) =
    [(.related .equivalent,"sahasra",.first .gha)] := by decide
example : names.run {sample "sahasra" .ins with number := .two} = [] := by decide
example : names.run {sample "nakṣatra" .citation with senses := (7,7)} =
    [(.unchanged,"nakṣatra",.last .gha)] := by decide
example : names.run (sample "nakṣatra" .citation) = [] := by decide
example : names.run {sample "deva" .citation with senses := (4,4)} =
    [(.unchanged,"deva",.last .tatil)] := by decide
example : names.run {sample "sarvadeva" .citation with senses := (4,4)} = [] := by decide
example : names.run (sample "śam" .gen) =
    [(.related .produces,"śam",.last .tatil),(.related .state,"śam",.last .tatil)] := by decide

def wealthSample : Analysis :=
  {scene := {base := glory.base,item := 0,target := 1,edges := [(0,.present,1)]}
   first := some "yaśas",fortune := "śrī"}

example : terms wealthSample .bearing = [.first .yal,.first .kha] := by decide
example : terms {wealthSample with first := some "veśas",strength := true} .bearing = [] := by decide
example : names.run {wealthSample with scene := {wealthSample.scene with target := 2}} = [] := by decide

end Panini.Whole.VedicCurrent
