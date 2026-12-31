import Panini.Certified.CompoundSuffixes
import Panini.Certified.FinalConsonants
import Panini.Certified.ConsonantChoice
import Panini.Certified.ItMarkers
import Panini.Certified.Interpretation
import Panini.Grammar.Phonemes
import Panini.Whole.Nominal

/-!
# Extent of a result, independent lexical kan and nominal inflection

Scope is one-word expressions for an already analysed result of bhid
(splitting), kṛ or lū. The source is in direct contact with kta, without
iṭ, and has the ordinary short-a declension. We check the outermost
derivational layer. We assume these root readings, the other facts of
the prior kta formation, an assigned case, a valid gender in that
paradigm, and an exhaustive partition into equal units. A true unit is
affected. The count of referents is independent of the number of units.
A half expression is restricted here to exact halves. No claim about
looser usage, the lexical fragment bhitta, or general compound formation.

In this projection an unmarked partial result needs an overt derivative.
The unextended phrase alternative of 5.4.4 is outside the one-word
interface. A full bare participle is retained. An already expressed half
leaves the modified participle alone, including against a fresh svārtha
kan. Of the yāvādi entries only lūna in the animal sense is in this
lexicon. Its extension can therefore survive *full* coverage. On overlap
we count one morphological choice, irrespective of the number of grounds.
The lexical key is an identity, never a phonetic condition read off a
later Tripādī output. A separate realization computes the kta spelling.
The proof relates both to the same root. No global ordering claim.

Kāśikā and Nyāsa, on extent, explicit half and the animal condition
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.29.htm
On the niṣṭhā contact, the first lvādi entry, and the excluded fragment
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.42.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.44.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.59.htm
-/

namespace Panini.Whole.DerivativeKa
open Certified Batch
open Interpretation (Layer)

inductive Root where
  | bhid | kr | lu
  deriving DecidableEq

def citation : Root → String
  | .bhid => "bhinna"
  | .kr => "kṛta"
  | .lu => "lūna"

inductive Modifier where
  | absent | sami | ardha | nema
  deriving DecidableEq

def left : Modifier → String
  | .absent => ""
  | .sami => "sāmi"
  | .ardha => "ardha"
  | .nema => "nema"

structure Request where
  root : Root
  units : List Bool
  layers : List Layer := [.primary "kta"]
  modifier : Modifier := .absent
  animal : Bool := false
  source : Nat := 0
  target : Nat := 0
  gender : Grammar.Paradigm.Gender := .masc
  cas : B063.Case := .nom
  count : Nat := 1

inductive Extension where
  | bare | kan
  deriving DecidableEq

def Eligible (x : Request) : Prop :=
  x.target = x.source ∧ 0 < x.count ∧
  (∃ prior, x.layers = prior ++ [.primary "kta"]) ∧ true ∈ x.units ∧
  (x.modifier ≠ .absent → x.units.count true = x.units.count false)

def Lexical (x : Request) : Prop := x.root = .lu ∧ x.animal = true

def Licit (x : Request) (t : Extension) : Prop :=
  Eligible x ∧
    ((t = .bare ∧ (x.modifier ≠ .absent ∨ false ∉ x.units)) ∨
     (t = .kan ∧ x.modifier = .absent ∧ (false ∈ x.units ∨ Lexical x)))

def kta (x : Request) := x.layers.getLast? == some (.primary "kta")

def accept (x : Request) : Bool :=
  x.source == x.target && decide (0 < x.count) && kta x &&
    decide (0 < x.units.count true) &&
    (x.modifier == .absent || x.units.count true == x.units.count false)

theorem accept_iff (x : Request) : accept x = true ↔ Eligible x := by
  simp only [accept, Eligible, kta, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.getLast?_eq_some_iff, List.count_pos_iff, and_assoc,
    eq_comm (a := x.source)]
  by_cases m : x.modifier = .absent <;> simp [m]

/-- Encode the two disjoint kinds of unit in a common measure. -/
def dataFor (x : Request) : CompoundSuffixes.Input :=
  {key := citation x.root, original := x.source, intended := x.target,
   domain := if x.animal then .animal else .other,
   kta := kta x, affected := x.units.count true,
   total := x.units.count true + x.units.count false,
   upapada := if x.modifier = .absent then none else some .half}

def offer (x : Request) : CompoundSuffixes.Query :=
  ⟨dataFor x,.attach (citation x.root) .kan⟩

section
open Certified.CompoundSuffixes

def portionKan (x : Request) := give partialResult .kan Input.key (offer x)
def animalKan (x : Request) := give yava .kan Input.key (offer x)
def veto (x : Request) := removeKan ⟨dataFor x,.unextended⟩

theorem isKta {x : Request} (h : Eligible x) : kta x = true :=
  beq_iff_eq.mpr (List.getLast?_eq_some_iff.mpr h.2.2.1)

theorem veto_iff {x : Request} (h : Eligible x) :
    veto x = true ↔ x.modifier ≠ .absent := by
  rw [veto,exactHalf.iff_spec]
  by_cases m : x.modifier = .absent <;>
    simp [removeSpec, Same, dataFor, h.1, isKta h, m]

theorem portion_iff {x : Request} (h : Eligible x) :
    portionKan x = true ↔ x.modifier = .absent ∧ false ∈ x.units := by
  rw [portionKan,exactPartial.iff_spec,partialSpec,← portion]
  have positive : x.units.count true ≠ 0 :=
    Nat.ne_of_gt (List.count_pos_iff.mpr h.2.2.2.1)
  by_cases m : x.modifier = .absent <;>
    simp [offer,Same,May,dataFor,h.1,isKta h,positive,m,List.count_pos_iff]

theorem yava_iff (x : Request) : Yavadi (dataFor x) ↔ Lexical x := by
  cases r : x.root <;> cases a : x.animal <;>
    simp [Yavadi,yavaFree,dataFor,citation,Lexical,r,a]

theorem animal_iff {x : Request} (h : Eligible x) :
    animalKan x = true ↔ Lexical x := by
  rw [animalKan,exactYava.iff_spec,yavaSpec]
  change Same (dataFor x) ∧ Yavadi (dataFor x) ∧ _ ↔ _
  rw [yava_iff]
  exact ⟨fun e => e.2.1,fun e => ⟨h.1,e,.inl rfl⟩⟩
end

/-- The removal test acts before any independent own-sense offer.
Where the partial-result test succeeds its single word already has kan. -/
def choose (x : Request) : List Extension :=
  if accept x then
    if veto x then [.bare]
    else if portionKan x then [.kan]
    else if animalKan x then [.bare,.kan] else [.bare]
  else []

theorem choose_iff (x : Request) (t : Extension) :
    t ∈ choose x ↔ Licit x t := by
  by_cases h : Eligible x
  · by_cases m : x.modifier = .absent
    · by_cases u : false ∈ x.units <;> by_cases l : Lexical x <;>
        simp [choose,accept_iff,veto_iff h,portion_iff h,animal_iff h,Licit,h,m,u,l]
    · simp [choose,accept_iff,veto_iff h,Licit,h,m]
  · simp [choose,accept_iff,Licit,h]

theorem choice_bound (x : Request) :
    (choose x).Nodup ∧ (choose x).length ≤ 2 := by
  unfold choose
  repeat' split
  all_goals decide

theorem full_exception (x : Request) (h : Eligible x) (m : x.modifier = .absent)
    (all : false ∉ x.units) :
    choose x = [.bare,.kan] ↔ x.root = .lu ∧ x.animal = true := by
  simp [choose,accept_iff,veto_iff h,portion_iff h,animal_iff h,h,m,all,Lexical]

/-! ## Realization of the direct kta base and of kan -/

def contact : Root → FinalConsonants.Frame
  | .bhid => {key := "Bid", lead := ['B','i'], last := 'd', meanings := [.splitting]}
  | .kr => {key := "kf", lead := ['k'], last := 'f'}
  | .lu => {key := "lU", lead := ['l'], last := 'U'}

def luEntry : ConsonantChoice.Entry :=
  {gana := 9,number := 16,ending := .kta,out := .n}

def nasal (r : Root) :=
  FinalConsonants.realize (contact r) .kta 'n'

def changed (r : Root) :=
  FinalConsonants.test (FinalConsonants.operations .contact) ⟨contact r,nasal r⟩

def realize (r : Root) : String :=
  let applyN := changed r || (r == .lu && ConsonantChoice.lvadi luEntry)
  let phones := if applyN then nasal r else FinalConsonants.realize (contact r) .kta 't'
  (Grammar.Phonemes.slpToIAST? (String.mk phones)).getD ""

theorem contact_iff (r : Root) : changed r = true ↔ r = .bhid := by
  rw [changed,FinalConsonants.exactContact.iff_spec]
  cases r <;> simp [FinalConsonants.prescription,FinalConsonants.authorized,
    FinalConsonants.contactForm,contact,nasal,FinalConsonants.realize,B188.Nistha.tail]

theorem realized (r : Root) : realize r = citation r := by
  have lu : ConsonantChoice.lvadi luEntry = true :=
    (ConsonantChoice.exactLvadi.iff_spec _).mpr
      ⟨rfl,by decide,by decide,.inl rfl,rfl,rfl,rfl⟩
  simp only [realize,Bool.or_eq_true,Bool.and_eq_true,contact_iff,lu,beq_iff_eq]
  cases r <;> decide +kernel

namespace Exponent
open B008 ItMarkers

def k := Phone.c (.stop .velar .voiceless)
def n := Phone.c (.stop .dental .nasal)
def taught := [k,oral .a,n]
def initial : Site := ⟨.affix true false,taught,0,[k],.mark,.other⟩
def finalN : Site := ⟨.affix true false,taught,2,[n],.mark,.other⟩
def removal : Deletion :=
  ⟨(analyse (.affix true false) taught).map block,surface (.affix true false) taught⟩

def exponent :=
  if !affixStart lashaku initial && atEnd .mark finalN && erase removal then
    String.mk (removal.output.map (fun p => if p = k then 'k' else if p = oral .a then 'a' else '?'))
  else ""

theorem kan : exponent = "ka" := by
  have hk : ¬ startSpec lashakuSpec initial := by rw [← exactLashaku.iff_spec]; decide
  have hn : finalSpec finalN := (exactFinal.iff_spec _).mp rfl
  have hd : deletionSpec removal := (exactDeletion.iff_spec _).mp rfl
  simp only [exponent,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    exactLashaku.iff_spec,exactFinal.iff_spec,exactDeletion.iff_spec,hk,hn,hd,
    not_false_eq_true,and_self,if_true]
  rfl

end Exponent

/-! ## Every licensed choice reaches the nominal grammar -/

def emit (x : Request) (t : Extension) : Nominal.Request :=
  ⟨left x.modifier ++ realize x.root ++ (if t = .kan then Exponent.exponent else ""),
    x.gender,x.cas,x.count⟩

def requested (x : Request) (t : Extension) : Nominal.Request :=
  ⟨left x.modifier ++ citation x.root ++ (if t = .kan then "ka" else ""),
    x.gender,x.cas,x.count⟩

theorem spelled (x : Request) (t : Extension) : emit x t = requested x t := by
  simp only [emit,requested,realized,Exponent.kan]

theorem supported (x : Request) (t : Extension) :
    ∃ b, Nominal.BaseOf (requested x t).stem b := by
  refine ⟨(requested x t).stem.dropRight 1,?_⟩
  rw [← Nominal.parse_iff]
  simp only [requested]
  cases x.modifier <;> cases x.root <;> cases t <;> decide

def stems : Pass Request Extension Nominal.Request where
  accepts := Eligible
  allows x t m := Licit x t ∧ m = requested x t
  run x := (choose x).map fun t => (t,emit x t)
  checked x t m := by
    simp [List.mem_map,choose_iff,spelled,eq_comm (a := m)]
    constructor
    · rintro ⟨_,a,rfl,b⟩
      exact ⟨a,b⟩
    · rintro ⟨a,b⟩
      exact ⟨t,a,rfl,b⟩
  progress x := by
    constructor
    · intro h
      by_cases a : x.modifier = .absent
      · by_cases u : false ∈ x.units
        · exact ⟨.kan,_,⟨h,.inr ⟨rfl,a,.inl u⟩⟩,rfl⟩
        · exact ⟨.bare,_,⟨h,.inl ⟨rfl,.inr u⟩⟩,rfl⟩
      · exact ⟨.bare,_,⟨h,.inl ⟨rfl,.inl a⟩⟩,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h.1

theorem safe : stems.Feeds (Nominal.grammar false) := by
  rintro x t m ⟨h,rfl⟩
  exact ⟨supported x t,h.1.2.1⟩

def grammar := stems.chain (Nominal.grammar false) safe

/-- The checked path includes the actual input to the inflector and its
entire history, including the case-number slot and the conflict outcome. -/
def Derives (x : Request) (t : Extension) (m : Nominal.Request)
    (h : Nominal.History) (w : String) : Prop :=
  (Licit x t ∧ m = requested x t) ∧ Nominal.Licenses m h w

-- connects: Panini.Certified.CompoundSuffixes | Panini.Whole.Nominal | sound_complete | Partial coverage, the half veto and the independent animal licence determine the entire set of inflected histories.
-- connects: Panini.Certified.FinalConsonants | Panini.Certified.ConsonantChoice | sound_complete | Realize the same direct kta contact with double n for bhid, single n for lū or t for kṛ in the stem handed to inflection.
-- connects: Panini.Certified.ItMarkers | Panini.Whole.Nominal | sound_complete | Erase the n of the selected kan, keeping the taddhita initial k before the short-a declension.
theorem sound_complete (x : Request) (t : Extension) (m : Nominal.Request)
    (h : Nominal.History) (w : String) :
    ((t,m,h),w) ∈ grammar.run x ↔ Derives x t m h w :=
  grammar.checked x (t,m,h) w

theorem words (x : Request) (w : String) :
    w ∈ grammar.outputs x ↔
      ∃ t, Licit x t ∧ ∃ h, Nominal.Licenses (requested x t) h w := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨⟨t,m,h⟩,⟨a,e⟩,b⟩
    change m = requested x t at e
    subst m
    exact ⟨t,a,h,b⟩
  · rintro ⟨t,a,h,b⟩
    exact ⟨(t,_,h),⟨a,rfl⟩,b⟩

theorem progress (x : Request) : grammar.run x ≠ [] ↔ Eligible x :=
  (grammar.productive x).symm

theorem continues (x : Request) (t : Extension) (a : Licit x t) :
    ∃ h w, ((t,requested x t,h),w) ∈ grammar.run x :=
  stems.continues _ safe ((stems.checked x t _).mpr ⟨a,rfl⟩)

/-- All scans are structural on finite lists, followed by one
nonrecursive choice and the terminating nominal pass. Each chosen
stem has two histories exactly in the singular ablative. -/
theorem multiplicity (x : Request) :
    (grammar.run x).length =
      (choose x).length * (if x.cas = .abl ∧ x.count = 1 then 2 else 1) := by
  let q := Nominal.grammar false
  let k := if x.cas = .abl ∧ x.count = 1 then 2 else 1
  have single (t : Extension) (a : t ∈ choose x) :
      (q.outputs (emit x t)).length = k := by
    have p := ((choose_iff x t).mp a).1.2.1
    obtain ⟨b,hb⟩ := supported x t
    obtain ⟨n,hn⟩ : ∃ n, Nominal.Numbered x.count n := by
      by_cases e : x.count = 1
      · exact ⟨.sg,e⟩
      by_cases f : x.count = 2
      · exact ⟨.du,f⟩
      exact ⟨.pl,show 3 ≤ x.count by omega⟩
    rw [spelled,Pass.outputs,List.length_map]
    change ((Nominal.grammar false).run _).length = _
    rw [Nominal.multiplicity false (requested x t) b n hb hn]
    change (if x.cas = .abl ∧ n = .sg then 2 else 1) = k
    have eq : n = .sg ↔ x.count = 1 := by
      cases n <;> simp [Nominal.Numbered] at hn ⊢ <;> omega
    simp only [eq,k]
  have each (ts : List Extension) (ok : ∀ t ∈ ts, t ∈ choose x) :
      (ts.flatMap fun t => q.outputs (emit x t)).length = ts.length * k := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [List.flatMap_cons,List.length_append,single t (ok _ List.mem_cons_self),
        ih (fun u hu => ok u (List.mem_cons_of_mem _ hu)),List.length_cons,Nat.succ_mul]
      exact Nat.add_comm _ _
  rw [← List.length_map (f := Prod.snd),← Pass.outputs,grammar,Pass.outputs_chain]
  change (((choose x).map fun t => (t,emit x t)).map Prod.snd |>.flatMap q.outputs).length = _
  simp only [List.map_map,List.flatMap_map,Function.comp_def]
  exact each (choose x) (fun _ h => h)

theorem bound (x : Request) : (grammar.run x).length ≤ 4 := by
  rw [multiplicity]
  have h := (choice_bound x).2
  split <;> omega

/-! ## Worked words and near misses -/

def splitPot : Request := {root := .bhid, units := [true,false,true], gender := .neuter}
def halfDone : Request :=
  {root := .kr, units := [true,false], modifier := .sami, gender := .neuter}
def shorn : Request := {root := .lu, units := [true,true], animal := true}

theorem examples_checked :
    grammar.outputs splitPot = ["bhinnakam"] ∧
    grammar.outputs {splitPot with units := [true,true,true]} = ["bhinnam"] ∧
    grammar.outputs halfDone = ["sāmikṛtam"] ∧
    grammar.outputs {halfDone with modifier := .absent} = ["kṛtakam"] ∧
    grammar.outputs shorn = ["lūnaḥ","lūnakaḥ"] ∧
    grammar.outputs {shorn with animal := false} = ["lūnaḥ"] ∧
    grammar.outputs {shorn with units := [true,false]} = ["lūnakaḥ"] ∧
    grammar.outputs {shorn with cas := .abl} = ["lūnāt","lūnād","lūnakāt","lūnakād"] ∧
    grammar.outputs {shorn with count := 2} = ["lūnau","lūnakau"] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {splitPot with units := [false,false]} = [] ∧
    grammar.outputs {halfDone with units := [true,false,false]} = [] ∧
    grammar.outputs {shorn with count := 0} = [] ∧
    grammar.outputs {shorn with layers := [.primary "kta",.other "outer"]} = [] ∧
    grammar.outputs {shorn with target := 1} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.DerivativeKa
