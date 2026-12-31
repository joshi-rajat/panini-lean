import Panini.Derivation.MaterialOverrides
import Panini.Whole.MaterialUse
import Panini.Whole.AgeStem
import Panini.Whole.ColorStem

/-!
# Two senses of parimāṇa on the same derivation

The Kāśikā on 4.3.156, from *saṅkhyā api* to the final pairs, includes
numerals among measures and transfers optional luk. Its dvisahasraḥ,
dvisāhasraḥ agree with MaterialOverrides.transfer_words. See also the
Nyāsa there on the two thousands and the second member's vṛddhi.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.156.htm
The price model is the pair dvisahasram, dvisāhasram after *sahasrāt*,
with aṇ identified in the Nyāsa on the first sahasra example.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.29.htm

The later feminine test is narrower. Kāśikā 4.1.22, *kālaḥ ca saṅkhyā
na parimāṇam*, gives dviśatā and triśatā. Its veto affects a dvigu at
taddhita luk. On the overt branch the final a is contributed by aṇ.
See the 4.1.15 aṇ examples and 4.1.21 on the short-a dvigu grant.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.22.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.21.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
For a+ā and deletion before ī see Kāśikā on 6.1.101 and 6.4.148.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm

Predictions for feminine stems are dvisahasrā and dvisāhasrī, likewise
with tri. These are inferences in this slice. The cited passage gives
the masculine pair. Merely copying the broad measure status would
incorrectly admit dvisahasrī here.

Supply an analysed fresh dvigu in dvi or tri and numerical sahasra,
an ordered paraphrase, and principal feminine use of the derivative.
Only ordinary, unnamed products with no other lexical override. We
assume bha before ī. No collective reading, new measures, Vedic,
accent, case endings on the feminine or external junction. The frame
key uses + between the analysed members as in MaterialUse. Unlike its
amount pass we spell out the transferred history, then use it in
feminine priority. No supplied affix or deletion decision is needed.
-/

namespace Panini.Whole.MatterWitness

open Certified
open Derivation.MaterialOverrides (slots pricedStem term measured recover recover_iff
  readings_iff every_slot_realized compound_slots)
open Derivation.TaddhitaGrade (Numeral Operation)
open Elision (Slot)
open Certified.Feminines
open Certified.FeminineDerivations

structure Input where
  n : Numeral
  frame : Materials.Frame

def Domain (x : Input) :=
  Materials.Support .gen x.frame ∧ x.frame.sense = .changed ∧
  x.frame.register = .ordinary ∧ x.frame.target = .other ∧
  x.frame.stem = x.n.stem ++ "+sahasra" ∧ x.frame.named = false

def comparison (x : Input) : MaterialUse.Amount :=
  ⟨x.frame,{stem := .thousands x.n.first}⟩

theorem comparable (x : Input) :
    MaterialUse.Comparable (comparison x) ↔ Domain x := by
  rcases x with ⟨n,f⟩
  cases n <;> simp [MaterialUse.Comparable,Domain,comparison,Materials.Product,
    MaterialUse.key,CoinPrice.Input.info,CoinPrice.inspect,CoinPrice.fresh,
    Numeral.stem,Numeral.first,and_assoc]

theorem supported (x : Input) : CoinPrice.Supported (comparison x).price :=
  ⟨rfl,rfl,.inl rfl⟩

private theorem awards (x : Input) :
    CoinPrice.grammar.outputs (comparison x).price = [⟨.an,true⟩,⟨.an,false⟩] := by
  rw [CoinPrice.delivered _ (supported x)]
  rcases x with ⟨n,f⟩
  cases n <;> rfl

abbrev Boundary := Slot String × String

def spell (n : Numeral) (s : Slot String) : Option Boundary :=
  (pricedStem (.thousands n) s).map (s,·)

def present (n : Numeral) (r : CoinPrice.Result) : Option Boundary := do
  let a ← term r.affix
  spell n (if r.elided then .elided (.named .luk) a else .overt a)

def histories (x : Input) :=
  (MaterialUse.prices (comparison x)).filterMap (present x.n)

/-- The transferred price decisions exhaust precisely the old input
slots. Each is spelled using the operation selected by that decision. -/
theorem transfer (x : Input) (h : Domain x) :
    histories x = (slots (.thousands x.n)).filterMap (spell x.n) := by
  have ok (r : CoinPrice.Result) : MaterialUse.takePrice (comparison x) r = true :=
    (MaterialUse.takePrice_iff _ _).mpr ⟨(comparable x).mpr h,supported x⟩
  rw [histories,MaterialUse.prices,List.filter_eq_self.mpr (fun r _ => ok r),
    awards,(compound_slots x.n).2]
  rfl

theorem blocked (x : Input) (h : ¬Domain x) : histories x = [] := by
  have no (r : CoinPrice.Result) : MaterialUse.takePrice (comparison x) r = false :=
    Bool.eq_false_iff.mpr fun e =>
      h ((comparable x).mp ((MaterialUse.takePrice_iff _ _).mp e).1)
  simp [histories,MaterialUse.prices,awards,no]

def History (x : Input) (b : Boundary) :=
  Domain x ∧ recover b.2 = some (.thousands x.n,b.1)

-- connects: Panini.Whole.MaterialUse | Panini.Derivation.MaterialOverrides | histories_iff | The actual comparison, including luk, spells exactly the words whose old inverse recovers this numeral and this history.
theorem histories_iff (x : Input) (b : Boundary) :
    b ∈ histories x ↔ History x b := by
  by_cases h : Domain x
  · rcases b with ⟨s,w⟩
    simp [transfer x h,History,h,List.mem_filterMap,spell,Option.map_eq_some',recover_iff]
  · simp [blocked x h,History,h]

theorem measured_iff (x : Input) (w : String) :
    (∃ s, (s,w) ∈ histories x) ↔
      Domain x ∧ w ∈ measured (.thousands x.n) .gen (.material .«vikāra») := by
  simp only [histories_iff,History,readings_iff,or_true,or_false,and_true,
    reduceCtorEq,exists_and_left]

def silent : Slot String := .elided (.named .luk) Operation.an.term
def overt : Slot String := .overt Operation.an.term

theorem shape (x : Input) (b : Boundary) :
    History x b ↔ Domain x ∧
      ((b.1 = silent ∧ b.2 = x.n.stem ++ "sahasra") ∨
       (b.1 = overt ∧ b.2 = x.n.stem ++ "sāhasra")) := by
  have a (n : Numeral) : pricedStem (.thousands n) silent = some (n.stem ++ "sahasra") := by
    cases n <;> rfl
  have c (n : Numeral) : pricedStem (.thousands n) overt = some (n.stem ++ "sāhasra") := by
    cases n <;> rfl
  rw [History,recover_iff,(compound_slots x.n).2]
  change _ ∧ (b.1 ∈ [silent,overt] ∧ _) ↔ _
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  refine and_congr_right fun _ => ?_
  rcases b with ⟨s,w⟩
  change ((s = silent ∨ s = overt) ∧ pricedStem _ s = some w) ↔
    ((s = silent ∧ w = _) ∨ (s = overt ∧ w = _))
  constructor
  · rintro ⟨rfl | rfl,e⟩
    · exact .inl ⟨rfl,Option.some.inj (e.symm.trans (a _))⟩
    · exact .inr ⟨rfl,Option.some.inj (e.symm.trans (c _))⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨.inl rfl,a _⟩
    · exact ⟨.inr rfl,c _⟩

def formation : Pass Input _root_.Unit Boundary where
  accepts := Domain
  allows x _ b := History x b
  run x := (histories x).map ((),·)
  checked := by
    rintro x ⟨⟩ b
    simp [histories_iff]
  progress := by
    intro x
    constructor
    · intro h
      obtain ⟨w,e⟩ := every_slot_realized (.thousands x.n) silent
        (by rw [(compound_slots x.n).2]; exact List.mem_cons_self)
      exact ⟨(),(silent,w),h,e⟩
    · exact fun ⟨_,_,h,_⟩ => h

/-! Visible aṇ and the residual compound have different terminal
contributors. Numeral sahasra is never a measure in all dimensions. -/

def lost (b : Boundary) := b.1.lumat == some .luk

def base (b : Boundary) : Stem :=
  {word := b.2, citation := "sahasra", kind := if lost b then .dvigu else .simple,
   taddhitaLuk := lost b, parimana := false}

def contributors (b : Boundary) : List Sources.Entry :=
  match b.1 with
  | .overt a => if a.label == "aR" then [⟨.suffix "aṇ" "a",['ṇ'],false,true⟩] else []
  | _ => []

def ask (b : Boundary) (o : Offer) : Query := ⟨base b,b.2,o⟩

def direct (b : Boundary) : Sources.Candidate :=
  ⟨base b,contributors b,b.2,.ngip⟩

def Strong (b : Boundary) :=
  Sources.twelveSpec (direct b) ∨
  (countSpec (ask b .ngip) ∧ ¬restrictionSpec (ask b .vetoNgip))

def strong (b : Boundary) :=
  Sources.twelve (direct b) ||
    (run countGrant (ask b .ngip) && !run restriction (ask b .vetoNgip))

-- connects: Panini.Certified.FeminineDerivations | Panini.Certified.Feminines | strong_iff | Compete the principal terminal affix with the compound grant after the latter's specific prohibition.
theorem strong_iff (b : Boundary) : strong b = true ↔ Strong b := by
  simp only [strong,Strong,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,Sources.exactTwelve.iff_spec,exactDvigu.iff_spec,exactLuk.iff_spec]

inductive Ending where
  | tap | ngip
  deriving DecidableEq

def Ending.instruction : Ending → AgeStem.Choice
  | .tap => .tap
  | .ngip => .ngip

def Ending.vowel : Ending → String
  | .tap => "ā"
  | .ngip => "ī"

def choose (b : Boundary) : Option Ending :=
  if run regularA (ask b .tap) then some (if strong b then .ngip else .tap)
  else none

def Wins (b : Boundary) (k : Ending) :=
  Ends (base b) 'a' ∧ ((Strong b ∧ k = .ngip) ∨ (¬Strong b ∧ k = .tap))

theorem choose_iff (b : Boundary) (k : Ending) :
    choose b = some k ↔ Wins b k := by
  have e : run regularA (ask b .tap) = true ↔ Ends (base b) 'a' := by
    simp [exactTap.iff_spec,regularASpec,Feminine,Puts,ask,base]
  by_cases v : Strong b <;> simp only [choose,e,strong_iff,v,Wins] <;>
    cases k <;> split <;> simp_all

/-- The actual suffix residue must be ī or ā. Vowel contact is operated
on the word that had supplied the eligibility test. -/
def join (o : AgeStem.Output) : Option String :=
  let left := o.1.dropRight 1
  match o.2 with
  | [(.ngip,[.v .ii _ _])] => some (ColorStem.joinI left .a)
  | [(.tap,[.v .aa _ _])] =>
    if Sandhi.homogeneous ColorStem.contract then some (left ++ "ā") else none
  | _ => none

def realize (b : Boundary) (k : Ending) :=
  join (AgeStem.write (b.2,k.instruction)).2

-- connects: Panini.Whole.AgeStem | Panini.Whole.ColorStem | junction | Apply the vowel operation determined by the residue after marker loss to the final short a.
theorem junction (b : Boundary) (k : Ending) :
    realize b k = some (b.2.dropRight 1 ++ k.vowel) := by
  have a : Sandhi.homogeneous ColorStem.contract = true :=
    (Sandhi.exactHomogeneous.iff_spec _).mpr
      ⟨rfl,Sandhi.aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩
  rw [realize,AgeStem.boundary]
  cases k
  · change (if Sandhi.homogeneous ColorStem.contract then some _ else none) = _
    rw [if_pos a]
    rfl
  · change some (ColorStem.joinI _ .a) = _
    rw [ColorStem.joinI,if_pos ((ColorStem.elision _).mpr (.inl rfl))]
    rfl

def finish : Pass Boundary Ending String where
  accepts b := Ends (base b) 'a'
  allows b k z := Wins b k ∧ z = b.2.dropRight 1 ++ k.vowel
  run b := ((choose b).bind fun k => (realize b k).map (k,·)).toList
  checked := by
    intro b k z
    simp only [Option.mem_toList,Option.mem_def,Option.bind_eq_some,choose_iff,junction]
    simp [eq_comm]
    exact ⟨fun ⟨_,h,rfl,e⟩ => ⟨h,e⟩,fun ⟨h,e⟩ => ⟨k,h,rfl,e⟩⟩
  progress := by
    intro b
    constructor
    · intro h
      by_cases p : Strong b
      · exact ⟨.ngip,_,⟨h,.inl ⟨p,rfl⟩⟩,rfl⟩
      · exact ⟨.tap,_,⟨h,.inr ⟨p,rfl⟩⟩,rfl⟩
    · exact fun ⟨_,_,⟨h,_⟩,_⟩ => h

theorem feeds : formation.Feeds finish := by
  intro x _ b h
  change Ends (base b) 'a'
  change ∃ l, b.2.toList = l ++ ['a']
  rcases ((shape x b).mp h).2 with ⟨_,e⟩ | ⟨_,e⟩
  · rw [e]; exact ⟨x.n.stem.toList ++ "sahasr".toList,by rw [List.append_assoc]; rfl⟩
  · rw [e]; exact ⟨x.n.stem.toList ++ "sāhasr".toList,by rw [List.append_assoc]; rfl⟩

def derive := formation.chain finish feeds

theorem priority (x : Input) (b : Boundary) (h : History x b) :
    (countSpec (ask b .ngip) ↔ b.1 = silent) ∧
    (restrictionSpec (ask b .vetoNgip) ↔ b.1 = silent) ∧
    (Strong b ↔ b.1 = overt) := by
  have a : Ends (base b) 'a' := feeds x () b h
  have d : countSpec (ask b .ngip) ↔ lost b = true := by
    simp [countSpec,Dvigu,Principal,Feminine,Puts,ask,a]
    cases v : lost b <;> simp [base,v]
  have r : restrictionSpec (ask b .vetoNgip) ↔ lost b = true := by
    simp [restrictionSpec,Dvigu,Principal,Feminine,Puts,ask,a]
    cases v : lost b <;> simp [base,v]
  have g : Sources.twelveSpec (direct b) ↔ b.1 = overt := by
    simp only [Sources.twelveSpec,direct,a]
    rcases ((shape x b).mp h).2 with ⟨e,_⟩ | ⟨e,_⟩
    · simp [contributors,e,silent,overt]
    · have j : Sources.gives ⟨.suffix "aṇ" "a",['ṇ'],false,true⟩ :=
        ⟨rfl,rfl,.inr ⟨_,_,rfl,.inr (.inl rfl)⟩⟩
      simp [contributors,e,overt,Operation.term,j,Feminine,base]
  have l : lost b = true ↔ b.1 = silent := by
    rcases ((shape x b).mp h).2 with ⟨e,_⟩ | ⟨e,_⟩ <;> simp [lost,e,silent,overt,Slot.lumat]
  simp [Strong,d,r,g,l]

def Evidence (x : Input) (b : Boundary) (k : Ending) (z : String) :=
  History x b ∧
    ((b.1 = silent ∧ k = .tap ∧ z = b.2.dropRight 1 ++ "ā") ∨
     (b.1 = overt ∧ k = .ngip ∧ z = b.2.dropRight 1 ++ "ī"))

-- connects: Panini.Derivation.MaterialOverrides | Panini.Certified.Feminines | sound_complete | Recover the old material history from the same word used in the feminine competition and determine its resolved surface.
theorem sound_complete (x : Input) (b : Boundary) (k : Ending) (z : String) :
    (((),b,k),z) ∈ derive.run x ↔ Evidence x b k z := by
  rw [derive.checked]
  change (History x b ∧ Wins b k ∧ z = _) ↔ _
  refine and_congr_right fun h => ?_
  have a : Ends (base b) 'a' := feeds x () b h
  rw [Wins,(priority x b h).2.2]
  rcases ((shape x b).mp h).2 with ⟨e,_⟩ | ⟨e,_⟩ <;>
    cases k <;> simp [a,e,silent,overt,Ending.vowel]

theorem progress (x : Input) : Domain x ↔ derive.run x ≠ [] := derive.productive x

theorem continues (x : Input) (b : Boundary) (h : History x b) :
    ∃ k z, (((),b,k),z) ∈ derive.run x :=
  formation.continues finish feeds ((formation.checked x () b).mpr h)

theorem forms_iff (x : Input) (z : String) :
    z ∈ derive.outputs x ↔ Domain x ∧
      (z = x.n.stem ++ "sahasrā" ∨ z = x.n.stem ++ "sāhasrī") := by
  have a (n : Numeral) :
      (n.stem ++ "sahasra").dropRight 1 ++ "ā" = n.stem ++ "sahasrā" := by
    cases n <;> rfl
  have i (n : Numeral) :
      (n.stem ++ "sāhasra").dropRight 1 ++ "ī" = n.stem ++ "sāhasrī" := by
    cases n <;> rfl
  rw [Pass.outputs,List.mem_map]
  constructor
  · rintro ⟨⟨⟨⟨⟩,b,k⟩,w⟩,h,rfl⟩
    obtain ⟨h,u⟩ := (sound_complete x b k w).mp h
    refine ⟨h.1,?_⟩
    rw [shape] at h
    rcases h.2 with ⟨e,f⟩ | ⟨e,f⟩ <;> simp [e,silent,overt] at u
    · exact .inl (u.2.trans (by rw [f,a]))
    · exact .inr (u.2.trans (by rw [f,i]))
  · rintro ⟨h,rfl | rfl⟩
    · let b : Boundary := (silent,x.n.stem ++ "sahasra")
      refine ⟨(((),b,Ending.tap),_),(sound_complete ..).mpr ?_,rfl⟩
      exact ⟨(shape ..).mpr ⟨h,.inl ⟨rfl,rfl⟩⟩,.inl ⟨rfl,rfl,(a _).symm⟩⟩
    · let b : Boundary := (overt,x.n.stem ++ "sāhasra")
      refine ⟨(((),b,Ending.ngip),_),(sound_complete ..).mpr ?_,rfl⟩
      exact ⟨(shape ..).mpr ⟨h,.inr ⟨rfl,rfl⟩⟩,.inr ⟨rfl,rfl,(i _).symm⟩⟩

/-- Finite frame scans and two acyclic passes. Every one of the at
most two price histories produces at most one resolved stem. -/
theorem bound (x : Input) : (derive.outputs x).length ≤ 2 := by
  have atMost : (histories x).length ≤ 2 := by
    rw [histories,MaterialUse.prices,awards]
    exact Nat.le_trans (List.length_filterMap_le ..) (List.length_filter_le ..)
  have one (b : Boundary) : (finish.outputs b).length ≤ 1 := by
    simp only [Pass.outputs,finish,List.length_map]
    cases choose b with
    | none => simp
    | some k => simp [junction]
  rw [derive,Pass.outputs_chain]
  have short (l : List Boundary) : (l.flatMap finish.outputs).length ≤ l.length := by
    induction l with
    | nil => simp
    | cons b bs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have p := one b
      omega
  refine Nat.le_trans (short _) ?_
  simpa [Pass.outputs,formation] using atMost

def sample : Input := ⟨.two,{stem := "dvi+sahasra"}⟩

theorem witness :
    Derivation.MaterialOverrides.words .masc (measured (.thousands .two) .gen
      (.material .«vikāra»)) = ["dvisahasraḥ","dvisāhasraḥ"] ∧
    derive.outputs sample = ["dvisahasrā","dvisāhasrī"] ∧
    derive.outputs ⟨.three,{stem := "tri+sahasra"}⟩ = ["trisahasrā","trisāhasrī"] := by
  exact ⟨Derivation.MaterialOverrides.transfer_words.2.2.2.1,rfl,rfl⟩

theorem controls :
    "dvisahasrī" ∉ derive.outputs sample ∧ "dvisāhasrā" ∉ derive.outputs sample ∧
    derive.outputs {sample with frame := {sample.frame with role := .ins}} = [] ∧
    derive.outputs {sample with frame := {sample.frame with links := []}} = [] ∧
    derive.outputs {sample with frame := {sample.frame with sense := .component}} = [] ∧
    derive.outputs {sample with frame := {sample.frame with stem := "tri+sahasra"}} = [] := by
  rw [witness.2.1]
  exact ⟨by decide,by decide,rfl,rfl,rfl,rfl⟩

end Panini.Whole.MatterWitness
