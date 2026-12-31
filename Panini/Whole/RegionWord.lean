import Panini.Whole.EasternBase
import Panini.Whole.Nominal
import Panini.Derivation.Markers
import Panini.Certified.EndingChanges
import Panini.Certified.StemEndings

/-!
# From the plural locative of a territory to an inflected derivative

EasternBase stops at a joined SLP1 aṅga and a technical suffix. Here the
winner itself is recited. Its ñ agrees with the grade history. On the vuñ
branch the substituted aka exposes a vowel to bha, whereas raw vu cannot.
The resulting short-a stem, transcribed into IAST, enters Nominal. The
ordinary masculine referents are counted independently of the territory.
A trace keeps both the supported locative and the new case-number position.

Scope follows the Kāśikā's examples under 7.3.12–13. Take pañcāla after
directional pūrva, sarva or ardha, and madra after directional pūrva.
Take the territory in plural-only usage throughout, as in EasternBase.
We omit the part reading of pūrva. The Kāśikā on 7.3.13 gives a singular
paraphrase there, which cannot provide this pass's plural locative.
Construction of the compound and realization of the paraphrase are given.
No village, -pura, western, city, accent, feminine, compound of the new
derivative or additional competing lexical rule. The outer case is given,
with ordinary cardinal number and pause conventions as in Nominal.
The paradigmatic extensions beyond the cited examples are predictions.

* Kāśikā and Nyāsa on the plural restriction, Madra, and vṛddhi
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.125.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.108.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.12.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.13.htm
* Kāśikā on the nasal glide of suffixal vu, exposed onset and final loss
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.18.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
* Kāśikā on number and the suP series
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.21.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.22.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.2.htm
-/

namespace Panini.Whole.RegionWord
open Batch Certified Derivation Grammar Integration
open VrddhiBases (Text Member Answer)
open NorthPlace (Plan)

inductive Land where
  | pancala | madra
  deriving DecidableEq

def member : Land → Member
  | .pancala => ⟨['p'],.a,"YcAla".toList⟩
  | .madra => ⟨['m'],.a,"dra".toList⟩

structure Input where
  land : Land
  reading : EasternBase.Reading := .east
  ending : Fin 21 := 20
  source : Nat := 1
  focus : Nat := 2
  order : List Nat := [1,2]
  links : List (Nat × Nat) := [(1,2)]
  index : List RegionalDerivation.Entry := []
  counted : Nat := 2
  count : Nat
  row : B063.Case

def place (x : Input) : EasternBase.Input :=
  {reading := x.reading,second := member x.land,country := true,ending := x.ending,
   source := x.source,focus := x.focus,order := x.order,links := x.links,index := x.index}

def Scope (x : Input) :=
  (x.land = .pancala ∧ (x.reading = .east ∨ x.reading = .all ∨ x.reading = .half)) ∨
    (x.land = .madra ∧ x.reading = .east)

def Eligible (x : Input) := Scope x ∧ x.counted = x.focus ∧ 0 < x.count

def gate (x : Input) :=
  ((x.land == .pancala && (x.reading == .east || x.reading == .all || x.reading == .half)) ||
    (x.land == .madra && x.reading == .east)) && x.counted == x.focus && 0 < x.count

theorem gate_iff (x : Input) : gate x = true ↔ Eligible x := by
  simp [gate,Eligible,Scope,and_assoc,or_assoc]

def Domain (x : Input) := Eligible x ∧ EasternBase.Domain (place x)

/-- The source slot is a consequence of two checks in the inherited
pass, the locative row and the lexical number inventory. -/
theorem source_plural {x : Input} (h : EasternBase.Domain (place x)) :
    x.ending = Nominal.cellIndex .loc .pl := by
  obtain ⟨_,xs,_,⟨rel,_⟩,⟨n,hn,mem⟩,_⟩ := h
  obtain ⟨i,eq,lo,_⟩ := rel.2.2.2
  change 18 ≤ i.val at lo
  change B018.Affix.sup x.ending = B018.Affix.sup i at eq
  cases eq
  change n ∈ [Schools.UsageNumber.plural] at mem
  obtain rfl := List.mem_singleton.mp mem
  change some (match x.ending.val % 3 with
    | 0 => Schools.UsageNumber.singular | 1 => .dual | _ => .plural) = some .plural at hn
  change x.ending = (20 : Fin 21)
  by_cases a : x.ending = 18
  · rw [a] at hn
    contradiction
  by_cases b : x.ending = 19
  · rw [b] at hn
    contradiction
  omega

/-- In particular the singular locative reading fails even before
the restrictions on our new derivative or its outer count. -/
theorem singular_block (x : Input) (h : x.ending = Nominal.cellIndex .loc .sg) :
    EasternBase.run (place x) = [] := by
  apply Classical.byContradiction
  intro nonempty
  have pl := source_plural (x := x) ((EasternBase.grammar.productive _).mpr nonempty)
  exact (by decide : Nominal.cellIndex .loc .sg ≠ Nominal.cellIndex .loc .pl)
    (h.symm.trans pl)

/-- Used in proofs only. The program reads the selected plan from the
actual NorthPlace result. -/
def expected : Land → Plan
  | .pancala => .plain "vuñ"
  | .madra => .plain "añ"

theorem winner {x : Input} (s : Scope x) {v : Bool} {o : NorthPlace.Result}
    (h : NorthPlace.Allows (EasternBase.request (place x)) v o) :
    o = NorthPlace.attach (EasternBase.request (place x)) (expected x.land) := by
  let q := EasternBase.request (place x)
  obtain ⟨xs,_,_,i,k,policy⟩ := h
  refine Prod.ext i (Prod.ext k ?_)
  change o.2.2 = expected x.land
  change NorthPlace.Policy q xs v o.2.2 at policy
  have notBhavat : q.stem ≠ "Bavat" := by
    change VrddhiBases.name (EasternBase.left x.reading) ++
      VrddhiBases.name (member x.land) ≠ "Bavat"
    cases x.reading <;> cases x.land <;> decide
  rcases s with ⟨l,_⟩|⟨l,r⟩
  · have nc : ¬NorthPlace.Clock q := by simp [NorthPlace.Clock,q,EasternBase.request]
    have na : ¬NorthPlace.Indeclinable q := by simp [NorthPlace.Indeclinable,q,EasternBase.request]
    have nm : ¬NorthPlace.Madra q := by
      have e : VrddhiBases.name (member Land.pancala) ≠ "madra" := by decide
      simp [NorthPlace.Madra,q,EasternBase.request,place,l,e]
    have nr : ¬NorthPlace.Restoring q := by
      have pk : Schools.penult q.stem 'k' = false := by
        change Schools.penult (VrddhiBases.name (EasternBase.left x.reading) ++
          VrddhiBases.name (member x.land)) 'k' = false
        rw [l]
        cases x.reading <;> rfl
      have e : VrddhiBases.name (member Land.pancala) ≠ "prasTa" := by decide
      unfold NorthPlace.Restoring
      rw [← Schools.penult_iff,pk]
      simp [q,EasternBase.request,place,l,e]
    have vu : NorthPlace.Vun q v := by
      refine .inr (.inr (.inr (.inr (.inl ?_))))
      simp [NorthPlace.facts,RegionalNames.Territory,RegionalNames.OnlyPlural,
        q,EasternBase.request,place,NorthPlace.number]
    rw [l]
    simpa only [NorthPlace.Policy,NorthPlace.Priority,nc,na,notBhavat,nm,nr,vu,
      true_and,false_and,and_false,not_true,not_false_eq_true,false_or,or_false,
      expected] using policy
  · have m : NorthPlace.Madra q := by
      simp [NorthPlace.Madra,Schools.Territory,Schools.OnlyPlural,NorthPlace.lex,
        q,EasternBase.request,place,l,r,EasternBase.directional]
      rfl
    rw [l]
    exact (NorthPlace.madra_wins m rfl notBhavat xs v _).mp policy

/-! Both affixes are secondary. In these two recitations the overt
letters coincide in IAST and SLP1. Nasality at the glide of vuñ is a
property of the cited affix, separate from deletion of its marker. -/

def citation (p : Plan) : List B008.Phone :=
  if p = .plain "vuñ" then [.c .v,B008.oral .u,.c (.stop .palatal .nasal)]
  else if p = .plain "añ" then [B008.oral .a,.c (.stop .palatal .nasal)] else []

def log (p : Plan) := Markers.parse (.affix true false) (citation p)
def residue (p : Plan) := (Markers.spell (Markers.audible (log p))).data

def Recorded (p : Plan) :=
  Markers.source (log p) = citation p ∧ Markers.spell (citation p) = EasternBase.key p ∧
  Markers.spell (Markers.deleted (log p)) = "ñ" ∧
  (EasternBase.affix p).marks = ['Y'] ∧ residue p = (EasternBase.suffix p).text

theorem recorded (l : Land) : Recorded (expected l) := by
  refine ⟨(Markers.accounting _ _).1,?_⟩
  cases l <;> exact ⟨rfl,rfl,rfl,rfl⟩

def glide (p : Plan) (b : Text) : EndingChanges.Glide :=
  ⟨.otherAffix,residue p,if p = .plain "vuñ" then [0] else [],b⟩

def aka : Text := ['a','k','a']

def expose (p : Plan) :=
  if EndingChanges.glideRun (glide p aka) then aka else residue p

def Body (p : Plan) (b : Text) :=
  Recorded p ∧ ((p = .plain "vuñ" ∧ EndingChanges.YuVu (glide p b)) ∨
    (p = .plain "añ" ∧ b = residue p))

-- connects: Panini.Whole.EasternBase | Panini.Certified.EndingChanges | expose_iff | The same marked suffix that placed vṛddhi provides the marker-free input to 7.1.1.
theorem expose_iff (l : Land) (b : Text) :
    b = expose (expected l) ↔ Body (expected l) b := by
  rw [Body,and_iff_right (recorded l)]
  cases l
  · change b = aka ↔ _
    have v : residue (.plain "vuñ") = ['v','u'] := rfl
    simp [expected,glide,EndingChanges.YuVu,v,aka]
  · change b = residue (.plain "añ") ↔ _
    simp [expected]

def read (w : Text) := Phonemes.readSLP? (String.mk w)

def edge (w : Text) (p : Plan) (b : Text) : Bases.Edge :=
  ⟨((read w).getD []).map B163.Phone.base,
    some {family := .afterSupThroughKap (EasternBase.key p),
          onset := (Phonemes.readSound? (b.headD ' ')).getD .v,
          markers := (EasternBase.affix p).marks.filterMap Phonemes.readSound?},.bha⟩

def cut (w : Text) (p : Plan) (b : Text) : StemEndings.Junction :=
  ⟨Bases.classify Bases.bha (edge w p b),w.dropLast,w.getLast?.getD ' ',
    {exposed := b},w.dropLast⟩

def host (w : Text) (p : Plan) (b : Text) :=
  if StemEndings.elideAI (cut w p b) then w.dropLast else w

/-- The unexpanded residue cannot be used to justify a-loss. -/
-- connects: Panini.Certified.EndingChanges | Panini.Certified.Bases | onset_changes | Substitution on the real vuñ residue changes the applicability of bha at the same edge.
theorem onset_changes (w : Text) :
    let p := Plan.plain "vuñ"
    EndingChanges.YuVu (glide p (expose p)) ∧
      ¬ Bases.bhaSpec (edge w p (residue p)) ∧ Bases.bhaSpec (edge w p (expose p)) := by
  dsimp only
  rw [← EndingChanges.exactYuVu.iff_spec,← Bases.exactBha.iff_spec,← Bases.exactBha.iff_spec]
  exact ⟨rfl,Bool.false_ne_true,rfl⟩

-- connects: Panini.Certified.Bases | Panini.Certified.StemEndings | loss | The actual post-substitution onset licenses bha and deletion of just the final short a.
theorem loss (l : Land) (u : Text) :
    let p := expected l
    let w := u ++ ['a']
    Bases.bhaSpec (edge w p (expose p)) ∧ host w p (expose p) = u := by
  dsimp only
  have h : Bases.classify Bases.bha (edge (u ++ ['a']) (expected l) (expose (expected l))) =
      true := by cases l <;> rfl
  refine ⟨(Bases.exactBha.iff_spec _).mp h,?_⟩
  unfold host
  rw [if_pos]
  · simp
  · rw [StemEndings.exactAI.iff_spec]
    refine ⟨Or.inr rfl,h,Or.inl ?_,rfl⟩
    simp [cut]

/-! Reading the changed stem. The fallback empty spelling in the total
decoder is unreachable on every selected derivation. No surface word
or pre-transcribed stem is supplied to the program. -/

def sounds (w : Text) (p : Plan) := host w p (expose p) ++ expose p
def stem (y : EasternBase.Output) :=
  Nasal.spell ((read (sounds y.2 y.1.2.2)).getD [])

def Made (y : EasternBase.Output) (s : String) :=
  ∃ b u xs, Body y.1.2.2 b ∧ y.2 = u ++ ['a'] ∧
    Bases.bhaSpec (edge y.2 y.1.2.2 b) ∧
    Phonemes.slp xs = String.mk (u ++ b) ∧ s = Nasal.spell xs

private def audit (w : Text) (p : Plan) :=
  w.getLast? == some 'a' && (read (sounds w p)).isSome &&
    (Retroflex.base? (Nasal.spell ((read (sounds w p)).getD []))).isSome

private def localGrade (l : Land) (r : EasternBase.Reading) :=
  EasternBase.join (EasternBase.applyGrade
    {reading := r,second := member l,country := true} (expected l))

private theorem checked (l : Land) (r : EasternBase.Reading) :
    audit (localGrade l r) (expected l) = true := by
  cases r <;> cases l <;> rfl

theorem transfer {x : Input} {a : Answer} {y : EasternBase.Output}
    (s : Scope x) (d : EasternBase.Derives (place x) a y) :
    (∃ base, Nominal.BaseOf (stem y) base) ∧
      ∀ name, Made y name ↔ name = stem y := by
  obtain ⟨_,⟨_,ok⟩,g,j⟩ := d
  have ep : y.1.2.2 = expected x.land :=
    congrArg (fun o : NorthPlace.Result => o.2.2) (winner s ok)
  have eq : a = EasternBase.applyGrade (place x) y.1.2.2 :=
    (EasternBase.placement_iff _ _ _).mpr g
  subst a
  have ew := (EasternBase.join_iff (place x) y.1.2.2 y.2).mpr j
  have ck : audit y.2 y.1.2.2 = true := by
    rw [ew,ep]
    exact checked x.land x.reading
  simp only [audit,Bool.and_eq_true,beq_iff_eq,Option.isSome_iff_exists,
    Nominal.parse_iff] at ck
  refine ⟨ck.2,?_⟩
  obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp ck.1.1
  obtain ⟨xs,hx⟩ := ck.1.2
  have hs : stem y = Nasal.spell xs := by rw [stem,hx]; rfl
  rw [ep,hu,sounds,(loss x.land u).2] at hx
  intro name
  rw [hs,Made,ep,hu]
  constructor
  · rintro ⟨b,v,ps,bod,e,_,sp,rfl⟩
    have hb := (expose_iff _ _).mpr bod
    subst b
    obtain rfl := List.append_cancel_right e
    exact congrArg Nasal.spell (Phonemes.slp_injective
      (sp.trans ((Phonemes.readSLP_iff _ _).mp hx).symm))
  · rintro rfl
    exact ⟨_,u,xs,(expose_iff _ _).mp rfl,rfl,(loss _ _).1,
      (Phonemes.readSLP_iff _ _).mp hx,rfl⟩

abbrev Stage := Answer × EasternBase.Output

def attach (x : Input) (y : EasternBase.Output) : Nominal.Request :=
  ⟨stem y,.masc,x.row,x.count⟩

def Enabled (x : Input) (t : Stage) (m : Nominal.Request) :=
  Eligible x ∧ EasternBase.Derives (place x) t.1 t.2 ∧
    Made t.2 m.stem ∧ m.gender = .masc ∧ m.cas = x.row ∧ m.count = x.count

def beginAt (x : Input) : List (Stage × Nominal.Request) :=
  if gate x then (EasternBase.run (place x)).map fun t => (t,attach x t.2) else []

theorem begin_iff (x : Input) (t : Stage) (m : Nominal.Request) :
    (t,m) ∈ beginAt x ↔ Enabled x t m := by
  unfold beginAt
  split
  · rename_i yes
    have h := (gate_iff _).mp yes
    constructor
    · intro k
      obtain ⟨v,hv,e⟩ := List.mem_map.mp k
      cases e
      have d := (EasternBase.run_iff (place x) t.1 t.2).mp hv
      exact ⟨h,d,((transfer h.1 d).2 _).mpr rfl,rfl,rfl,rfl⟩
    · rcases m with ⟨name,g,r,n⟩
      rintro ⟨_,d,p,rfl,rfl,rfl⟩
      obtain rfl := ((transfer h.1 d).2 name).mp p
      exact List.mem_map.mpr ⟨t,(EasternBase.run_iff _ _ _).mpr d,rfl⟩
  · rename_i no
    simp [Enabled,mt (gate_iff _).mpr no]

theorem first_progress (x : Input) : Domain x ↔ ∃ t m, Enabled x t m := by
  constructor
  · rintro ⟨ok,h⟩
    obtain ⟨a,y,d⟩ := (EasternBase.progress _).mp h
    exact ⟨(a,y),attach x y,ok,d,((transfer ok.1 d).2 _).mpr rfl,rfl,rfl,rfl⟩
  · rintro ⟨t,m,ok,d,_⟩
    exact ⟨ok,(EasternBase.progress _).mpr ⟨_,_,d⟩⟩

def first : Pass Input Stage Nominal.Request :=
  ⟨Domain,Enabled,beginAt,begin_iff,first_progress⟩

-- connects: Panini.Whole.EasternBase | Panini.Whole.Nominal | feeds | Every qualified derivation provides an ordinary short-a request for the actual derivative and the count of its referents.
theorem feeds : first.Feeds (Nominal.grammar false) := by
  rintro x t m ⟨ok,d,f,_,_,n⟩
  change Nominal.Domain m
  have base := transfer ok.1 d
  rw [Nominal.Domain,(base.2 m.stem).mp f,n]
  exact ⟨base.1,ok.2.2⟩

def grammar := first.chain (Nominal.grammar false) feeds

abbrev History := Stage × Nominal.Request × Nominal.History

def Derives (x : Input) (h : History) (word : String) :=
  Enabled x h.1 h.2.1 ∧ Nominal.Licenses h.2.1 h.2.2 word

-- connects: Panini.Whole.EasternBase | Panini.Whole.Nominal | run_iff | Each path retains the place grant, vowel placement, exposed suffix, reconstructed stem and outer case history.
theorem run_iff (x : Input) (h : History) (word : String) :
    (h,word) ∈ grammar.run x ↔ Derives x h word := grammar.checked x h word

def Word (x : Input) (w : String) :=
  Eligible x ∧ ∃ a y s h, EasternBase.Derives (place x) a y ∧ Made y s ∧
    Nominal.Licenses ⟨s,.masc,x.row,x.count⟩ h w

theorem complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Word x w := by
  rw [grammar.realizes]
  change (∃ h, Derives x h w) ↔ _
  constructor
  · rintro ⟨⟨⟨a,y⟩,⟨s,g,r,n⟩,h⟩,⟨ok,d,f,rfl,rfl,rfl⟩,k⟩
    exact ⟨ok,a,y,s,h,d,f,k⟩
  · rintro ⟨ok,a,y,s,h,d,f,k⟩
    exact ⟨((a,y),⟨s,.masc,x.row,x.count⟩,h),⟨ok,d,f,rfl,rfl,rfl⟩,k⟩

theorem progress (x : Input) : Domain x ↔ ∃ w, Word x w := by
  simp only [← complete,grammar.realizes]
  exact (grammar.progress x).trans exists_comm

/-- The inner column cannot force the outer one. The external count
determines the latter at the occurrence targeted by this very locative. -/
-- connects: Panini.Whole.EasternBase | Panini.Whole.Attachment | two_numbers | The supported plural locative and the cardinal suP of the derivative are independently recoverable from every successful trace.
theorem two_numbers {x : Input} {h : History} {w : String} (d : Derives x h w) :
    x.ending = Nominal.cellIndex .loc .pl ∧ x.counted = x.focus ∧
    Nominal.Numbered x.count h.2.2.2.1.num ∧
    h.2.2.1 = Nominal.cellIndex x.row h.2.2.2.1.num := by
  obtain ⟨⟨ok,k,_,_,c,n⟩,⟨_,j,_,num,slot,eq⟩,_⟩ := d
  have e : h.2.2.2.1.num = j := congrArg Nominal.Affixed.num eq
  rw [e,← c,← n]
  exact ⟨source_plural ((EasternBase.progress _).mpr ⟨_,_,k⟩),ok.2.1,num,
    Fin.ext (slot.trans (Nominal.recitations _ _).1.symm)⟩

private theorem at_most_one {α : Type} (xs : List α) (a : α) (h : xs.Nodup)
    (ha : ∀ y ∈ xs, y = a) : xs.length ≤ 1 := by
  match xs with
  | [] | [_] => simp
  | u :: v :: us =>
    have e := (ha u (by simp)).trans (ha v (by simp)).symm
    exact ((List.nodup_cons.mp h).1 (by simp [e])).elim

theorem one_stem (x : Input) : (first.outputs x).length ≤ 1 := by
  change ((beginAt x).map Prod.snd).length ≤ 1
  rw [List.length_map,beginAt]
  split
  · rename_i g
    rw [List.length_map,EasternBase.run]
    split
    · rw [List.length_map]
      apply at_most_one _ _ (NorthPlace.bounded _).2
      intro y mem
      obtain ⟨v,h⟩ := (NorthPlace.complete _ _).mp mem
      exact winner ((gate_iff x).mp g).1 h
    · decide
  · decide

/-- Only the ablative singular has the two dental pause alternatives.
Each run uses one bounded place pass, two fixed-size affix recitations
at most, structural phoneme scans and one finite nominal pass per stem. -/
theorem size (x : Input) (ok : Domain x) :
    (grammar.outputs x).length = if x.row = .abl ∧ x.count = 1 then 2 else 1 := by
  have bound := one_stem x
  obtain ⟨t,m,k⟩ := (first_progress x).mp ok
  have mem : m ∈ first.outputs x := (first.realizes _ _).mpr ⟨t,k⟩
  have one : first.outputs x = [m] := by
    cases e : first.outputs x with
    | nil => simp [e] at mem
    | cons a as =>
      rw [e,List.length_cons] at bound
      have nil : as = [] := List.length_eq_zero_iff.mp (by omega)
      simp [e,nil] at mem
      rw [nil,mem]
  have ready : Nominal.Domain m := feeds x t m k
  obtain ⟨_,_,b,n,hb,hn,_⟩ := (Nominal.attachment.progress m).mp ready
  have sg : n = .sg ↔ x.count = 1 := by
    rw [← k.2.2.2.2.2]
    cases n <;> simp only [Nominal.Numbered] at hn <;> simp <;> omega
  rw [grammar,Pass.outputs_chain,one,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    Pass.outputs,List.length_map,Nominal.multiplicity false m b n hb hn,k.2.2.2.2.1]
  simp only [sg]

theorem bounded (x : Input) : (grammar.outputs x).length ≤ 2 := by
  by_cases ok : Domain x
  · rw [size x ok]
    split <;> decide
  · have nil : grammar.run x = [] := Classical.byContradiction fun h =>
      ok ((grammar.productive x).mpr h)
    simp [Pass.outputs,nil]

def east : Input := {land := .pancala,count := 1,row := .nom}
def madra : Input := {east with land := .madra}

theorem examples :
    grammar.outputs east = ["pūrvapāñcālakaḥ"] ∧
    grammar.outputs {east with reading := .all} = ["sarvapāñcālakaḥ"] ∧
    grammar.outputs {east with reading := .half} = ["ardhapāñcālakaḥ"] ∧
    grammar.outputs madra = ["paurvamadraḥ"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem counted_examples :
    grammar.outputs {east with count := 2} = ["pūrvapāñcālakau"] ∧
    grammar.outputs {east with count := 4,row := .instr} = ["pūrvapāñcālakaiḥ"] ∧
    grammar.outputs {madra with row := .instr} = ["paurvamadreṇa"] ∧
    grammar.outputs {madra with row := .abl} = ["paurvamadrāt","paurvamadrād"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem witness : Domain east := by
  apply (progress east).mpr
  exact ⟨_,(complete east _).mp (by rw [examples.1]; exact List.mem_singleton_self _)⟩

theorem rejected :
    grammar.outputs {east with ending := 18} = [] ∧
    grammar.outputs {east with ending := 17} = [] ∧
    grammar.outputs {east with links := []} = [] ∧
    grammar.outputs {east with counted := 1} = [] ∧
    grammar.outputs {east with count := 0} = [] ∧
    grammar.outputs {east with reading := .part} = [] ∧
    ¬ Word madra "paurvamadrakaḥ" ∧ ¬ Word east "pūrvapāñcālakāḥ" := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · rw [← complete,examples.2.2.2]
    decide
  · rw [← complete,examples.1]
    decide

end Panini.Whole.RegionWord
