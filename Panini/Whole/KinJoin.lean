import Panini.Whole.Pass
import Panini.Grammar.Phonemes
import Panini.Certified.Coordination
import Panini.Certified.WordJoins
import Panini.Certified.NominalBases
import Panini.Certified.WordEndings
import Panini.Certified.Retroflexion

/-!
# Two coordinated occurrences to an edited member and its contact

The two directions compete on the original sounds. Resolve 2.2.32–34
before considering the identified first member under 6.3.25–33.
The same phonemes supply SLP1 for ordering, IAST keys for association,
segmented current forms for replacement, and a typed window for 8.2.7–8
and the Soma case of 8.3.82. Keep both steps of ān → ā visible.

Kāśikā, Puṣpā edition, by sūtra text
* 2.2.29, 32–34, including the mātṛ preference in the last commentary
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
* 6.3.25–33, especially putra, Vāyu, vṛddhi overriding ī, the Viṣṇu
  proviso, the two Pṛthivī options, northern usage and the Vedic reversal
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
* 8.2.7–8 and 8.3.82, especially the actual long ī required before Soma
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/

Domain is the joined, mutual ca reading of two distinct nominative
singular occurrences, one referent each, seeking an edit from these
families. Both orders are tried. No free phrase, aggregate, ekaśeṣa,
other ordering supplements or default unedited compound is returned.
Absence of a result only denies this route. Genitive retention 21–24
is separate in Whole.Retention. We assume non-day nominal padas with
internal suP elided, no vocative, ordinary continuous contact, and the
lexical senses, ghi designations, customary pairing or co-recipients
and prior grade history supplied by analysis. A grade records the
actual replacement of the part before an unchanged final. We do not
derive or validate that history. Kin terms enter ungraded. The only
external endings included are the two special parent duals and their
ordinary comparator, taking -arau as given. Elsewhere the result keeps
the two stem windows, with no general sandhi, accent or inflection.
-/

namespace Panini.Whole.KinJoin

open Panini.Batch Panini.Certified
open B126 (Phone Form)
open Grammar.Phonemes (from126)
open Integration

def roman (p : Phone) := Nasal.iast (from126 p)
def script (p : Phone) := Strong.slp (from126 p)
def text (s : Form) := String.join (s.map roman)

structure Entry where
  id : Nat
  front : Form
  last : Phone
  slot : Option B023.Vibhakti := some .nom
  ghi : Bool := false
  role : B145.Role := .other
  god : Bool := false
  graded : Option Form := none

def Entry.base (a : Entry) := a.front ++ [a.last]
def Entry.key (a : Entry) := text a.base
def Entry.body (a : Entry) := a.graded.getD a.front
def Entry.live (a : Entry) := a.body ++ [a.last]
def Entry.code (a : Entry) := a.base.map script
def Entry.word (a : Entry) : Coordination.Word := ⟨a.id,a.key,a.slot⟩
def Entry.member (a : Entry) : Coordination.Member := ⟨a.id,a.code,a.slot,none⟩

structure Input where
  a : Entry
  b : Entry
  sense : Option B023.Ca := some .itaretara
  customary : Bool := false
  offerings : List (List String) := []
  northern : Bool := false
  vedic : Bool := false

def orient (x : Input) (d : Bool) : Input :=
  if d then {x with a := x.b, b := x.a} else x

def formed (x : Input) :=
  x.a.id != x.b.id &&
  Coordination.coordinate ⟨⟨[x.a.word,x.b.word],x.sense⟩,.join .dvandva [x.a.id,x.b.id]⟩ &&
  x.a.slot.getD .nom == .nom && x.b.slot.getD .nom == .nom && x.sense != some .samahara

def Formed (x : Input) :=
  x.a.id ≠ x.b.id ∧ x.a.slot = some .nom ∧ x.b.slot = some .nom ∧
    x.sense = some .itaretara

theorem form_iff (x : Input) : formed x = true ↔ Formed x := by
  have nom (s : Option B023.Vibhakti) :
      ((∃ c, s = some c) ∧ s.getD .nom = .nom) ↔ s = some .nom := by
    cases s <;> simp
  simp [formed,Coordination.exactCoordination.iff_spec,Coordination.coordinateSpec,
    Coordination.Many,Coordination.Choice,Entry.word,Formed]
  have ca : (x.sense = some .itaretara ∨ x.sense = some .samahara) ∧
      x.sense ≠ some .samahara ↔ x.sense = some .itaretara := by
    constructor
    · rintro ⟨a|a,h⟩
      · exact a
      · contradiction
    · rintro h
      simp [h]
  conv =>
    rhs
    rw [← nom x.a.slot,← nom x.b.slot,← ca]
  simp only [ne_eq,and_assoc,and_left_comm,and_comm]

def members (x : Input) := [x.a.member,x.b.member]
def marks (x : Input) := ([x.a,x.b].filter Entry.ghi).map Entry.id
def order (x : Input) (d : Bool) : Coordination.Ordering :=
  {kind := .dvandva,members := members x,proposed := members (orient x d),ghi := marks x}

def Minima (x : Input) := ∃ m ∈ members x, Coordination.Least (members x) m
def OpenA (x : Input) := ∃ m ∈ members x, Coordination.VowelA m
def Marked (x : Input) := ∃ m ∈ members x, m.id ∈ marks x

/-- Successive implications express priority even when several directives
would independently prefer different leading occurrences. -/
def Preferred (x : Input) (d : Bool) :=
  let m := (orient x d).a.member
  (Minima x → Coordination.Least (members x) m) ∧
  (¬ Minima x → OpenA x → Coordination.VowelA m) ∧
  (¬ Minima x → ¬ OpenA x → Marked x → m.id ∈ marks x)

theorem preserves (x : Input) (d : Bool) : Coordination.Preserves (order x d) := by
  refine ⟨⟨_,_,[],rfl⟩,List.perm_iff_count.mp ?_⟩
  cases d
  · exact .refl _
  · exact List.Perm.swap _ _ []

theorem leads (x : Input) (d : Bool) (p : Coordination.Member → Prop) :
    Coordination.First p (order x d) ↔ p (orient x d).a.member := by
  simp only [Coordination.First,preserves,true_and]
  simp [order,members]

theorem priority_iff (x : Input) (d : Bool) :
    Coordination.orderedDvandva (order x d) = true ↔ Preferred x d := by
  have h₁ : (order x d).members.any (Coordination.shortest (order x d).members) = true ↔
      Minima x := by simp only [List.any_eq_true,Coordination.shortest_iff]; rfl
  have h₂ : (order x d).members.any Coordination.acA = true ↔ OpenA x := by
    simp only [List.any_eq_true,Coordination.acA_iff]; rfl
  have h₃ : (order x d).members.any (fun m => (order x d).ghi.contains m.id) = true ↔
      Marked x := by simp only [List.any_eq_true,List.contains_iff]; rfl
  have k : (order x d).kind = .dvandva := rfl
  unfold Coordination.orderedDvandva
  split
  · rename_i h
    simp only [Coordination.exactFewest.iff_spec,Coordination.shortSpec,leads,k,
      Preferred,(h₁.mp h)]
    simp [order]
  · rename_i h
    have n := mt h₁.mpr h
    split
    · rename_i a
      simp [Coordination.exactAcA.iff_spec,Coordination.acASpec,leads,k,
        Preferred,n,h₂.mp a]
    · rename_i a
      have no := mt h₂.mpr a
      split
      · rename_i g
        simp [Coordination.exactGhi.iff_spec,Coordination.ghiSpec,leads,k,
          Preferred,n,no,h₃.mp g]
        rfl
      · rename_i g
        simp [Coordination.permutation_iff,preserves,k,Preferred,n,no,mt h₃.mpr g]

/-! The following helpers operate inside the joined branch. Their first
argument is already in the proposed linear order. -/

def site (j : Input) : WordJoins.Pair :=
  {left := j.a.key, right := j.b.key, current := j.a.live.map roman,
   first := j.a.role, second := j.b.role, godLeft := j.a.god, godRight := j.b.god,
   customary := j.customary, recipients := j.offerings, rightVrddhi := j.b.graded.isSome}

def proposal (j : Input) (s : Form) (protect := false) : WordJoins.Change :=
  ⟨site j,s.map roman,protect⟩

def an (j : Input) := j.a.body ++ [.aa,Phone.p .n]

def kin (j : Input) :=
  !j.a.god && !j.b.god && j.a.graded.isNone && j.b.graded.isNone &&
    WordJoins.edit WordJoins.linked ["ā","n"] (proposal j (an j))

def Family (j : Input) :=
  j.a.god = false ∧ j.b.god = false ∧ j.a.graded = none ∧ j.b.graded = none ∧
  WordJoins.FinalR j.a.key ∧ WordJoins.Relation j.a.role ∧ WordJoins.Relation j.b.role ∧
  (WordJoins.FinalR j.b.key ∨ j.b.key = "putra")

theorem changed (j : Input) (s : Form) :
    WordJoins.Changed (proposal j (j.a.body ++ s)) (s.map roman) := by
  refine ⟨j.a.body.map roman,roman j.a.last,?_,List.map_append,rfl⟩
  simp [proposal,site,Entry.live]

theorem kin_iff (j : Input) : kin j = true ↔ Family j := by
  have e : WordJoins.Changed (proposal j (an j)) ["ā","n"] := changed j [.aa,.p .n]
  simp only [kin,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,
    WordJoins.exactPaired.iff_spec,WordJoins.Paired,e,and_true,and_assoc]
  exact iff_of_eq (by simp [proposal,site,Family])

def gods (j : Input) := WordJoins.edit WordJoins.allowedGods ["ā","n"] (proposal j (an j))

def Divine (j : Input) :=
  j.a.god = true ∧ j.b.god = true ∧
    (j.customary = true ∨ ∃ r ∈ j.offerings, j.a.key ∈ r ∧ j.b.key ∈ r) ∧
    j.a.key ≠ "vāyu" ∧ j.b.key ≠ "vāyu"

theorem gods_iff (j : Input) : gods j = true ↔ Divine j := by
  have e : WordJoins.Changed (proposal j (an j)) ["ā","n"] := changed j [.aa,.p .n]
  simp only [gods,WordJoins.exactGods.iff_spec,WordJoins.Deities,e,and_true]
  simp [proposal,site,WordJoins.Gods,Divine,and_assoc]

theorem apart {j : Input} (k : Family j) (g : Divine j) : False :=
  Bool.false_ne_true (k.1.symm.trans g.1)

theorem association {j : Input} (g : Divine j) : WordJoins.Gods (site j) :=
  ⟨g.1,g.2.1,g.2.2.1⟩

inductive Move where
  | related | north | verse | sacred | longI | shortI | sky | divas | dawn
  deriving DecidableEq

def heaven : Form := [.p .d,.p .y,.aa,.p .v,.aa]
def day : Form := [.p .d,.p .i,.p .v,.p .a,.p .s]
def morning : Form := [.p .u,.p .«ṣ»,.aa,.p .s,.aa]
def ar (a : Entry) (p : Phone) := a.front ++ [.p .a, .p .r, p]

def raw (j : Input) : Move → Form
  | .related | .sacred => an j
  | .north => ar j.a (.p .a)
  | .verse => ar j.a .aa
  | .longI => j.a.body ++ [.ii]
  | .shortI => j.a.body ++ [.p .i]
  | .sky => heaven
  | .divas => day
  | .dawn => morning

def mother (j : Input) := j.a.code == "mAtf".toList && j.b.code == "pitf".toList
def father (j : Input) := j.a.code == "pitf".toList && j.b.code == "mAtf".toList

def Mother (j : Input) := j.a.code = "mAtf".toList ∧ j.b.code = "pitf".toList
def Father (j : Input) := j.a.code = "pitf".toList ∧ j.b.code = "mAtf".toList

def latter (j : Input) : Move → Form
  | .north => ar j.b (.p .au)
  | .verse => ar j.b .aa
  | .related => if mother j then ar j.b (.p .au) else j.b.live
  | _ => j.b.live

/-- The dual grant checks the *actual concatenation* of the two proposed
member windows. Within the mutual binary branch the number is dual. -/
def parents (j : Input) (t : Move) : NominalBases.Parents :=
  ⟨j.a.code,j.b.code,true,true,j.northern,j.vedic,((raw j t) ++ latter j t).map script⟩

def northern (j : Input) := NominalBases.pair false (parents j .north)
def reverseGrant (j : Input) := NominalBases.pair true (parents j .verse)

theorem before_last (a : Entry) : a.front.map script = a.code.dropLast := by
  simp [Entry.code,Entry.base]

theorem north_iff (j : Input) : northern j = true ↔ Mother j ∧ j.northern = true := by
  rw [northern,NominalBases.exactNorthern.iff_spec]
  change (true = true ∧ true = true ∧ j.northern = true ∧ j.a.code = _ ∧
    j.b.code = _ ∧ (ar j.a (.p .a) ++ ar j.b (.p .au)).map script = _) ↔ _
  constructor
  · exact fun h => ⟨⟨h.2.2.2.1,h.2.2.2.2.1⟩,h.2.2.1⟩
  · rintro ⟨⟨a,b⟩,n⟩
    refine ⟨rfl,rfl,n,a,b,?_⟩
    simp only [ar,List.map_append,before_last,a,b]
    rfl

theorem reverse_iff (j : Input) :
    reverseGrant j = true ↔ Father j ∧ j.vedic = true := by
  rw [reverseGrant,NominalBases.exactFather.iff_spec]
  change (true = true ∧ true = true ∧ j.vedic = true ∧ j.a.code = _ ∧
    j.b.code = _ ∧ (ar j.a .aa ++ ar j.b .aa).map script = _) ↔ _
  constructor
  · exact fun h => ⟨⟨h.2.2.2.1,h.2.2.2.2.1⟩,h.2.2.1⟩
  · rintro ⟨⟨a,b⟩,n⟩
    refine ⟨rfl,rfl,n,a,b,?_⟩
    simp only [ar,List.map_append,before_last,a,b]
    rfl

def relations (j : Input) : List Move :=
  if father j then (if reverseGrant j then [.verse] else [])
  else if northern j then [.north] else [.related]

def RelationEdit (j : Input) (t : Move) :=
  (Father j ∧ j.vedic = true ∧ t = .verse) ∨
  (¬ Father j ∧ ((Mother j ∧ j.northern = true) ∧ t = .north ∨
    ¬(Mother j ∧ j.northern = true) ∧ t = .related))

theorem relations_iff (j : Input) (t : Move) : t ∈ relations j ↔ RelationEdit j t := by
  have f : father j = true ↔ Father j := by simp [father,Father]
  unfold relations
  by_cases h : Father j
  · rw [if_pos (f.mpr h)]
    by_cases v : j.vedic = true
    · rw [if_pos ((reverse_iff j).mpr ⟨h,v⟩)]
      simp [RelationEdit,h,v]
    · rw [if_neg (fun a => v ((reverse_iff j).mp a).2)]
      simp [RelationEdit,h,v]
  · rw [if_neg (mt f.mp h)]
    by_cases m : Mother j ∧ j.northern = true
    · rw [if_pos ((north_iff j).mpr m)]
      simp [RelationEdit,h,m.1,m.2]
    · rw [if_neg (mt (north_iff j).mp m)]
      simp [RelationEdit,h,m]

def short (j : Input) := WordJoins.edit WordJoins.shortI ["i"] (proposal j (raw j .shortI))
def long (j : Input) := WordJoins.edit WordJoins.longI ["ī"] (proposal j (raw j .longI))
def Short (j : Input) :=
  j.a.key = "agni" ∧ (∃ p, j.b.graded = some p) ∧ j.b.key ≠ "viṣṇu"
def Long (j : Input) :=
  j.a.key = "agni" ∧ (j.b.key = "soma" ∨ j.b.key = "varuṇa")

theorem short_iff (j : Input) (g : Divine j) : short j = true ↔ Short j := by
  have e : WordJoins.Changed (proposal j (raw j .shortI)) ["i"] := changed j [.p .i]
  simp only [short,WordJoins.exactShortAgni.iff_spec,WordJoins.ShortI,WordJoins.Fire,e,and_true]
  simp only [proposal,association g,true_and]
  simp [site,Short,Option.isSome_iff_exists]

theorem long_iff (j : Input) (g : Divine j) : long j = true ↔ Long j := by
  have e : WordJoins.Changed (proposal j (raw j .longI)) ["ī"] := changed j [.ii]
  simp only [long,WordJoins.exactAgni.iff_spec,WordJoins.LongI,WordJoins.Fire,e,and_true]
  simp only [proposal,association g,true_and]
  simp [site,Long]

def sky (j : Input) := WordJoins.whole "div" [WordJoins.sky] (proposal j heaven)
def earth (j : Input) := WordJoins.earth (proposal j day true)
def dawn (j : Input) := WordJoins.whole "uṣas" [WordJoins.dawn] (proposal j morning)

theorem sky_iff (j : Input) (g : Divine j) : sky j = true ↔ j.a.key = "div" := by
  have e : heaven.map roman = ["d","y","ā","v","ā"] := rfl
  simp only [sky,WordJoins.exactSky.iff_spec,WordJoins.Sky,WordJoins.FromGod,
    proposal,association g,e]
  simp [site]

theorem earth_iff (j : Input) (g : Divine j) :
    earth j = true ↔ j.b.key = "pṛthivī" ∧ j.a.key = "div" := by
  have e : day.map roman = ["d","i","v","a","s"] := rfl
  simp only [earth,WordJoins.exactEarth.iff_spec,WordJoins.Earth,WordJoins.FromGod,
    proposal,association g,e]
  simp [site]

theorem dawn_iff (j : Input) (g : Divine j) : dawn j = true ↔ j.a.key = "uṣas" := by
  have e : morning.map roman = ["u","ṣ","ā","s","ā"] := rfl
  simp only [dawn,WordJoins.exactDawn.iff_spec,WordJoins.Dawn,WordJoins.FromGod,
    proposal,association g,e]
  simp [site]

def ordinary (j : Input) : Move :=
  if sky j then .sky else if dawn j then .dawn else if short j then .shortI
  else if long j then .longI else .sacred

def sacred (j : Input) : List Move := ordinary j :: (if earth j then [.divas] else [])

def DivineEdit (j : Input) (t : Move) :=
  (j.a.key = "div" ∧ (t = .sky ∨ (j.b.key = "pṛthivī" ∧ t = .divas))) ∨
  (j.a.key = "uṣas" ∧ t = .dawn) ∨
  (j.a.key ≠ "div" ∧ j.a.key ≠ "uṣas" ∧
    ((Short j ∧ t = .shortI) ∨ (¬ Short j ∧ Long j ∧ t = .longI) ∨
     (¬ Short j ∧ ¬ Long j ∧ t = .sacred)))

theorem sacred_iff (j : Input) (g : Divine j) (t : Move) :
    t ∈ sacred j ↔ DivineEdit j t := by
  have alt : t ∈ (if earth j then [Move.divas] else []) ↔
      (j.b.key = "pṛthivī" ∧ j.a.key = "div") ∧ t = .divas := by
    rw [← earth_iff j g]
    split <;> simp_all
  simp only [sacred,List.mem_cons,alt,DivineEdit,ordinary]
  by_cases a : j.a.key = "div"
  · rw [if_pos ((sky_iff j g).mpr a)]
    simp [a]
  rw [if_neg (mt (sky_iff j g).mp a)]
  by_cases b : j.a.key = "uṣas"
  · rw [if_pos ((dawn_iff j g).mpr b)]
    simp [a,b]
  rw [if_neg (mt (dawn_iff j g).mp b)]
  by_cases c : Short j
  · rw [if_pos ((short_iff j g).mpr c)]
    simp [a,b,c]
  rw [if_neg (mt (short_iff j g).mp c)]
  split
  · rename_i h
    simp [a,b,c,(long_iff j g).mp h]
  · rename_i h
    simp [a,b,c,mt (long_iff j g).mpr h]

def select (j : Input) : List Move :=
  if kin j then relations j else if gods j then sacred j else []

def Title (j : Input) (t : Move) :=
  (Family j ∧ RelationEdit j t) ∨ (Divine j ∧ DivineEdit j t)

def Eligible (j : Input) :=
  (Family j ∧ (Father j → j.vedic = true)) ∨ Divine j

theorem select_iff (j : Input) (t : Move) : t ∈ select j ↔ Title j t := by
  unfold select
  split
  · rename_i h
    have k := (kin_iff j).mp h
    have no : ¬ Divine j := apart k
    simp [Title,k,no,relations_iff]
  · rename_i h
    have no := mt (kin_iff j).mpr h
    split
    · rename_i a
      have g := (gods_iff j).mp a
      simp [Title,no,g,sacred_iff j g]
    · rename_i a
      simp [Title,no,mt (gods_iff j).mpr a]

theorem eligible_iff (j : Input) : Eligible j ↔ ∃ t, Title j t := by
  constructor
  · rintro (⟨k,v⟩|g)
    · by_cases f : Father j
      · exact ⟨.verse,.inl ⟨k,.inl ⟨f,v f,rfl⟩⟩⟩
      · by_cases m : Mother j ∧ j.northern = true
        · exact ⟨.north,.inl ⟨k,.inr ⟨f,.inl ⟨m,rfl⟩⟩⟩⟩
        · exact ⟨.related,.inl ⟨k,.inr ⟨f,.inr ⟨m,rfl⟩⟩⟩⟩
    · exact ⟨ordinary j,.inr ⟨g,(sacred_iff j g _).mp List.mem_cons_self⟩⟩
  · rintro ⟨_,⟨k,⟨_,v,_⟩|⟨no,_⟩⟩|⟨g,_⟩⟩
    · exact .inl ⟨k,fun _ => v⟩
    · exact .inl ⟨k,fun f => (no f).elim⟩
    · exact .inr g

/-! Carry the effective last segment to both later tests. -/

def locus (s : Form) : WordEndings.Nominal :=
  {front := s.dropLast, last := s.getLast?.getD (.p .a),
   furtherMember := true, out := s.dropLast}

def loss (s : Form) :=
  let q := locus s
  WordEndings.dropN q && !WordEndings.preserveN {q with out := s}

def audible (s : Form) := if loss s then s.dropLast else s

def Audible (s o : Form) :=
  (∃ u, s = u ++ [.p .n] ∧ o = u) ∨ (s.getLast? ≠ some (.p .n) ∧ o = s)

theorem loss_iff (s : Form) : loss s = true ↔ s.getLast? = some (.p .n) := by
  simp only [loss,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    WordEndings.exactDropN.iff_spec,WordEndings.exactPreserveN.iff_spec,
    WordEndings.DropNSpec,WordEndings.PreserveNSpec,WordEndings.FinalN,locus]
  cases s.getLast? <;> simp

theorem audible_iff (s o : Form) : o = audible s ↔ Audible s o := by
  unfold audible
  split
  · rename_i h
    obtain ⟨u,rfl⟩ := List.getLast?_eq_some_iff.mp ((loss_iff s).mp h)
    simp [Audible]
  · rename_i h
    have ne := mt (loss_iff s).mpr h
    have no : ¬ ∃ u, s = u ++ [.p .n] ∧ o = u := by
      rintro ⟨u,e,_⟩
      exact ne (List.getLast?_eq_some_iff.mpr ⟨u,e⟩)
    simp [Audible,no,ne]

def window (j : Input) (f r : Form) : Retroflexion.Pair :=
  {first := j.a.key, second := j.b.key,
   lastOfFirst := (f.getLast?.map Retroflexion.Letter.simple).getD .other,
   site := {focus := (r.head?.map Retroflexion.Letter.simple).getD .other,
            after := r.tail.map Retroflexion.Letter.simple,
            out := Retroflexion.lit .«ṣ» :: r.tail.map Retroflexion.Letter.simple}}

def sharp (j : Input) (f r : Form) :=
  j.b.key == "soma" && Retroflexion.fire (window j f r)

def Sharp (j : Input) (f r : Form) :=
  j.a.key = "agni" ∧ j.b.key = "soma" ∧ f.getLast? = some .ii ∧ r.head? = some (.p .s)

theorem sharp_iff (j : Input) (f r : Form) : sharp j f r = true ↔ Sharp j f r := by
  simp only [sharp,Bool.and_eq_true,beq_iff_eq,Retroflexion.exactFire.iff_spec,
    Retroflexion.FireSpec,Retroflexion.Input,Retroflexion.Joined,Retroflexion.Adjacent,
    Retroflexion.Result,window,Sharp]
  by_cases s : j.b.key = "soma"
  · cases f.getLast? <;> cases r.head? <;> simp [s,Retroflexion.lit,and_comm,and_left_comm,and_assoc]
  · simp [s]

def contact (j : Input) (f r : Form) := if sharp j f r then .p .«ṣ» :: r.tail else r

def Contact (j : Input) (f r o : Form) :=
  (Sharp j f r ∧ o = .p .«ṣ» :: r.tail) ∨ (¬Sharp j f r ∧ o = r)

theorem contact_iff (j : Input) (f r o : Form) :
    o = contact j f r ↔ Contact j f r o := by
  unfold contact Contact
  rw [← sharp_iff]
  split <;> simp_all

structure Answer where
  first : Nat
  second : Nat
  draft : Form
  left : Form
  right : Form
  protectedS : Bool
  deriving DecidableEq

def write (j : Input) (t : Move) : Answer :=
  let s := raw j t
  let f := audible s
  ⟨j.a.id,j.b.id,s,f,contact j f (latter j t),t == .divas⟩

/-- A final-only replacement has to exhibit the untouched prefix. -/
def Replaces (s tail o : Form) :=
  ∃ f p, s = f ++ [p] ∧ o = f ++ tail

theorem replaces_iff (f : Form) (p : Phone) (tail o : Form) :
    Replaces (f ++ [p]) tail o ↔ o = f ++ tail := by
  constructor
  · rintro ⟨u,_,h,rfl⟩
    have e := congrArg List.dropLast h
    simp at e
    rw [e]
  · exact fun h => ⟨f,p,rfl,h⟩

def Draft (j : Input) (t : Move) (o : Form) : Prop :=
  match t with
  | .related | .sacred => Replaces j.a.live [.aa,.p .n] o
  | .north => Replaces j.a.base [.p .a,.p .r,.p .a] o
  | .verse => Replaces j.a.base [.p .a,.p .r,.aa] o
  | .longI => Replaces j.a.live [.ii] o
  | .shortI => Replaces j.a.live [.p .i] o
  | .sky => o = [.p .d,.p .y,.aa,.p .v,.aa]
  | .divas => o = [.p .d,.p .i,.p .v,.p .a,.p .s]
  | .dawn => o = [.p .u,.p .«ṣ»,.aa,.p .s,.aa]

def Following (j : Input) (t : Move) (o : Form) : Prop :=
  match t with
  | .verse => Replaces j.b.base [.p .a,.p .r,.aa] o
  | .north => Replaces j.b.base [.p .a,.p .r,.p .au] o
  | .related => (Mother j ∧ Replaces j.b.base [.p .a,.p .r,.p .au] o) ∨
      (¬ Mother j ∧ o = j.b.live)
  | _ => o = j.b.live

theorem draft_iff (j : Input) (t : Move) (o : Form) : Draft j t o ↔ o = raw j t := by
  cases t <;> simp [Draft,Entry.base,Entry.live,replaces_iff,raw,an,ar,heaven,day,morning]

theorem following_iff (j : Input) (t : Move) (o : Form) :
    Following j t o ↔ o = latter j t := by
  have m : mother j = true ↔ Mother j := by simp [mother,Mother]
  cases t <;> simp [Following,Entry.base,replaces_iff,latter,ar,← m]
  split <;> simp_all

def Printed (j : Input) (t : Move) (o : Answer) :=
  o.first = j.a.id ∧ o.second = j.b.id ∧ Draft j t o.draft ∧
  Audible o.draft o.left ∧ (∃ r, Following j t r ∧ Contact j o.left r o.right) ∧
  (o.protectedS = true ↔ t = .divas)

theorem print_iff (j : Input) (t : Move) (o : Answer) : write j t = o ↔ Printed j t o := by
  have protect (b : Bool) : (b = true ↔ t = .divas) ↔ (t == .divas) = b := by
    cases b <;> simp
  rcases o with ⟨i,k,s,f,r,b⟩
  simp only [write,Printed,Answer.mk.injEq,draft_iff,following_iff,exists_eq_left,
    ← audible_iff,← contact_iff,protect]
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

abbrev Trace := Bool × Move

def candidates (x : Input) (d : Bool) : List Move :=
  if formed x && Coordination.orderedDvandva (order x d) then select (orient x d) else []

def branch (x : Input) (d : Bool) : List (Trace × Answer) :=
  (candidates x d).map (fun t => ((d,t),write (orient x d) t))

def run (x : Input) := branch x false ++ branch x true

def Admits (x : Input) (d : Bool) :=
  Formed x ∧ Preferred x d ∧ Eligible (orient x d)

def Derives (x : Input) (r : Trace) (o : Answer) :=
  Formed x ∧ Preferred x r.1 ∧ Title (orient x r.1) r.2 ∧ Printed (orient x r.1) r.2 o

-- connects: Panini.Certified.Coordination | Panini.Certified.WordJoins | candidates_iff | The ordered occurrence selected by three priorities supplies both the current phonemes and the lexical keys for the competing replacements.
-- connects: Panini.Certified.NominalBases | Panini.Certified.WordJoins | candidates_iff | The northern dual displaces ordinary ān on the mother-first order and the exceptional father-first order requires the Vedic grant.
theorem candidates_iff (x : Input) (d : Bool) (t : Move) :
    t ∈ candidates x d ↔ Formed x ∧ Preferred x d ∧ Title (orient x d) t := by
  unfold candidates
  split
  · rename_i h
    rw [Bool.and_eq_true,form_iff,priority_iff] at h
    simp [h.1,h.2,select_iff]
  · rename_i h
    rw [Bool.and_eq_true,form_iff,priority_iff] at h
    exact iff_of_false (List.not_mem_nil) (fun z => h ⟨z.1,z.2.1⟩)

-- connects: Panini.Certified.WordJoins | Panini.Certified.WordEndings | run_iff | Retain the first-member ān trace through actual nominal n deletion and tie both windows to the original occurrences.
-- connects: Panini.Certified.WordJoins | Panini.Certified.Retroflexion | run_iff | Feed the winning Agni final to the initial s of the actual second member.
theorem run_iff (x : Input) (r : Trace) (o : Answer) :
    (r,o) ∈ run x ↔ Derives x r o := by
  rcases r with ⟨d,t⟩
  cases d <;> simp [run,branch,List.mem_map,candidates_iff,print_iff,Derives,and_assoc]
  all_goals
    intro _ _
    constructor
    · rintro ⟨u,h,rfl,k⟩
      exact ⟨h,k⟩
    · rintro ⟨h,k⟩
      exact ⟨t,h,rfl,k⟩

theorem progress (x : Input) :
    (∃ d, Admits x d) ↔ ∃ r o, Derives x r o := by
  constructor
  · rintro ⟨d,c,p,e⟩
    obtain ⟨t,a⟩ := (eligible_iff _).mp e
    exact ⟨(d,t),_,c,p,a,(print_iff _ _ _).mp rfl⟩
  · rintro ⟨⟨d,t⟩,_,c,p,a,_⟩
    exact ⟨d,c,p,(eligible_iff _).mpr ⟨t,a⟩⟩

def machine : Pass Input Trace Answer where
  accepts x := ∃ d, Admits x d
  allows := Derives
  run := run
  checked := run_iff
  progress := progress

theorem continues (x : Input) (d : Bool) :
    Admits x d ↔ ∃ t o, ((d,t),o) ∈ run x := by
  simp only [run_iff]
  constructor
  · rintro ⟨c,p,e⟩
    obtain ⟨t,a⟩ := (eligible_iff _).mp e
    exact ⟨t,_,c,p,a,(print_iff _ _ _).mp rfl⟩
  · rintro ⟨t,_,c,p,a,_⟩
    exact ⟨c,p,(eligible_iff _).mpr ⟨t,a⟩⟩

/-- Two orders, at most two replacements per order. Every search within a
test is over the given finite lists of phonemes, words or offering rows. -/
theorem bound (x : Input) : (run x).length ≤ 4 := by
  have b (d : Bool) : (branch x d).length ≤ 2 := by
    simp only [branch,List.length_map,candidates]
    split
    · unfold select
      split
      · unfold relations
        split <;> split <;> decide
      · split
        · unfold sacred
          split <;> simp
        · decide
    · decide
  rw [run,List.length_append]
  exact Nat.add_le_add (b false) (b true)

/-! Worked joins. The first two strings distinguish the pre-deletion
and audible left sides. The last one is the right window after contact. -/

def report (x : Input) :=
  (machine.outputs x).map fun o => (text o.draft,text o.left,text o.right,o.protectedS)

private def dad : Entry :=
  {id := 7,front := [.p .p,.p .i,.p .t],last := .p .«ṛ»,role := .kin}
private def mom : Entry :=
  {id := 8,front := [.p .m,.aa,.p .t],last := .p .«ṛ»,role := .kin}
private def son : Entry :=
  {id := 9,front := [.p .p,.p .u,.p .t,.p .r],last := .p .a,role := .kin}
private def family : Input := {a := dad,b := mom}
private def agni : Entry :=
  {id := 41,front := [.p .a,.p .g,.p .n],last := .p .i,god := true,ghi := true}
private def soma : Entry :=
  {id := 42,front := [.p .s,.p .o,.p .m],last := .p .a,god := true}
private def indra : Entry :=
  {id := 43,front := [.p .i,.p .n,.p .d,.p .r],last := .p .a,god := true}
private def air : Entry :=
  {id := 44,front := [.p .v,.aa,.p .y],last := .p .u,god := true,ghi := true}
private def varuna : Entry :=
  {id := 45,front := [.p .v,.p .a,.p .r,.p .u,.p .«ṇ»],last := .p .a,god := true}
private def offering : Input := {a := soma,b := agni,offerings := [["soma","agni"]]}
private def world : Input :=
  {a := {id := 10,front := [.p .p,.p .«ṛ»,.p .th,.p .i,.p .v],last := .ii,god := true},
   b := {id := 11,front := [.p .d,.p .i],last := .p .v,god := true},customary := true}

theorem kin_controls :
    report {a := dad,b := son} = [("pitān","pitā","putra",false)] ∧
    report family = [("mātān","mātā","pitarau",false)] ∧
    report {family with northern := true} = [("mātara","mātara","pitarau",false)] ∧
    report {family with vedic := true} =
      [("pitarā","pitarā","mātarā",false),("mātān","mātā","pitarau",false)] ∧
    report {a := dad,b := {son with role := .other}} = [] := by decide

theorem gods_controls :
    report offering = [("agnī","agnī","ṣoma",false)] ∧
    report {offering with offerings := [["soma"],["agni"]]} = [] ∧
    report {a := agni,b := air,customary := true} = [] ∧
    report {a := agni,b := indra,customary := true} = [("indrān","indrā","agni",false)] ∧
    report world = [("dyāvā","dyāvā","pṛthivī",false),("divas","divas","pṛthivī",true)] := by
  decide

theorem grade_controls :
    report {a := agni,b := varuna,customary := true} = [("agnī","agnī","varuṇa",false)] ∧
    report {a := {agni with graded := some [.aa,.p .g,.p .n]},
            b := {varuna with graded := some [.p .v,.aa,.p .r,.p .u,.p .«ṇ»]},customary := true} =
      [("āgni","āgni","vāruṇa",false)] := by decide

/-- A changed prior vowel alone is insufficient for 6.3.28. Even a graded
second member loses that ground at Viṣṇu. A right Soma after short i
does not receive ṣ on the specific 8.3.82 route. -/
theorem overrides :
    let v : Entry := {id := 46,front := [.p .v,.p .i,.p .«ṣ»,.p .«ṇ»],last := .p .u,
                      ghi := true,god := true,graded := some [.p .v,.p .ai,.p .«ṣ»,.p .«ṇ»]}
    let f := {agni with graded := some [.aa,.p .g,.p .n]}
    candidates {a := f,b := varuna,customary := true} false = [.longI] ∧
    candidates {a := f,b := v,customary := true} false = [.sacred] ∧
    report {a := f,b := {soma with graded := some [.p .s,.p .au,.p .m]},customary := true} =
      [("āgni","āgni","sauma",false)] := by decide

theorem coordination_controls :
    run {offering with sense := some .anvacaya} = [] ∧
    run {offering with sense := some .samahara} = [] ∧
    run {offering with b := {agni with slot := none}} = [] ∧
    run {offering with b := {agni with id := soma.id}} = [] ∧
    branch offering false = [] := by decide

theorem witness :
    Admits offering true ∧
    ∃ o, ((true,.longI),o) ∈ run offering ∧ o.first = agni.id ∧ o.second = soma.id ∧
      text o.left = "agnī" ∧ text o.right = "ṣoma" := by
  have h : ((true,Move.longI),write (orient offering true) .longI) ∈ run offering := by decide
  exact ⟨(continues _ _).mpr ⟨_,_,h⟩,_,h,rfl,rfl,rfl,rfl⟩

end Panini.Whole.KinJoin
