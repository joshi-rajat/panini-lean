import Panini.Certified.RegionalDerivation
import Panini.Whole.Descendant

/-!
# The genitive at the boundary of 4.3.120–133

A supported reading in context opens tasya idam. At the same occurrence we
first admit the background aṇ, ratha yat or community vuñ. The initial
offer is carried into selection, including cancellation on a pupil reading.
Śākala's second choice is a grant even when the first pass did not grant
vuñ. The Ātharvaṇika edit belongs to its grant alone. The contrast at 134
is restricted to the changed state of the two plough terms, at the stage of
the background aṇ, before further material prescriptions.

Readings follow the Kāśikā on 4.3.120–134, especially the meanings of
patra, the restriction on devāsura, the four corporate uses including ghoṣa,
the two Śākala alternatives and the return to hala/sīra at 134.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
See also the discussion of expressed association and pupil cancellation in
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.120.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.130.htm

This is the chosen derivation branch with aṇ as the only background grant.
Stem keys are disambiguated IAST citations. Compound segmentation, carrier
sense, dvandva class, school identity, lexical citation of an already
derived family word, and the contextual semantic index are given. A family
source must retain a gotra layer on this token. The optional upstream
interface below reconstructs the layers with Descendant. No spelling
reconstruction from that history is assumed. We omit other inherited
grants, additional vārttikas, young-layer adjustments at this new site,
and inflection, accent, grading and surface realization. The scope excludes
intersections of a named lineage exception with the corporate exception.
There is no automatic retreat from an unsupported special reading to a
different interpretation, e.g. a text made by someone or a plant product.
-/

namespace Panini.Whole.Belonging

open Panini.Certified
open Panini.Certified.Materials

inductive Origin where
  | noun (parts : Option (FirstMember × String)) (use : FirstMember)
  | coordinate (kind : Compound)
  | school
  | lineage (history : Descendant.Word)
  deriving DecidableEq

structure Input where
  f : Frame
  origin : Origin := .noun none .other
  intended : Nat := 1
  expressed : List Nat := [1]
  index : List RegionalDerivation.Entry := []

def Input.group (x : Input) : Group :=
  match x.origin with
  | .school => .school
  | .lineage _ => .gotra
  | _ => .other

def Input.ending (x : Input) : Option Mark :=
  match x.origin with
  | .lineage w =>
    match w.layers.head? with
    | some ⟨.gotra,.known .«añ»⟩ => some .anj
    | some ⟨.gotra,.known .«yañ»⟩ => some .yanj
    | some ⟨.gotra,.known .«iñ»⟩ => some .inj
    | _ => none
  | _ => none

def Input.parts (x : Input) : Option (FirstMember × String) :=
  match x.origin with
  | .noun p _ => p
  | _ => none

def Input.carrier (x : Input) : FirstMember :=
  match x.origin with
  | .noun _ u => u
  | _ => .other

def Input.pair (x : Input) : Compound :=
  match x.origin with
  | .coordinate c => c
  | _ => .other

def Input.single (x : Input) := x.origin = .noun none .other
def Input.free (x : Input) := x.group = .other ∧ x.pair = .other

def anchored (x : Input) :=
  match x.origin with
  | .lineage w => w.source == x.f.source &&
      w.layers.head?.map FamilyNames.Layer.grade == some FamilyNames.Grade.gotra
  | .coordinate c => c != .other
  | _ => true

def Anchored (x : Input) : Prop :=
  match x.origin with
  | .lineage w => w.source = x.f.source ∧ ∃ m t, w.layers = ⟨.gotra,m⟩ :: t
  | .coordinate c => c ≠ .other
  | _ => True

theorem anchored_iff (x : Input) : anchored x ↔ Anchored x := by
  cases h : x.origin <;> simp [anchored, Anchored, h]
  rename_i w
  cases w.layers with
  | nil => simp
  | cons a t => cases a <;> simp

def Traced (x : Input) :=
  x.ending = some .anj ∨ x.ending = some .yanj ∨ x.ending = some .inj

def CorporateLine (x : Input) := x.group = .gotra ∧ Traced x ∧ Corporate x.f

def NamedLine (x : Input) :=
  x.f.stem ∈ raivatika ∨ x.f.stem = "kaupiñjala" ∨ x.f.stem = "hāstipada"

def conflict (x : Input) :=
  x.group == .gotra && [some Mark.anj,some .yanj,some .inj].contains x.ending &&
  corporate x.f && (raivatika.contains x.f.stem || ["kaupiñjala","hāstipada"].contains x.f.stem)

theorem conflict_iff (x : Input) : conflict x ↔ CorporateLine x ∧ NamedLine x := by
  simp [conflict, CorporateLine, NamedLine, Traced, corporate, Corporate, and_assoc]

def baseCase (x : Input) : RegionalDerivation.Association :=
  ⟨x.f,x.intended,x.expressed,x.index,⟨⟨1,83⟩,"aṇ"⟩,(x.f.source,x.f.stem,"aṇ")⟩

def Association (x : Input) :=
  Related x.f ∧ x.intended ∈ x.expressed ∧ RegionalDerivation.Fresh x.intended x.index

def Plough (x : Input) := x.f.stem = "hala" ∨ x.f.stem = "sīra"

def Change (x : Input) :=
  Product x.f ∧ x.single ∧ Plough x ∧ x.f.kind = .other ∧ x.f.target = .other

def Scope (x : Input) :=
  Anchored x ∧ ¬(CorporateLine x ∧ NamedLine x) ∧ (Association x ∨ Change x)

def opens (x : Input) :=
  anchored x && !conflict x &&
  (RegionalDerivation.belong (baseCase x) ||
   (product x.f && x.origin == .noun none .other &&
    ["hala","sīra"].contains x.f.stem && x.f.kind == .other && x.f.target == .other))

theorem opens_iff (x : Input) : opens x ↔ Scope x := by
  have ok : RegionalDerivation.GeneralOrHere ⟨1,83⟩ :=
    Or.inl ⟨rfl,by decide,by decide⟩
  have no : (!conflict x) = true ↔ ¬(CorporateLine x ∧ NamedLine x) := by
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    exact not_congr (conflict_iff x)
  simp only [opens, Bool.and_eq_true, anchored_iff, no, Bool.or_eq_true,
    RegionalDerivation.exactBelong.iff_spec, RegionalDerivation.belongSpec, baseCase,
    ok, exactProduct.iff_spec, Scope, Association, Change, Input.single, Plough,
    List.contains_iff_mem, List.mem_cons, List.not_mem_nil, beq_iff_eq, or_false,
    and_true, and_assoc]

/-! A preliminary mark on this occurrence. It may yet be displaced. -/

def affiliation (x : Input) (m : Mark) : Affiliation := ⟨request x.f m,x.group⟩

def Part (x : Input) :=
  x.free ∧ Related x.f ∧ x.f.target = .chariotPiece ∧
  ((x.parts = none ∧ x.f.stem = "ratha") ∨ ∃ a, x.parts = some (a,"ratha"))

def Community (x : Input) :=
  Related x.f ∧ (x.group = .gotra ∨ (x.group = .school ∧ Doctrine x.f))

def wheel (x : Input) :=
  (x.group == .other && x.pair == .other) &&
  chariot false ⟨request x.f .yat,x.parts⟩

theorem wheel_iff (x : Input) : wheel x ↔ Part x := by
  simp [wheel,exactChariot.iff_spec,wheelReading,Wheel,Part,Input.free,
    request,Single,Takes,Does,and_assoc]

theorem community_iff (x : Input) :
    groupMark (affiliation x .vunj) ↔ Community x := by
  simp [exactGroup.iff_spec,groupReading,affiliation,request,Community,Single,Takes,Does]

def preliminary (x : Input) : Mark :=
  if groupMark (affiliation x .vunj) then .vunj
  else if wheel x then .yat else .an

def Prior (x : Input) (m : Mark) :=
  (Community x ∧ m = .vunj) ∨ (Part x ∧ m = .yat) ∨
  (¬Community x ∧ ¬Part x ∧ m = .an)

theorem preliminary_iff (x : Input) (m : Mark) : m = preliminary x ↔ Prior x m := by
  have sep (h : Community x) : ¬Part x := by
    intro p
    rcases h.2 with e | ⟨e,_⟩ <;> simp [p.1.1] at e
  unfold preliminary
  split
  · next yes =>
      have g := (community_iff x).mp yes
      simp [Prior,g,sep g]
  · next no =>
      have g := mt (community_iff x).mpr no
      split
      · next yes => simp [Prior,g,(wheel_iff x).mp yes]
      · next neg => simp [Prior,g,mt (wheel_iff x).mpr neg]

structure Seed where
  x : Input
  offered : Mark

def prepare : Pass Input Mark Seed where
  accepts := Scope
  allows x m s := Scope x ∧ Prior x m ∧ s = ⟨x,m⟩
  run x := if opens x then [(preliminary x,⟨x,preliminary x⟩)] else []
  checked := by
    intro x m s
    by_cases h : Scope x
    · simp [opens_iff,h,← preliminary_iff]
      exact fun e => by rw [e]
    · simp [opens_iff,h]
  progress := by
    intro x
    exact ⟨fun h => ⟨_,_,h,(preliminary_iff x _).mp rfl,rfl⟩,
      fun ⟨_,_,h,_⟩ => h⟩

/-- The prohibition consumes the actual incoming grant together with
its available fallback. The head mark must have been removed, leaving aṇ. -/
def cancelled (s : Seed) :=
  pupils ⟨⟨s.x.f,[s.offered,.an],[.an]⟩,s.x.group⟩

def Student (x : Input) :=
  x.group = .gotra ∧ (x.f.target = .staffStudent ∨ x.f.target = .disciple)

theorem cancelled_iff (s : Seed) :
    cancelled s ↔ Related s.x.f ∧ Student s.x ∧ s.offered = .vunj := by
  by_cases h : s.offered = .vunj <;>
    simp [cancelled,exactPupils.iff_spec,pupilReading,DropMark,removed_iff,Student,h,and_assoc]

inductive Ground where
  | common | piece | collective | draught | transport | tool | union
  | clanName | sakalaName | recital | sevenNames | twoNames | atharvanName
  deriving DecidableEq

def grant (s : Seed) : Ground → Bool
  | .common => true
  | .piece => s.offered == .yat
  | .collective => s.offered == .vunj && !cancelled s
  | .draught => s.offered == .yat &&
      chariot true ⟨request s.x.f .anj,s.x.parts⟩
  | .transport => (s.x.group == .other && s.x.pair == .other) &&
      burden ⟨request s.x.f .anj,s.x.carrier⟩
  | .tool => s.x.origin == .noun none .other && plough (request s.x.f .thak)
  | .union => alliance ⟨request s.x.f .vun,s.x.pair⟩
  | .clanName => clan ⟨affiliation s.x .an,s.x.ending⟩
  | .sakalaName => sakala (affiliation s.x .an) && sakala (affiliation s.x .vunj)
  | .recital => (s.x.group == .school || s.x.origin == .noun none .other) &&
      reciters (request s.x.f .nya)
  | .sevenNames => lineage raivatika .cha (affiliation s.x .cha)
  | .twoNames => twoGotras (affiliation s.x .an)
  | .atharvanName => atharvan ⟨⟨s.x.f,.perform s.x.f.source (.add "ātharvaṇ" .an)⟩,s.x.group⟩

def Claims (x : Input) : Ground → Prop
  | .common => True
  | .piece => Part x
  | .collective => Community x ∧ ¬Student x
  | .draught => Part x ∧ x.parts = some (.conveyance,"ratha")
  | .transport => x.free ∧ Related x.f ∧
      (x.f.stem = "adhvaryu" ∨ x.f.stem = "pariṣad" ∨
       (x.carrier = .conveyance ∧ x.f.target = .load))
  | .tool => x.single ∧ Related x.f ∧ Plough x
  | .union => Related x.f ∧ (x.pair = .devasuradi ∨ x.pair = .otherDvandva) ∧
      (x.f.target = .marriage ∨ (x.f.target = .hostility ∧ x.pair ≠ .devasuradi))
  | .clanName => Related x.f ∧ CorporateLine x
  | .sakalaName => Related x.f ∧ x.group = .school ∧ x.f.stem = "śākala" ∧ Corporate x.f
  | .recital => (x.group = .school ∨ x.single) ∧ Related x.f ∧ Doctrine x.f ∧
      x.f.stem ∈ ["chandoga","aukthika","yājñika","bahvṛca","naṭa"]
  | .sevenNames => Related x.f ∧ x.group = .gotra ∧ x.f.stem ∈ raivatika
  | .twoNames => Related x.f ∧ x.group = .gotra ∧
      (x.f.stem = "kaupiñjala" ∨ x.f.stem = "hāstipada")
  | .atharvanName => Related x.f ∧ x.group = .school ∧ Doctrine x.f ∧
      x.f.stem = "ātharvaṇika"

theorem grant_iff (s : Seed) (p : Prior s.x s.offered) (g : Ground) :
    grant s g ↔ Claims s.x g := by
  have part : s.offered = .yat ↔ Part s.x := by
    rw [(preliminary_iff ..).mpr p,eq_comm,preliminary_iff]
    simp [Prior]
  have grp : s.offered = .vunj ↔ Community s.x := by
    rw [(preliminary_iff ..).mpr p,eq_comm,preliminary_iff]
    simp [Prior]
  cases g with
  | common => exact iff_of_true rfl trivial
  | piece => simp [grant,Claims,part]
  | collective =>
    simp only [grant,Claims,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',grp]
    refine and_congr_right fun h => ?_
    rw [Bool.eq_false_iff]
    apply not_congr
    rw [cancelled_iff]
    simp [h,h.1,grp]
  | draught =>
    simp only [grant,Claims,Bool.and_eq_true,beq_iff_eq,part,exactDraught.iff_spec]
    exact and_congr_right fun h => by
      simp [draughtReading,Wheel,request,h.2.1,h.2.2.1,Single,Takes,Does]
  | transport => simp [grant,Claims,exactLoad.iff_spec,burdenReading,Input.free,request,
      Single,Takes,Does]
  | tool => simp [grant,Claims,exactPlough.iff_spec,ploughReading,Input.single,Plough,
      request,Single,Takes,Does]
  | union => simp [grant,Claims,exactAlliance.iff_spec,allianceReading,request,Single,Takes,Does]
  | clanName => simp [grant,Claims,exactClan.iff_spec,clanReading,affiliation,request,
      Single,Takes,Does,CorporateLine,Traced]
  | sakalaName => simp [grant,Claims,exactSakala.iff_spec,sakalaReading,affiliation,
      request,EitherMark,Single,Takes,Does]
  | recital => simp [grant,Claims,exactReciters.iff_spec,reciterReading,Input.single,
      request,Single,Takes,Does]
  | sevenNames =>
    rw [grant,exactSeven.iff_spec]
    simp [Claims,seven,affiliation,request,Single,Takes,Does,raivatika]
  | twoNames => simp [grant,Claims,exactTwo.iff_spec,twoReading,affiliation,request,
      Single,Takes,Does]
  | atharvanName => simp [grant,Claims,exactAtharvan.iff_spec,atharvanReading,Does]

/-! Specific candidates displace the preliminary grant. The only
overlap within the chariot branch is draught over piece. For family
and school the special grants displace collective. The order between
disjoint classes merely fixes a scan order. -/

def rank : Ground → Nat
  | .common => 0
  | .piece => 1
  | .collective => 2
  | .draught => 3
  | .transport => 4
  | .tool => 5
  | .union => 6
  | .clanName => 7
  | .sakalaName => 8
  | .recital => 9
  | .sevenNames => 10
  | .twoNames => 11
  | .atharvanName => 12

def order : List Ground := [.atharvanName,.twoNames,.sevenNames,.recital,.sakalaName,
  .clanName,.union,.tool,.transport,.draught,.collective,.piece,.common]

def Wins (x : Input) (g : Ground) :=
  Claims x g ∧ ∀ h, Claims x h → h = g ∨ rank h < rank g

theorem in_order (g : Ground) : g ∈ order := by cases g <;> decide

theorem winner (s : Seed) (p : Prior s.x s.offered) (g : Ground) :
    order.find? (grant s) = some g ↔ Wins s.x g := by
  have sorted : order.Pairwise (fun a b => rank b < rank a) := by decide
  have sound (a : Ground) (e : order.find? (grant s) = some a) : Wins s.x a := by
    obtain ⟨ha,l,r,cut,skipped⟩ := List.find?_eq_some_iff_append.mp e
    refine ⟨(grant_iff s p a).mp ha,?_⟩
    intro b hb
    have mem := in_order b
    rw [cut,List.mem_append,List.mem_cons] at mem
    rcases mem with hl | h | hr
    · have no := skipped b hl
      simp [(grant_iff s p b).mpr hb] at no
    · exact Or.inl h
    · have descending := sorted
      rw [cut,List.pairwise_append,List.pairwise_cons] at descending
      exact Or.inr (descending.2.1.1 b hr)
  refine ⟨sound g, fun hg => ?_⟩
  cases e : order.find? (grant s) with
  | none => exact False.elim (List.find?_eq_none.mp e g (in_order g) ((grant_iff s p g).mpr hg.1))
  | some a =>
    have h := sound a e
    rcases hg.2 a h.1 with eq | lt
    · exact congrArg some eq
    rcases h.2 g hg.1 with eq | lt'
    · exact congrArg some eq.symm
    · omega

theorem found (s : Seed) : ∃ g, order.find? (grant s) = some g := by
  cases e : order.find? (grant s) with
  | none => exact False.elim (List.find?_eq_none.mp e .common (in_order _) rfl)
  | some g => exact ⟨g,rfl⟩

def menu : Ground → List Mark
  | .common | .clanName | .twoNames | .atharvanName => [.an]
  | .piece => [.yat]
  | .collective => [.vunj]
  | .draught | .transport => [.anj]
  | .tool => [.thak]
  | .union => [.vun]
  | .sakalaName => [.an,.vunj]
  | .recital => [.nya]
  | .sevenNames => [.cha]

def License : Ground → Mark → Prop
  | .common, m | .clanName, m | .twoNames, m | .atharvanName, m => m = .an
  | .piece, m => m = .yat
  | .collective, m => m = .vunj
  | .draught, m | .transport, m => m = .anj
  | .tool, m => m = .thak
  | .union, m => m = .vun
  | .sakalaName, m => m = .an ∨ m = .vunj
  | .recital, m => m = .nya
  | .sevenNames, m => m = .cha

def attach (x : Input) (g : Ground) (m : Mark) : Action :=
  let base := if g == .atharvanName then x.f.stem.dropRight 3 else x.f.stem
  .perform x.f.source (.add base m)

def Realizes (x : Input) (g : Ground) (a : Action) :=
  ∃ m, License g m ∧
    a = .perform x.f.source (.add (if g = .atharvanName then "ātharvaṇ" else x.f.stem) m)

theorem realization (x : Input) (g : Ground) (a : Action) (w : Wins x g) :
    a ∈ (menu g).map (attach x g) ↔ Realizes x g a := by
  have marks (m : Mark) : m ∈ menu g ↔ License g m := by cases g <;> simp [menu,License]
  have key : (if g == .atharvanName then x.f.stem.dropRight 3 else x.f.stem) =
      (if g = .atharvanName then "ātharvaṇ" else x.f.stem) := by
    by_cases h : g = .atharvanName
    · subst g
      have e : x.f.stem = "ātharvaṇika" := w.1.2.2.2
      simp only [e]
      rfl
    · simp [h]
  simp only [List.mem_map,marks,attach,key,Realizes]
  exact exists_congr fun _ => and_congr Iff.rfl eq_comm

def Ready (s : Seed) := Scope s.x ∧ Prior s.x s.offered
def valid (s : Seed) := opens s.x && s.offered == preliminary s.x

theorem valid_iff (s : Seed) : valid s ↔ Ready s := by
  simp [valid,opens_iff,preliminary_iff,Ready]

def resolve : Pass Seed Ground Action where
  accepts := Ready
  allows s g a := Ready s ∧ Wins s.x g ∧ Realizes s.x g a
  run s := if valid s then
    (order.find? (grant s)).toList.flatMap fun g =>
      ((menu g).map (attach s.x g)).map (fun a => (g,a))
    else []
  checked := by
    intro s g a
    by_cases v : Ready s
    · obtain ⟨y,e⟩ := found s
      have w := (winner s v.2 y).mp e
      simp [valid_iff,v,e,← winner s v.2]
      constructor
      · rintro ⟨m,hm,rfl,rfl⟩
        exact ⟨rfl,(realization s.x y _ w).mp (List.mem_map.mpr ⟨m,hm,rfl⟩)⟩
      · rintro ⟨rfl,ha⟩
        obtain ⟨m,hm,rfl⟩ := List.mem_map.mp ((realization _ _ _ w).mpr ha)
        exact ⟨m,hm,rfl,rfl⟩
    · simp [valid_iff,v]
  progress := by
    intro s
    refine ⟨fun v => ?_,fun ⟨_,_,v,_⟩ => v⟩
    obtain ⟨g,e⟩ := found s
    have w := (winner s v.2 g).mp e
    have h : menu g ≠ [] := by cases g <;> decide
    obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ h
    exact ⟨g,attach s.x g m,v,w,(realization _ _ _ w).mp (List.mem_map.mpr ⟨m,hm,rfl⟩)⟩

theorem feeds : prepare.Feeds resolve := by
  rintro x m _ ⟨h,p,rfl⟩
  exact ⟨h,p⟩

def grammar := prepare.chain resolve feeds

def Evidence (x : Input) (g : Ground) (a : Action) :=
  Scope x ∧ Wins x g ∧ Realizes x g a

theorem replay (x : Input) (m : Mark) (s : Seed) (g : Ground) (a : Action) :
    ((m,s,g),a) ∈ grammar.run x ↔ s = ⟨x,m⟩ ∧ Prior x m ∧ Evidence x g a := by
  rw [grammar.checked]
  change (Scope x ∧ Prior x m ∧ s = ⟨x,m⟩) ∧
    (Ready s ∧ Wins s.x g ∧ Realizes s.x g a) ↔ _
  constructor
  · rintro ⟨⟨h,p,rfl⟩,_,w,r⟩
    exact ⟨rfl,p,h,w,r⟩
  · rintro ⟨rfl,p,h,w,r⟩
    exact ⟨⟨h,p,rfl⟩,⟨h,p⟩,w,r⟩

-- connects: Panini.Certified.RegionalDerivation | Panini.Certified.Materials | complete | A fresh expressed relation feeds the winning mark and base on the same token, including pupil cancellation, two school options and loss of ika.
theorem complete (x : Input) (a : Action) :
    a ∈ grammar.outputs x ↔ ∃ g, Evidence x g a := by
  simp only [Pass.outputs,List.mem_map,Prod.exists,replay]
  constructor
  · rintro ⟨_,_,g,_,⟨_,_,h⟩,rfl⟩
    exact ⟨g,h⟩
  · rintro ⟨g,h⟩
    exact ⟨preliminary x,⟨x,preliminary x⟩,g,a,⟨rfl,(preliminary_iff ..).mp rfl,h⟩,rfl⟩

theorem progress (x : Input) : Scope x ↔ grammar.run x ≠ [] := grammar.productive x

/-- Finite scans of the supplied histories, then one preliminary offer,
at most thirteen priority tests, and at most two results. -/
theorem bounded (x : Input) : (grammar.outputs x).length ≤ 2 := by
  have one (s : Seed) : (resolve.outputs s).length ≤ 2 := by
    obtain ⟨g,e⟩ := found s
    have small : (menu g).length ≤ 2 := by cases g <;> decide
    cases v : valid s <;> simp [Pass.outputs, resolve, v, e, small]
  unfold grammar
  rw [Pass.outputs_chain]
  cases h : opens x
  · simp [Pass.outputs,prepare,h]
  · simpa [Pass.outputs,prepare,h] using one ⟨x,preliminary x⟩

/-! A second derivation on an actual descendant word. The citation
function may supply a different stem for each history. The caller
cannot change the token or the derived ending through that function.
We use a gotra derivation without any independently pending young loss. -/

def familyInput (x : Input) (cite : Descendant.Word → String) (w : Descendant.Word) : Input :=
  {x with origin := .lineage w, f := {x.f with stem := cite w}}

def fromFamily (d : Descendant.Request) (x : Input) (cite : Descendant.Word → String) :=
  (Descendant.grammar.outputs d).flatMap fun w =>
    (grammar.outputs (familyInput x cite w)).map fun a => (w,a)

def History (d : Descendant.Request) (w : Descendant.Word) :=
  ∃ form stage loss, FamilyNames.Eligible d.family ∧ Descendant.Wins d form ∧
    stage = Descendant.put d form ∧ Descendant.Permitted stage loss ∧
    w = Descendant.word stage loss

-- connects: Panini.Whole.Descendant | Panini.Certified.Materials | family_iff | The surviving descendant history gives the actual outer layer and source token of the corporate and pupil tests.
theorem family_iff (d : Descendant.Request) (x : Input) (cite : Descendant.Word → String)
    (w : Descendant.Word) (a : Action) :
    (w,a) ∈ fromFamily d x cite ↔
      History d w ∧ ∃ g, Evidence (familyInput x cite w) g a := by
  have hw : w ∈ Descendant.grammar.outputs d ↔ History d w := by
    simp only [Pass.outputs,List.mem_map,Prod.exists,Descendant.derivation,History]
    constructor
    · rintro ⟨f,k,s,l,_,h,rfl⟩
      exact ⟨f,k,s,l,h⟩
    · rintro ⟨f,k,s,l,h⟩
      exact ⟨f,k,s,l,w,h,rfl⟩
  simp only [fromFamily,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,_,k,rfl,rfl⟩
    exact ⟨hw.mp h,(complete ..).mp k⟩
  · rintro ⟨h,k⟩
    exact ⟨w,hw.mpr h,a,(complete ..).mpr k,rfl,rfl⟩

theorem family_bound (d : Descendant.Request) (x : Input) (cite : Descendant.Word → String) :
    (fromFamily d x cite).length ≤ 2 * (Descendant.grammar.outputs d).length := by
  unfold fromFamily
  induction Descendant.grammar.outputs d with
  | nil => simp
  | cons w ws ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
    have h := bounded (familyInput x cite w)
    omega

private def sample (s : String) (t : Referent) (o : Origin := .noun none .other) : Input :=
  {f := {stem := s, sense := .belonging, target := t}, origin := o}

private def made (s : String) (m : Mark) : Action := .perform 1 (.add s m)

private def partOf (s : String) (a : FirstMember) :=
  sample s .chariotPiece (.noun (some (a,"ratha")) .other)

example : grammar.outputs (sample "ratha" .chariotPiece) = [made "ratha" .yat] ∧
    grammar.outputs (partOf "paramaratha" .other) = [made "paramaratha" .yat] ∧
    grammar.outputs (partOf "aśvaratha" .conveyance) = [made "aśvaratha" .anj] ∧
    grammar.outputs (sample "uṣṭra" .load (.noun none .conveyance)) = [made "uṣṭra" .anj] ∧
    grammar.outputs (sample "uṣṭra" .other (.noun none .conveyance)) = [made "uṣṭra" .an] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

private def field := sample "hala" .other

example : grammar.outputs field = [made "hala" .thak] ∧
    grammar.outputs {field with f.sense := .changed} = [made "hala" .an] ∧
    grammar.outputs {field with f.sense := .made, f.role := .ins} = [] ∧
    grammar.outputs {field with f.sense := .sequence} = [] ∧
    grammar.outputs {field with f.links := []} = [] ∧
    grammar.outputs {field with expressed := [2]} = [] ∧
    grammar.outputs {field with index := [(1,⟨1,92⟩)]} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

example :
    grammar.outputs (sample "devāsura" .hostility (.coordinate .devasuradi)) =
      [made "devāsura" .an] ∧
    grammar.outputs (sample "devāsura" .marriage (.coordinate .devasuradi)) =
      [made "devāsura" .vun] ∧
    grammar.outputs (sample "śākala" .emblem .school) =
      [made "śākala" .an,made "śākala" .vunj] ∧
    grammar.outputs (sample "śākala" .law .school) = [made "śākala" .vunj] ∧
    grammar.outputs (sample "chandoga" .law .school) = [made "chandoga" .nya] ∧
    grammar.outputs (sample "ātharvaṇika" .recitation .school) = [made "ātharvaṇ" .an] ∧
    grammar.outputs (sample "ātharvaṇika" .other .school) = [made "ātharvaṇika" .an] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def daksa : Descendant.Request :=
  {family := {stem := "dakṣa",grade := .gotra}, meaningRule := 43120}

private def daksis : Descendant.Word := ⟨1,"dakṣa",[⟨.gotra,.known .«iñ»⟩]⟩

private def daksi (t : Referent) := sample "dākṣi" t

theorem pupil_contrast :
    fromFamily daksa (daksi .law) (fun _ => "dākṣi") = [(daksis,made "dākṣi" .vunj)] ∧
    fromFamily daksa (daksi .society) (fun _ => "dākṣi") = [(daksis,made "dākṣi" .an)] ∧
    fromFamily daksa (daksi .disciple) (fun _ => "dākṣi") = [(daksis,made "dākṣi" .an)] ∧
    fromFamily {daksa with family.grade := .immediate} (daksi .law) (fun _ => "dākṣi") = [] ∧
    fromFamily daksa {daksi .law with f.source := 9, f.order := [9,2], f.links := [(9,2)]}
      (fun _ => "dākṣi") = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.Belonging
