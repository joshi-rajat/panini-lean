import Panini.Certified.SibilantCases
import Panini.Certified.Consonants

/-!
# Two-sided edits at analysed 8.3 junctions

Keep the two spans separate, so a stop attached to the left cannot
silently become an onset on the right. The rest of the window supplies
the immediate neighbours. Each entry point computes local alternatives
for one family. Word identities, historical
affixes (including deleted kvip), syntactic analyses and the visible
sounds are inputs. Lack of a grant in the family gives the empty list.

The readings are those of the Kāśikā and Nyāsa documented in
`Certified.Sibilants` and `Certified.SibilantCases`. In particular use
the first Gārgya reading, non-retroactivity at uñ, the vyapekṣā reading
at 44 and the first niyama interpretation at san. Vedic variants describe
the domain across usages. No choice within a fixed recitation is implied.
See [8.3](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/).
-/

namespace Panini.Whole.SoundContactSites

open Certified
open Sibilants

structure Edge where
  before : List Letter := []
  x : Letter
  y : Letter
  rest : List Letter := []
  close : Bool := true
  final : Bool := true
  initial : Bool := true

def Edge.atPair (e : Edge) (p : Pieces) : Contact :=
  {before := e.before, x := e.x, y := e.y, after := e.rest.head?,
   connected := e.close, endPada := e.final, startPada := e.initial, out := p}

def Edge.emit (e : Edge) (z : Letter) : Pieces := ⟨[z],[e.y]⟩
def Edge.drop (e : Edge) : Pieces := ⟨[],[e.y]⟩

/-! ## Particle ru, then y, then deletion

Both paths through 18 reach 20. Before an aś consonant, 22
eliminates the one survivor. Enumerate the two distinct *outputs*
even when two paths converge on deletion.
-/

structure Call where
  e : Edge
  particle : Particle
  ru : Bool

def Call.stage (q : Call) (x : Letter) (p : Pieces) : Glide :=
  {c := {q.e.atPair p with x}, particle := q.particle, sourceRu := q.ru}

def spoken (q : Call) (x : Letter) :=
  soften (q.stage (lit .y) (q.e.emit x)) &&
    gargya (q.stage x (if x = .weakY then q.e.emit x else q.e.drop))

def calls (q : Call) :=
  if glideY (q.stage q.e.x (q.e.emit (lit .y))) then
    (if spoken q (lit .y) then [q.e.drop] else []) ++
    (if spoken q .weakY && !allSchools (q.stage .weakY q.e.drop)
      then [q.e.emit .weakY] else [])
  else []

def Address (q : Call) :=
  q.e.close = true ∧ q.e.final = true ∧ Ash q.e.y ∧ q.e.x = lit .r ∧
  q.ru = true ∧ (q.particle = .bhos ∨ q.particle = .bhagos ∨ q.particle = .aghos) ∧
  q.e.before.getLast? = some (lit .o)

private theorem routes (q : Call) (x : Letter) (hx : x = lit .y ∨ x = .weakY) :
    glideY (q.stage q.e.x (q.e.emit (lit .y))) = true ∧ spoken q x = true ↔
      Address q := by
  have ne : lit .y ≠ Letter.weakY := by decide
  have nv : lit .y ≠ lit .v := by decide
  rcases hx with rfl | rfl <;>
    simp only [spoken,Bool.and_eq_true,exactGlideY.iff_spec,exactLight.iff_spec,
      exactGargya.iff_spec,GlideYSpec,LightSpec,GargyaSpec,AtAsh,Left,Same,Lost,Output,
      Named,Call.stage,Edge.atPair,Edge.emit,Edge.drop,Address] <;>
    simp [ne,Ne.symm ne,nv,and_assoc] <;>
    intro c f a _ _ <;>
    exact ⟨fun t => t.2.2.2.2.2.2.2.2,fun i =>
      ⟨.inr i,c,f,a,.inr i,c,f,a,i⟩⟩

private theorem compulsory (q : Call) (h : Address q) :
    allSchools (q.stage .weakY q.e.drop) = true ↔ Among q.e.y soft := by
  obtain ⟨c,f,_,_,_,i,o⟩ := h
  simp [exactAll.iff_spec,AllSpec,Left,Named,Lost,Call.stage,Edge.atPair,Edge.drop,c,f,i,o]

theorem calls_iff (q : Call) (p : Pieces) :
    p ∈ calls q ↔ Address q ∧
      (p = q.e.drop ∨ (p = q.e.emit .weakY ∧ ¬Among q.e.y soft)) := by
  have a := routes q (lit .y) (.inl rfl)
  have b := routes q .weakY (.inr rfl)
  by_cases h : Address q
  · obtain ⟨g,y⟩ := a.mpr h
    have w := (b.mpr h).2
    by_cases k : Among q.e.y soft <;>
      simp [calls,g,y,w,h,← Bool.not_eq_true,compulsory q h,k]
  · by_cases g : glideY (q.stage q.e.x (q.e.emit (lit .y))) = true
    · have y : spoken q (lit .y) ≠ true := fun e => h (a.mp ⟨g,e⟩)
      have w : spoken q .weakY ≠ true := fun e => h (b.mp ⟨g,e⟩)
      simp [calls,h,g,y,w]
    · simp [calls,h,g]

/-! ## Final m, including the v that comes too late for 23

The king exception is probed on an unchanged contact, independently of
the proposed output. In particular, asking for anusvāra cannot disable
the block. The third letter is read from the same right remainder at
hm, hn and uñ. Here uñ means the particle followed by a vowel.
-/

structure Nasal where
  e : Edge
  entry : String := ""
  root : String := ""
  suffix : String := ""
  next : Following := .other

def Nasal.frame (q : Nasal) := q.e.close && q.e.final && q.e.x == lit .m
def Nasal.kingSite (q : Nasal) : King :=
  ⟨q.e.atPair (q.e.emit q.e.x), q.entry, q.root, q.suffix⟩

def Nasal.v (q : Nasal) : Pieces := ⟨[q.e.x],[lit .v]⟩

def acceptsM (q : Nasal) (p : Pieces) :=
  let c := q.e.atPair p
  q.frame && (if king q.kingSite then p == q.e.emit q.e.x
    else finalM c || mh c .m || mh c .n || unj {c,next := q.next})

def nasal (q : Nasal) : List Pieces :=
  [q.e.emit q.e.x,q.e.emit .anusvara,q.e.emit (lit .n),q.v].filter (acceptsM q)

def Royal (q : Nasal) :=
  q.entry = "sam" ∧ q.e.y = lit .r ∧ q.root = "rāj" ∧ q.suffix = "kvip"

def BeforeU (q : Nasal) :=
  q.e.initial = true ∧ q.next = .unj ∧ base q.e.y = some .u ∧
  ∃ x, q.e.rest.head? = some x ∧ Ac x

def MResult (q : Nasal) (p : Pieces) :=
  q.e.close = true ∧ q.e.final = true ∧ q.e.x = lit .m ∧
    ((Royal q ∧ p = q.e.emit q.e.x) ∨
     (¬Royal q ∧
       ((Hal q.e.y ∧ p = q.e.emit .anusvara) ∨
        (q.e.y = lit .h ∧ q.e.rest.head? = some (lit .m) ∧ p = q.e.emit q.e.x) ∨
        (q.e.y = lit .h ∧ q.e.rest.head? = some (lit .n) ∧ p = q.e.emit (lit .n)) ∨
        (BeforeU q ∧ (p = q.e.emit q.e.x ∨ p = q.v)))))

private theorem acceptsM_iff (q : Nasal) (p : Pieces) :
    acceptsM q p = true ↔ MResult q p := by
  simp only [acceptsM,Nasal.frame,MResult,Bool.and_eq_true,beq_iff_eq,and_assoc]
  refine and_congr_right fun c => and_congr_right fun f => and_congr_right fun x => ?_
  have k : king q.kingSite = true ↔ Royal q := by
    simp [exactKing.iff_spec,KingSpec,Same,Output,Nasal.kingSite,Edge.atPair,Edge.emit,
      Royal,c,f,x]
  by_cases h : Royal q
  · simp [k,h]
  have m : May (lit .m) := (may_iff _).mp (by decide)
  have hh : q.e.y = lit .h → Hal q.e.y := by
    intro e
    rw [e,← hal_iff]
    decide
  simp only [k,h,↓reduceIte,Bool.or_eq_true,exactFinalM.iff_spec,exactHm.iff_spec,
    exactHn.iff_spec,exactUnj.iff_spec,FinalMSpec,HmSpec,HnSpec,UnjSpec,BeforeH,Same,
    Output,Edge.atPair,c,f,x,m,Nasal.v,Edge.emit,BeforeU]
  simp only [true_and,false_and,false_or,not_false_eq_true,and_assoc,or_assoc]
  constructor
  · rintro (a|⟨g,k,d|d⟩|⟨g,k,d|d⟩|u)
    · exact .inl a
    · exact .inr (.inl ⟨g,k,d⟩)
    · exact .inl ⟨hh g,d⟩
    · exact .inr (.inr (.inl ⟨g,k,d⟩))
    · exact .inl ⟨hh g,d⟩
    · exact .inr (.inr (.inr u))
  · rintro (a|⟨g,k,d⟩|⟨g,k,d⟩|u)
    · exact .inl a
    · exact .inr (.inl ⟨g,k,.inl d⟩)
    · exact .inr (.inr (.inl ⟨g,k,.inl d⟩))
    · exact .inr (.inr (.inr u))

theorem nasal_iff (q : Nasal) (p : Pieces) : p ∈ nasal q ↔ MResult q p := by
  simp only [nasal,List.mem_filter,acceptsM_iff]
  refine and_iff_right_of_imp ?_
  rintro ⟨_,_,_,⟨_,rfl⟩|⟨_,⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,rfl|rfl⟩⟩⟩ <;> simp

private def sam : Nasal :=
  {e := {x := lit .m,y := lit .r}, entry := "sam", root := "rāj", suffix := "kvip"}

example : nasal sam = [⟨[lit .m],[lit .r]⟩] ∧
    nasal {sam with suffix := "tṛc"} = [⟨[.anusvara],[lit .r]⟩] := by decide

example : nasal {e := {x := lit .m,y := lit .h,rest := [lit .n]}} =
    [⟨[.anusvara],[lit .h]⟩,⟨[lit .n],[lit .h]⟩] ∧
    nasal {e := {x := lit .m,y := lit .u,rest := [lit .a]},next := .unj} =
    [⟨[lit .m],[lit .u]⟩,⟨[lit .m],[lit .v]⟩] := by decide

private def bho (y : Letter) : Call :=
  ⟨{before := [lit .bh,lit .o],x := lit .r,y},.bhos,true⟩

example : calls (bho (lit .a)) = [⟨[],[lit .a]⟩,⟨[.weakY],[lit .a]⟩] ∧
    calls (bho (lit .h)) = [⟨[],[lit .h]⟩] ∧
    calls {bho (lit .a) with ru := false} = [] := by decide

/-! ## The same stop at a suffix boundary, in a compound or between words

At a noninitial suffix the retroflex proposal preempts the dental
proposal. At a word onset we read the constituent analysis. A shared
compound takes precedence over any dependencies between its parts.
`earlier` lists the constituents preceding the last member *within*
the left constituent. The dependency arcs here are precisely the
vyapekṣā relations, given in either direction.

This interface asks for special grants only. It assumes the identified
lexical keys and origin come from one coherent analysis, and takes the
union at the word boundary before any separate breath variants, other
Vedic prescriptions or gaṇa overrides. In particular failure of the
nested test does not license a fallback from 45 to 44.
-/

structure Junction where
  e : Edge
  entry : String
  following : String
  avyaya : Bool := false
  affix : Suffix := .other
  fromRu : Bool := false
  origin : Origin := .lexical
  inCompound : Bool := false
  earlier : List String := []
  leftId : Nat := 0
  rightId : Nat := 1
  dependencies : List (Nat × Nat) := []
  register : SibilantLimits.Register := .ordinary
  sourceCase : SibilantLimits.CaseOf := .other
  root : String := ""

def Junction.linked (q : Junction) :=
  q.dependencies.contains (q.leftId,q.rightId) ||
    q.dependencies.contains (q.rightId,q.leftId)

def Junction.affixed (q : Junction) (p : Pieces) : Derivative :=
  ⟨q.e.atPair p,q.affix,q.avyaya,q.fromRu⟩

def Junction.word (q : Junction) (p : Pieces) : Word :=
  {c := q.e.atPair p, entry := q.entry, following := q.following, origin := q.origin,
   avyaya := q.avyaya, fromSecondMember := !q.earlier.isEmpty,
   relation := if q.inCompound then .compound
     else if q.linked then .interdependent else .independent}

def Junction.recital (q : Junction) (p : Pieces) : SibilantLimits.Recital :=
  {c := q.e.atPair p, first := q.entry, following := q.following, register := q.register,
   origin := q.sourceCase, root := q.root}

def atSuffix (q : Junction) (p : Pieces) :=
  if retroSuffix (q.affixed (q.e.emit (lit .«ṣ»))) then p == q.e.emit (lit .«ṣ»)
  else basicSuffix (q.affixed p)

def atWord (q : Junction) (p : Pieces) :=
  let w := q.word p
  dependent w || joined w || seven w || pada w || SibilantCases.protect (q.recital p)

def special (q : Junction) :=
  [q.e.emit (lit .s),q.e.emit (lit .«ṣ»),q.e.emit .visarga].filter fun p =>
    atSuffix q p || (q.e.initial && atWord q p)

def StopFrame (e : Edge) :=
  e.close = true ∧ e.final = true ∧ e.x = .visarga ∧ Stop e.y

def AffixSite (q : Junction) :=
  q.e.initial = false ∧ q.avyaya = false ∧
    ((q.affix = .pasha ∧ q.e.y = lit .p) ∨
      ((q.affix = .kalpa ∨ q.affix = .ka ∨ (q.affix = .kamyac ∧ q.fromRu = true)) ∧
        q.e.y = lit .k))

def AfterIN (e : Edge) := ∃ z, e.before.getLast? = some z ∧ InClass z

def AffixResult (q : Junction) (p : Pieces) :=
  AffixSite q ∧ ((AfterIN q.e ∧ p = q.e.emit (lit .«ṣ»)) ∨
    (¬AfterIN q.e ∧ p = q.e.emit (lit .s)))

private theorem affix_iff (q : Junction) (p : Pieces) :
    atSuffix q p = true ↔ StopFrame q.e ∧ AffixResult q p := by
  have r : retroSuffix (q.affixed (q.e.emit (lit .«ṣ»))) = true ↔
      StopFrame q.e ∧ AffixSite q ∧ AfterIN q.e := by
    simp [exactRetroSuffix.iff_spec,RetroSuffixSpec,AfterH,FromH,Environment,Output,
      Junction.affixed,Edge.atPair,Edge.emit,StopFrame,AffixSite,AfterIN,and_assoc]
  have d : basicSuffix (q.affixed p) = true ↔
      StopFrame q.e ∧ AffixSite q ∧ p = q.e.emit (lit .s) := by
    simp [exactSuffix.iff_spec,SuffixSpec,AfterH,FromH,Environment,Output,
      Junction.affixed,Edge.atPair,Edge.emit,StopFrame,AffixSite,and_assoc]
  by_cases f : StopFrame q.e
  · by_cases a : AffixSite q
    · by_cases i : AfterIN q.e <;> simp [atSuffix,r,d,f,a,i,AffixResult]
    · simp [atSuffix,r,d,a,AffixResult]
  · simp [atSuffix,r,d,f]

def Tied (q : Junction) :=
  q.inCompound = false ∧
    ((q.leftId,q.rightId) ∈ q.dependencies ∨ (q.rightId,q.leftId) ∈ q.dependencies)

def SimpleMember (q : Junction) := q.inCompound = true ∧ q.earlier = []

def Ending (q : Junction) := q.origin = .suffix "is" ∨ q.origin = .suffix "us"

def DentalMember (q : Junction) :=
  (q.avyaya = false ∧ (∃ xs, q.e.before = xs ++ [lit .a]) ∧
    q.following ∈ ["kṛ","kam","kaṃsa","kumbha","pātra","kuśā","karṇī"]) ∨
  ((q.entry = "adhas" ∨ q.entry = "śiras") ∧ q.following = "pada")

def Protective (q : Junction) :=
  SibilantLimits.Vedic q.register ∧ q.sourceCase = .ablative ∧
    q.root = "pā-rakṣaṇe" ∧ q.following = "pātu" ∧ q.e.y = lit .p

def WordResult (q : Junction) (p : Pieces) :=
  (Tied q ∧ Ending q ∧ (p = q.e.emit (lit .«ṣ») ∨ p = q.e.emit .visarga)) ∨
  (SimpleMember q ∧
    ((Ending q ∧ p = q.e.emit (lit .«ṣ»)) ∨
     (DentalMember q ∧ p = q.e.emit (lit .s)))) ∨
  (Protective q ∧ (p = q.e.emit (lit .s) ∨ p = q.e.emit .visarga))

private theorem relation (q : Junction) (p : Pieces) :
    ((q.word p).relation = .interdependent ↔ Tied q) ∧
    (Compound (q.word p) ↔ SimpleMember q) := by
  have link : q.linked = true ↔
      (q.leftId,q.rightId) ∈ q.dependencies ∨ (q.rightId,q.leftId) ∈ q.dependencies := by
    simp [Junction.linked]
  cases h : q.inCompound <;> cases l : q.linked <;>
    simp [Compound,Tied,SimpleMember,Junction.word,h,← link,l]

private theorem word_iff (q : Junction) (p : Pieces) :
    atWord q p = true ↔ StopFrame q.e ∧ WordResult q p := by
  have frame : AfterH (q.e.atPair p) ↔ StopFrame q.e := by
    simp [AfterH,FromH,Edge.atPair,StopFrame,and_assoc]
  by_cases g : StopFrame q.e
  · have x := g.2.2.1
    simp only [atWord,Bool.or_eq_true,exactDependent.iff_spec,exactJoined.iff_spec,
      exactSeven.iff_spec,exactPada.iff_spec,SibilantCases.exactProtect.iff_spec,
      DependentSpec,JoinedSpec,SevenSpec,PadaSpec,SibilantCases.ProtectSpec,
      SibilantLimits.VedicContact,SibilantLimits.EitherS,(relation q p).1,
      (relation q p).2,IsUs,Same,Output]
    simp only [Junction.word,Junction.recital,frame,g,true_and]
    simp only [WordResult,Ending,DentalMember,
      Protective,Edge.atPair,Edge.emit,x,List.mem_cons,List.not_mem_nil,or_false,
      true_and,and_assoc,or_assoc,or_and_right,and_or_left]
  · simp only [atWord,Bool.or_eq_true,exactDependent.iff_spec,exactJoined.iff_spec,
      exactSeven.iff_spec,exactPada.iff_spec,SibilantCases.exactProtect.iff_spec,
      DependentSpec,JoinedSpec,SevenSpec,PadaSpec,SibilantCases.ProtectSpec,
      SibilantLimits.VedicContact,Junction.word,Junction.recital,frame,g,false_and,or_self]

-- connects: Panini.Certified.Sibilants | Panini.Certified.SibilantCases | special_iff | At the same p contact, word status and ablative history can license retention before protective pātu while the suffix override excludes retention.
theorem special_iff (q : Junction) (p : Pieces) :
    p ∈ special q ↔ StopFrame q.e ∧ (AffixResult q p ∨
      (q.e.initial = true ∧ WordResult q p)) := by
  simp only [special,List.mem_filter,Bool.or_eq_true,Bool.and_eq_true,affix_iff,word_iff]
  constructor
  · rintro ⟨_,⟨f,a⟩|⟨i,f,w⟩⟩
    · exact ⟨f,.inl a⟩
    · exact ⟨f,.inr ⟨i,w⟩⟩
  · rintro ⟨f,a|⟨i,w⟩⟩
    · refine ⟨?_,.inl ⟨f,a⟩⟩
      rcases a.2 with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp
    · refine ⟨?_,.inr ⟨i,f,w⟩⟩
      rcases w with ⟨_,_,rfl|rfl⟩|⟨_,⟨_,rfl⟩|⟨_,rfl⟩⟩|⟨_,rfl|rfl⟩ <;> simp

private def butter : Junction :=
  {e := {before := [lit .i],x := .visarga,y := lit .k}, entry := "sarpis",
   following := "kuṇḍikā", origin := .suffix "is", dependencies := [(1,0)]}

example : special butter = [butter.e.emit (lit .«ṣ»),butter.e.emit .visarga] ∧
    special {butter with inCompound := true} = [butter.e.emit (lit .«ṣ»)] ∧
    special {butter with inCompound := true,earlier := ["parama"]} = [] ∧
    special {butter with earlier := ["parama"]} = special butter := by decide

private def vessel : Junction :=
  {e := {before := [lit .a],x := .visarga,y := lit .k}, entry := "ayas",
   following := "kumbha", inCompound := true}

private def foot : Junction :=
  {e := {before := [lit .a],x := .visarga,y := lit .p}, entry := "adhas",
   following := "pada", inCompound := true, avyaya := true}

example : special vessel = [vessel.e.emit (lit .s)] ∧
    special {vessel with avyaya := true} = [] ∧
    special foot = [foot.e.emit (lit .s)] ∧
    special {foot with earlier := ["other"]} = [] := by decide

private def divas : Junction :=
  {e := {before := [lit .a],x := .visarga,y := lit .p}, entry := "div",
   register := .rc, sourceCase := .ablative, following := "pātu", root := "pā-rakṣaṇe"}

example : special divas = [divas.e.emit (lit .s),divas.e.emit .visarga] ∧
    special {divas with register := .ordinary} = [] ∧
    special {divas with sourceCase := .genitive} = [] := by decide

example : special {butter with e.initial := false,affix := .ka} =
      [butter.e.emit (lit .«ṣ»)] ∧
    special {butter with e.initial := false,e.before := [lit .a],affix := .ka} =
      [butter.e.emit (lit .s)] ∧
    special {butter with e.initial := false,affix := .kamyac} = [] := by decide

/-! ## A new stop on the left licenses ch on the right

Specialise 28 to ś. In this window the surviving k or ṭ belongs to
jhay whereas neither ṅ nor ṇ does. As in the Nyāsa reading in
`Certified.Consonants` at 8.4.63 we preserve the word-final condition
and parameterise the extension from aṭ to am. We test just this
continuation of the 8.3.28 edit, leaving other recitation rules out.
-/

def stopsAt (e : Edge) :=
  [[e.x],[e.x,lit .k],[e.x,lit .«ṭ»]].filter fun xs =>
    e.y == lit .«ś» && stops (e.atPair ⟨xs,[e.y]⟩)

def LeftStop (e : Edge) (xs : List Letter) :=
  e.close = true ∧ e.final = true ∧ e.y = lit .«ś» ∧
    ((e.x = lit .«ṅ» ∧ (xs = [e.x] ∨ xs = [e.x,lit .k])) ∨
     (e.x = lit .«ṇ» ∧ (xs = [e.x] ∨ xs = [e.x,lit .«ṭ»])))

private theorem left_iff (e : Edge) (xs : List Letter) : xs ∈ stopsAt e ↔ LeftStop e xs := by
  by_cases y : e.y = lit .«ś»
  · have sh : Shar (lit .«ś») := (shar_iff _).mp (by decide)
    simp only [stopsAt,List.mem_filter,Bool.and_eq_true,beq_iff_eq,y,true_and,
      exactStops.iff_spec,StopsSpec,Edge.atPair,Same,Output,OnLeft,Pieces.mk.injEq,
      and_true,sh,LeftStop]
    refine and_iff_right_of_imp ?_
    rintro ⟨_,_,⟨_,rfl|rfl⟩|⟨_,rfl|rfl⟩⟩ <;> simp
  · simp [stopsAt,LeftStop,y]

def follow (e : Edge) (ext : Bool) (xs : List Letter) : Consonants.Aspiration :=
  ⟨(xs.getLast?.bind base).getD .h,(base e.y).getD .h,e.close,e.final,
    e.rest.head?.bind base,ext,.ch⟩

def expansion (e : Edge) (ext : Bool) : List Pieces :=
  (stopsAt e).flatMap fun xs =>
    [⟨xs,[e.y]⟩] ++ (if Consonants.chRun (follow e ext xs) then [⟨xs,[lit .ch]⟩] else [])

def NextA (e : Edge) (ext : Bool) :=
  let n := e.rest.head?.bind base
  Consonants.Vowel n ∨ n ∈ [some Sound.h,some .y,some .v,some .r] ∨
    (ext = true ∧ n ∈ [some Sound.l,some .«ñ»,some .m,some .«ṅ»,some .«ṇ»,some .n])

private theorem jhay (e : Edge) (xs : List Letter) (h : LeftStop e xs) :
    (∃ z, Consonants.Fourth ((xs.getLast?.bind base).getD .h) z) ↔ xs ≠ [e.x] := by
  rcases h.2.2.2 with ⟨x,rfl|rfl⟩|⟨x,rfl|rfl⟩ <;>
    simp [x,Consonants.Fourth,base,lit,Batch.B126.Phone.radical]

-- connects: Panini.Certified.Sibilants | Panini.Certified.Consonants | expansion_iff | Only the left-attached k or ṭ lets the following ś take the ch option in its proper right environment.
theorem expansion_iff (e : Edge) (ext : Bool) (p : Pieces) :
    p ∈ expansion e ext ↔ LeftStop e p.left ∧
      (p.right = [e.y] ∨ (p.left ≠ [e.x] ∧ NextA e ext ∧ p.right = [lit .ch])) := by
  have opt (xs : List Letter) (h : LeftStop e xs) :
      Consonants.chRun (follow e ext xs) = true ↔ xs ≠ [e.x] ∧ NextA e ext := by
    simp only [Consonants.exactCha.iff_spec,Consonants.chSpec,Consonants.ShaEnvironment,
      follow,jhay e xs h,h.1,h.2.1,h.2.2.1,NextA]
    simp [lit,base,Batch.B126.Phone.radical]
  rcases p with ⟨l,r⟩
  simp only [expansion,List.mem_flatMap,left_iff,List.mem_append,List.mem_singleton,
    List.mem_ite_nil_right,Pieces.mk.injEq]
  constructor
  · rintro ⟨xs,h,⟨rfl,rfl⟩|⟨k,rfl,rfl⟩⟩
    · exact ⟨h,.inl rfl⟩
    · exact ⟨h,.inr ⟨((opt _ h).mp k).1,((opt _ h).mp k).2,rfl⟩⟩
  · rintro ⟨h,eq|⟨n,a,eq⟩⟩
    · exact ⟨l,h,.inl ⟨rfl,eq⟩⟩
    · exact ⟨l,h,.inr ⟨(opt l h).mpr ⟨n,a⟩,rfl,eq⟩⟩

private def prang : Edge := {x := lit .«ṅ»,y := lit .«ś»,rest := [lit .a]}

example : expansion prang false =
    [⟨[lit .«ṅ»],[lit .«ś»]⟩,⟨[lit .«ṅ»,lit .k],[lit .«ś»]⟩,
      ⟨[lit .«ṅ»,lit .k],[lit .ch]⟩] ∧
    (expansion {prang with x := lit .«ṇ»,rest := [lit .l]} false).length = 2 ∧
    (expansion {prang with x := lit .«ṇ»,rest := [lit .l]} true).length = 3 := by decide

/-! ## A receiving prescription, the inherited edit and the adjacent dental

The lexical tests below ask whether a *single isolated* initial s
admits the positive prescription. The 55 template then checks the
actual focus, boundary and whole window. A result contains the number
of the receiving prescription and the word after one internal 8.4.41
contact on its right. Thus the t of stanbh and the th of sthu do not
survive unchanged. Treat the next position as a simple sound in the
same unit. Other positions retain vowel length.

This is the positive stage through 70 and the enumerated 98 list,
before optional 71, other grants or later vetoes. At 70 we include
the direct path and all of sev. At 67–69 the intervening pieces can
be aṭ, a copy or both. Keys, senses and copy ownership follow
`Certified.SibilantCases`, in particular the distinction between the
inherent nasal and stabh with num.
-/

namespace Right

open SibilantCases
open Retroflexion (Site Gap)

abbrev Phone := Retroflexion.Letter

def sound := Retroflexion.lit

structure Target where
  focus : Phone := sound .s
  next : Sound
  tail : List Phone := []
  connected : Bool := true
  final : Bool := false

def targetSite (l : List Phone) (t : Target) : Site :=
  {before := l,focus := t.focus,after := sound t.next :: t.tail,
   inSamhita := t.connected,padaFinal := t.final,
   out := l ++ sound .«ṣ» :: sound t.next :: t.tail}

def assimilate (x z : Sound) : Consonants.Contact :=
  ⟨x,.«ṣ»,true,.internal,false,z⟩

def place (x : Sound) : List Sound :=
  match Consonants.change .retroflex x with
  | none => [x]
  | some z => if Consonants.runRetro (assimilate x z) then [z] else []

def Neighbour (x z : Sound) :=
  Consonants.matchesRow .retroflex x z ∨
    (x ∉ [Sound.s,.t,.th,.d,.dh,.n] ∧ z = x)

private theorem place_iff (x z : Sound) : z ∈ place x ↔ Neighbour x z := by
  have yes (other : Sound) : Consonants.runRetro (assimilate x other) = true ↔
      Consonants.matchesRow .retroflex x other := by
    simp [Consonants.exactRetroflex.iff_spec,Consonants.retroSpec,assimilate,
      Consonants.veto42,Consonants.veto43]
  simp only [place,yes]
  cases x <;>
    simp [Consonants.change,Consonants.member,Consonants.matchesRow,Neighbour,
      Batch.B199.emit,Batch.B199.stopAt,List.zip,yes]

def applyTo (t : Target) (l : List Phone) (numbers : List Nat) :=
  numbers.flatMap fun n =>
    if retro ⟨n,targetSite l t⟩ then
      (place t.next).map fun z => (n,l ++ sound .«ṣ» :: sound z :: t.tail)
    else []

def Realized (t : Target) (l word : List Phone) :=
  t.connected = true ∧ t.final = false ∧ t.focus = sound .s ∧
    ∃ z, Neighbour t.next z ∧ word = l ++ sound .«ṣ» :: sound z :: t.tail

private theorem apply_iff (t : Target) (l : List Phone) (ns : List Nat)
    (n : Nat) (w : List Phone)
    (scope : n ∈ ns → 56 ≤ n ∧ n ≤ 119 ∧ n ≠ 78 ∧ n ≠ 79) :
    (n,w) ∈ applyTo t l ns ↔ n ∈ ns ∧ Realized t l w := by
  have edits (m : n ∈ ns) :
      retro ⟨n,targetSite l t⟩ = true ↔
        t.connected = true ∧ t.final = false ∧ t.focus = sound .s := by
    obtain ⟨a,b,c,d⟩ := scope m
    simp [exactRetro.iff_spec,RetroSpec,targetSite,Retroflexion.Input,
      Retroflexion.Result,a,b,c,d,sound]
  simp only [applyTo,List.mem_flatMap,List.mem_ite_nil_right,List.mem_map,
    Prod.mk.injEq,place_iff]
  constructor
  · rintro ⟨_,m,h,z,k,rfl,rfl⟩
    obtain ⟨a,b,c⟩ := (edits m).mp h
    exact ⟨m,a,b,c,z,k,rfl⟩
  · rintro ⟨m,a,b,c,z,k,rfl⟩
    exact ⟨n,m,(edits m).mpr ⟨a,b,c⟩,z,k,rfl,rfl⟩

structure VerbSite where
  prep : Retroflexion.Preverb
  sounds : List Phone
  item : Component
  sense : Sense := .other
  pieces : List (Gap × List Phone) := []
  atCopy : Bool := false
  owner : Nat := 0
  host : Nat := 0
  upasarga : Bool := true
  t : Target

def parse (q : VerbSite) : Verbal :=
  {prep := q.prep,edge := q.sounds,item := q.item,sense := q.sense,
   owner := q.owner,host := q.host,upasarga := q.upasarga,
   gap := q.pieces.map Prod.fst,atCopy := q.atCopy}

def proposals (q : VerbSite) : List Nat :=
  let v := parse q
  (if expanded propUp v then [67] else []) ++
  (if expanded leanOn v then [68] else []) ++
  (if expanded eat v then [69] else []) ++
  (if onThree v then [70] else [])

def verbForms (q : VerbSite) :=
  applyTo q.t (q.sounds ++ q.pieces.flatMap Prod.snd) (proposals q)

def Granted (q : VerbSite) (n : Nat) :=
  let v := parse q
  q.upasarga = true ∧ q.owner = q.host ∧
    ((n = 67 ∧ Retroflexion.Governs q.sounds.reverse ∧ q.item = .stanbh ∧ Full v) ∨
     (n = 68 ∧ q.prep = .ava ∧ q.item = .stanbh ∧
       (q.sense = .support ∨ q.sense = .near) ∧ Full v) ∨
     (n = 69 ∧ (q.prep = .vi ∨ q.prep = .ava) ∧ q.item = .svan ∧
       q.sense = .eatNoisily ∧ Full v) ∨
     (n = 70 ∧ Three v ∧
       ((q.item = .sev ∧ Full v) ∨
        (((q.item = .sita ∨ q.item = .saya) ∨ LastFive q.item) ∧
          q.atCopy = false ∧ q.pieces = []))))

private theorem proposals_iff (q : VerbSite) (n : Nat) :
    n ∈ proposals q ↔ Granted q n := by
  simp only [proposals,List.mem_append,List.mem_ite_nil_right,List.mem_singleton,
    exactProp.iff_spec,exactSupport.iff_spec,exactEat.iff_spec,exactThree.iff_spec,
    Expanded,PropUpSpec,LeanOnSpec,EatSpec,OnThreeSpec,Linked,FromPrefix,Granted]
  by_cases u : q.upasarga = true <;> by_cases o : q.owner = q.host <;>
    simp [parse,u,o,Retroflexion.sharp,Retroflexion.Input,Retroflexion.Result,
      or_assoc,and_assoc,and_comm,and_left_comm]

-- connects: Panini.Certified.SibilantCases | Panini.Certified.Consonants | Right.verbal_iff | The lexical and semantic restrictions on s determine which actual following dental is retroflexed within the unit.
theorem verbal_iff (q : VerbSite) (n : Nat) (w : List Phone) :
    (n,w) ∈ verbForms q ↔ Granted q n ∧
      Realized q.t (q.sounds ++ q.pieces.flatMap Prod.snd) w := by
  have h (m : n ∈ proposals q) : 56 ≤ n ∧ n ≤ 119 ∧ n ≠ 78 ∧ n ≠ 79 := by
    rcases (proposals_iff q n).mp m with ⟨_,_,⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩⟩ <;> decide
  rw [verbForms,apply_iff _ _ _ _ _ h,proposals_iff]

structure CompoundSite where
  first : First
  second : Second
  inName : Bool := false
  left : List Phone
  t : Target

def names (q : CompoundSite) : List Nat :=
  if listedPair {first := q.first,second := q.second,inName := q.inName} then [98] else []

def compounds (q : CompoundSite) := applyTo q.t q.left (names q)

-- connects: Panini.Certified.SibilantCases | Panini.Certified.Consonants | Right.compounds_iff | In the listed combinations the inherited ṣ can change the th or n in the second member, preserving its tail.
theorem compounds_iff (q : CompoundSite) (n : Nat) (w : List Phone) :
    (n,w) ∈ compounds q ↔ (Listed q.first q.second q.inName ∧ n = 98) ∧
      Realized q.t q.left w := by
  have k : n ∈ names q ↔ Listed q.first q.second q.inName ∧ n = 98 := by
    simp [names,List.mem_ite_nil_right,exactPairs.iff_spec,ListedPairSpec,
      Retroflexion.sharp,Retroflexion.Input,Retroflexion.Result]
  have h (m : n ∈ names q) : 56 ≤ n ∧ n ≤ 119 ∧ n ≠ 78 ∧ n ≠ 79 := by
    rw [(k.mp m).2]
    decide
  rw [compounds,apply_iff _ _ _ _ _ h,k]

private def ava : VerbSite :=
  {prep := .ava,sounds := [sound .a,sound .v,sound .a],item := .stanbh,sense := .near,
   t := {next := .t, tail := [sound .a,sound .m,sound .bh]}}

example : verbForms ava =
      [(68,ava.sounds ++ [sound .«ṣ»,sound .«ṭ»,sound .a,sound .m,sound .bh])] ∧
    verbForms {ava with sense := .other} = [] ∧
    verbForms {ava with item := .stabhNum} = [] ∧
    verbForms {ava with owner := 1} = [] := by decide

private def prati : VerbSite :=
  {ava with
    prep := .prati,sounds := [sound .p,sound .r,sound .a,sound .t,sound .i],
    sense := .other}

private def vi : VerbSite :=
  {prep := .vi,sounds := [sound .v,sound .i],item := .svan,sense := .eatNoisily,
   t := {next := .v,tail := [sound .a,sound .n]}}

example : verbForms prati =
      [(67,prati.sounds ++ [sound .«ṣ»,sound .«ṭ»,sound .a,sound .m,sound .bh])] ∧
    verbForms {prati with t.focus := sound .«ś»} = [] ∧
    verbForms vi = [(69,vi.sounds ++ [sound .«ṣ»,sound .v,sound .a,sound .n])] ∧
    verbForms {vi with sense := .other} = [] := by decide

private def sev : VerbSite :=
  {vi with item := .sev,sense := .other,t := {next := .e,tail := [sound .v]}}

example : verbForms sev = [(70,sev.sounds ++ [sound .«ṣ»,sound .e,sound .v])] ∧
    proposals {sev with pieces := [(.augmentA,[sound .a])]} = [70] ∧
    proposals {sev with item := .sita,pieces := [(.augmentA,[sound .a])]} = [] ∧
    verbForms {sev with t.final := true} = [] := by decide

example : compounds
    {first := .su,second := .sthu,left := [sound .s,sound .u],
     t := {next := .th,tail := [sound .u]}} =
    [(98,[sound .s,sound .u,sound .«ṣ»,sound .«ṭh»,sound .u])] := by decide

end Right

/-! ## A preceding word in Vedic usage

Here the whole left conditioning window is the last letter of the
preceding word. This fixes direct adjacency, without a 58 intervener.
The right window includes the root remainder and the following
material separately. Thus an n in the latter cannot block the change
of san and a vowel there cannot undo the block. For the first niyama
reading of 108 we narrow the two results of 106. The lexical sah grant
in 109 supersedes the general option and can also succeed with no iṇ
or ku. Return the actual class for a phonological route and no class
when the lexical grant settles the contact by itself.

This interface is for the general preceding-word proposal and its
two verbal refinements only, before further Vedic or lexical vetoes.
The Kāśikā numbers in the Puṣpā edition are two lower here.
-/

namespace Hymn

open SibilantCases
open Retroflexion (Site)
open SibilantLimits (Sequence Register Vedic Prior)

abbrev Ph := Retroflexion.Letter
def phon := Retroflexion.lit

structure Input where
  previous : String
  edge : Ph
  root : String
  remainder : List Ph
  suffix : List Ph := []
  focus : Ph := phon .s
  joined : Bool := true
  final : Bool := false
  register : Register := .rc

def form (q : Input) (z : Sound) :=
  q.edge :: phon z :: (q.remainder ++ q.suffix)

def contact (q : Input) (z : Sound) : Sequence :=
  {register := q.register,site :=
    {before := [q.edge],focus := q.focus,
     after := q.remainder ++ q.suffix,out := form q z,
     inSamhita := q.joined,padaFinal := q.final}}

def specialSah (q : Input) := overcome ⟨contact q .«ṣ»,q.previous,q.root⟩

def trial (q : Input) (z : Sound) :=
  if q.root = "san" then win ⟨contact q z,q.root,q.remainder⟩
  else SibilantLimits.priorWord (contact q z)

def variants (q : Input) : List (Option Group × List Ph) :=
  if specialSah q then [(none,form q .«ṣ»)]
  else [Group.iN,.ku].flatMap fun g =>
    if member (q.edge,g) then
      ([Sound.s,.«ṣ»].filter (trial q)).map fun z => (some g,form q z)
    else []

def Frame (q : Input) :=
  q.joined = true ∧ q.final = false ∧ q.focus = phon .s ∧ Vedic q.register

def NamedSah (q : Input) :=
  q.root = "sah" ∧ q.previous ∈ ["pṛtanā","ṛta","ṛti"]

def FinalN (q : Input) := ∃ xs, q.remainder = xs ++ [phon .n]

def Alternatives (q : Input) (w : List Ph) :=
  (w = form q .s ∧ (q.root = "san" → FinalN q)) ∨
  (w = form q .«ṣ» ∧ (q.root = "san" → ¬FinalN q))

private theorem prior (q : Input) (g : Group) (c : Classifies (q.edge,g)) :
    Prior [q.edge] 0 := by
  refine .inl ⟨q.edge,[],rfl,?_,rfl⟩
  rcases c with ⟨sym,b,⟨_,k⟩|⟨_,k⟩⟩
  · exact ⟨sym,List.mem_append_left Retroflexion.velars k,b⟩
  · exact ⟨sym,List.mem_append_right
      [Sound.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au,.h,.y,.v,.r,.l] k,b⟩

private theorem sah_iff (q : Input) : specialSah q = true ↔ Frame q ∧ NamedSah q := by
  simp [specialSah,exactOvercome.iff_spec,OvercomeSpec,Retroflexion.Input,
    Retroflexion.Result,contact,Frame,NamedSah,phon,form,and_assoc]

private theorem trial_iff (q : Input) (g : Group) (c : Classifies (q.edge,g)) (z : Sound)
    (hz : z = .s ∨ z = .«ṣ») :
    trial q z = true ↔ Frame q ∧ Alternatives q (form q z) := by
  have p := prior q g c
  rcases hz with rfl|rfl <;> by_cases k : q.root = "san" <;>
    simp [trial,k,exactGain.iff_spec,WinSpec,EndingN,SibilantLimits.ConnectedVedic,
      SibilantLimits.exactPriorWord.iff_spec,SibilantLimits.PriorWordSpec,
      Retroflexion.Input,Retroflexion.Result,Retroflexion.Both,contact,Frame,
      Alternatives,FinalN,form,phon,Retroflexion.lit,p,and_assoc]

private theorem reached (q : Input) (m : Option Group) (w : List Ph) :
    (∃ g : Group, (g = .iN ∨ g = .ku) ∧ member (q.edge,g) = true ∧
      ∃ z ∈ [Sound.s,.«ṣ»], trial q z = true ∧ (some g,form q z) = (m,w)) ↔
    Frame q ∧ (∃ g, m = some g ∧ Classifies (q.edge,g)) ∧ Alternatives q w := by
  constructor
  · rintro ⟨g,_,b,z,h,t,e⟩
    have c := (exactClass.iff_spec _).mp b
    have hz : z = .s ∨ z = .«ṣ» := by simpa using h
    obtain ⟨f,a⟩ := (trial_iff q g c z hz).mp t
    cases e
    exact ⟨f,⟨g,rfl,c⟩,a⟩
  · rintro ⟨f,⟨g,rfl,c⟩,a⟩
    refine ⟨g,by cases g <;> simp,(exactClass.iff_spec _).mpr c,?_⟩
    rcases a with ⟨rfl,d⟩|⟨rfl,s⟩
    · exact ⟨.s,by simp,(trial_iff q g c _ (.inl rfl)).mpr ⟨f,.inl ⟨rfl,d⟩⟩,rfl⟩
    · exact ⟨.«ṣ»,by simp,(trial_iff q g c _ (.inr rfl)).mpr ⟨f,.inr ⟨rfl,s⟩⟩,rfl⟩

-- connects: Panini.Certified.SibilantCases | Panini.Certified.SibilantLimits | Hymn.variants_iff | The general preceding-word option is narrowed at the actual end of san and displaced at a named sah contact.
theorem variants_iff (q : Input) (m : Option Group) (w : List Ph) :
    (m,w) ∈ variants q ↔ Frame q ∧
      ((NamedSah q ∧ m = none ∧ w = form q .«ṣ») ∨
       (¬NamedSah q ∧ (∃ g, m = some g ∧ Classifies (q.edge,g)) ∧ Alternatives q w)) := by
  rw [variants]
  split
  · next h =>
    obtain ⟨f,n⟩ := (sah_iff q).mp h
    simp [f,n]
  · next h =>
    simp only [List.mem_flatMap,List.mem_ite_nil_right,List.mem_map,List.mem_filter,
      and_assoc,List.mem_cons,List.not_mem_nil,or_false]
    have r := reached q m w
    simp only [List.mem_cons,List.not_mem_nil,or_false] at r
    rw [r]
    by_cases f : Frame q
    · have n : ¬NamedSah q := fun u => h ((sah_iff q).mpr ⟨f,u⟩)
      simp [n]
    · simp [f]

private def san : Input :=
  {previous := "go",edge := phon .o,root := "san",remainder := [phon .a,phon .n],
   suffix := [phon .i,phon .m]}

example : variants san = [(some .iN,form san .s)] ∧
    variants {san with remainder := [.simple .aa],suffix := []} =
      [(some .iN,[phon .o,phon .«ṣ»,.simple .aa])] ∧
    variants {san with register := .ordinary} = [] := by decide

private def sah : Input :=
  {previous := "ṛta",edge := phon .a,root := "sah",remainder := [phon .a,phon .h]}

example : variants sah = [(none,form sah .«ṣ»)] ∧
    variants {sah with previous := "other"} = [] ∧
    variants {sah with joined := false} = [] ∧
    variants {sah with previous := "ṛti",edge := .simple .ii} =
      [(none,[.simple .ii,phon .«ṣ»,phon .a,phon .h])] := by decide

private def stoma : Input :=
  {previous := "go",edge := phon .o,root := "stu",remainder := [phon .t,phon .o],
   suffix := [phon .m,phon .a],register := .yajus}

example : variants stoma = [(some .iN,form stoma .s),(some .iN,form stoma .«ṣ»)] ∧
    variants {stoma with joined := false} = [] := by decide

end Hymn
end Panini.Whole.SoundContactSites
