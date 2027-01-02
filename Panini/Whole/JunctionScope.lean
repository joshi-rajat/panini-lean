import Panini.Certified.VowelJunctions
import Panini.Certified.VedicLoss
import Panini.Certified.AdverbialChanges
import Panini.Whole.FriendStem

/-!
# Which positions survive a special junction?

Five local studies on the Kāśikā readings documented at the individual
rules in Certified.Sandhi, VowelJunctions, Hiatus, VedicLoss and
AdverbialChanges. Numbers follow the pinned table.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.96.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.133.htm
* https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/चतुर्थः_पादः

Each study starts from segmented, analysed material. The scope is the
named alternatives at this stage, with no independent hiatus protection,
accent processing or claim of a general precedence order. A failed
search gives no analysis in the fragment. Test cases include artificial
changes to one feature of an analysis.
-/

namespace Panini.Whole.JunctionScope
open Certified
open Batch.B126 (Phone)
open Sandhi (basic aa ii Letter Window)
abbrev Span := List Letter

/-! ## Grading after an a-vowel

At an ordinary ik contact the strong grade of a governed short liquid
and the right vowel of internal us displace guṇa. For a denominative
the weak grade re-enters through 92. At āṭ use 90. Other more specific
contexts, in particular om, āṅ and the special ec roots, are excluded.
The full right tail remains outside the edit. -/

structure Edge where
  x : Letter
  y : Letter
  joined : Bool := true

def Edge.atSpan (q : Edge) (s : Span) : Window := ⟨q.x,q.y,q.joined,s⟩

def grades (q : Edge) (s : Span) (table : Sandhi.Table) :=
  ∃ z, q.y.base = some z ∧ (z,s) ∈ table

def normal (q : Edge) (s : Span) :=
  Sandhi.basicGuna (q.atSpan s) || Sandhi.elevated (q.atSpan s)

def Normal (q : Edge) (s : Span) :=
  q.joined = true ∧ Sandhi.A q.x ∧
    (grades q s Sandhi.gunaRows ∨ (Sandhi.Ec q.y ∧ grades q s Sandhi.vrddhiRows))

theorem normal_iff (q : Edge) (s : Span) : normal q s = true ↔ Normal q s := by
  rw [normal,Bool.or_eq_true,Sandhi.exactGuna.iff_spec,Sandhi.exactVrddhi.iff_spec]
  simp only [Sandhi.Guna,Sandhi.Elevated,Edge.atSpan,Normal,← and_or_left]
  rfl

structure Internal extends Edge where
  origin : Sandhi.LeftSource := .other
  padaEnd : Bool := false
  root : Sandhi.Dhatu := .absent
  targets : List Nat := []
  tail : Span := []

def verbal (q : Internal) (s : Span) : Sandhi.Verbal :=
  ⟨q.atSpan s,q.root,if q.origin == .preverb then q.targets else []⟩

def context (q : Internal) (s : Span) : Sandhi.Context :=
  {w := q.atSpan s, origin := q.origin, padaEnd := q.padaEnd, tail := q.tail}

def exceptionTest (q : Internal) (s : Span) :=
  Sandhi.augment ⟨q.atSpan s,q.origin⟩ ||
    Sandhi.rootR (verbal q s) || Sandhi.derivedR (verbal q s) || Sandhi.us (context q s)

def Governed (q : Internal) :=
  q.origin = .preverb ∧
    ∃ n ∈ q.targets, q.root = .simple n ∨ q.root = .fromSubanta n

def Liquid (q : Internal) :=
  Sandhi.A q.x ∧ Governed q ∧ (q.y = basic .«ṛ» ∨ q.y = basic .«ḷ»)

def Special (q : Internal) (s : Span) :=
  q.joined = true ∧
  ((q.origin = .augmentAt ∧ q.x = aa ∧ grades q.toEdge s Sandhi.vrddhiRows) ∨
   (Liquid q ∧ (grades q.toEdge s Sandhi.vrddhiRows ∨
     ((∃ n, q.root = .fromSubanta n) ∧ grades q.toEdge s Sandhi.gunaRows))) ∨
   (Sandhi.A q.x ∧ q.padaEnd = false ∧ q.origin ≠ .augmentAt ∧
    q.y = basic .u ∧ (∃ r, q.tail = basic .s :: r) ∧ s = [basic .u]))

theorem exception_iff (q : Internal) (s : Span) :
    exceptionTest q s = true ↔ Special q s := by
  have a : Sandhi.Governs (verbal q s) ↔ Governed q := by
    by_cases p : q.origin = .preverb <;> simp [Sandhi.Governs,Governed,verbal,p]
  have r : Sandhi.RStart (verbal q s) ↔ Liquid q := by
    rw [Sandhi.RStart,a]
    rfl
  simp only [exceptionTest,Bool.or_eq_true,Sandhi.exactAt.iff_spec,
    Sandhi.exactRootR.iff_spec,Sandhi.exactDerivedR.iff_spec,Sandhi.exactUs.iff_spec,
    Sandhi.AugmentGrade,Sandhi.RootR,Sandhi.DerivedR,Sandhi.Us,r]
  simp only [Special,context,verbal,Edge.atSpan,grades,Sandhi.Graded]
  constructor
  · rintro (((⟨j,h⟩|⟨j,l,g⟩)|⟨d,j,l,g|g⟩)|⟨j,h⟩)
    · exact ⟨j,.inl h⟩
    · exact ⟨j,.inr (.inl ⟨l,.inl g⟩)⟩
    · exact ⟨j,.inr (.inl ⟨l,.inl g⟩)⟩
    · exact ⟨j,.inr (.inl ⟨l,.inr ⟨d,g⟩⟩)⟩
    · exact ⟨j,.inr (.inr h)⟩
  · rintro ⟨j,h|⟨l,g|⟨d,g⟩⟩|h⟩
    · exact .inl (.inl (.inl ⟨j,h⟩))
    · exact .inl (.inl (.inr ⟨j,l,g⟩))
    · exact .inl (.inr ⟨d,j,l,.inr g⟩)
    · exact .inr ⟨j,h⟩

/-- Search both finite grade tables and the one possible right-vowel
result. Test for displacement across all outputs, including those
different from the one the caller hopes to obtain. -/
def choices : List Span :=
  ([basic .u] :: (Sandhi.gunaRows ++ Sandhi.vrddhiRows).map Prod.snd).eraseDups

def specials (q : Internal) := choices.filter (exceptionTest q)

def join (q : Internal) : List Span :=
  let found := specials q
  let results := if found.isEmpty then choices.filter (normal q.toEdge) else found
  results.map (· ++ q.tail)

def Reading (q : Internal) (word : Span) :=
  ∃ s, (Special q s ∨ ((∀ t, ¬Special q t) ∧ Normal q.toEdge s)) ∧ word = s ++ q.tail

theorem search (q : Edge) (s : Span) :
    (grades q s Sandhi.gunaRows ∨ grades q s Sandhi.vrddhiRows ∨ s = [basic .u]) →
      s ∈ choices := by
  have sub : ∀ x ∈ [basic .u] :: (Sandhi.gunaRows ++ Sandhi.vrddhiRows).map Prod.snd,
      x ∈ choices := by decide
  intro h
  apply sub s
  simp only [List.mem_cons,List.mem_map,List.mem_append]
  rcases h with ⟨z,_,m⟩|⟨z,_,m⟩|rfl
  · exact .inr ⟨(z,s),.inl m,rfl⟩
  · exact .inr ⟨(z,s),.inr m,rfl⟩
  · exact .inl rfl

theorem specials_iff (q : Internal) (s : Span) : s ∈ specials q ↔ Special q s := by
  rw [specials,List.mem_filter,exception_iff,and_iff_right_of_imp]
  intro h
  apply search q.toEdge
  rcases h.2 with ⟨_,_,g⟩ | ⟨_,g|⟨_,g⟩⟩ | ⟨_,_,_,_,_,e⟩
  · exact .inr (.inl g)
  · exact .inr (.inl g)
  · exact .inl g
  · exact .inr (.inr e)

theorem join_iff (q : Internal) (word : Span) : word ∈ join q ↔ Reading q word := by
  have empty : (specials q).isEmpty = true ↔ ∀ t, ¬ Special q t := by
    rw [List.isEmpty_iff,List.eq_nil_iff_forall_not_mem]
    simp only [specials_iff]
  have full (s : Span) : s ∈ choices.filter (normal q.toEdge) ↔ Normal q.toEdge s := by
    rw [List.mem_filter,normal_iff,and_iff_right_of_imp]
    intro h
    apply search q.toEdge
    rcases h.2.2 with g|⟨_,g⟩
    · exact .inl g
    · exact .inr (.inl g)
  unfold join Reading
  dsimp only
  rw [List.mem_map]
  apply exists_congr
  intro s
  split
  · rename_i h
    have n := empty.mp h
    simp [full,n,n s,eq_comm]
  · rename_i h
    simp [specials_iff,mt empty.mpr h,eq_comm]

def liquid : Internal :=
  {x := basic .a,y := basic .«ṛ»,origin := .preverb,root := .simple 7,targets := [7]}
def usSite : Internal := {x := aa,y := basic .u,tail := [basic .s,basic .t]}

theorem competition :
    join liquid = [[aa,basic .r]] ∧
    join {liquid with targets := [8]} = [[basic .a,basic .r]] ∧
    join {liquid with root := .fromSubanta 7} = [[basic .a,basic .r],[aa,basic .r]] ∧
    join {liquid with y := Sandhi.rr} = [[basic .a,basic .r]] ∧
    join usSite = [[basic .u,basic .s,basic .t]] ∧
    join {usSite with padaEnd := true} = [[basic .o,basic .s,basic .t]] ∧
    join {usSite with origin := .augmentAt} = [[basic .au,basic .s,basic .t]] ∧
    join {usSite with joined := false} = [] := by decide

/-! ## Release from the first-two-case contraction

104 is an independent bar even if 106 could undo 105. Follow a release
by 104 to its ordinary grade. For a release by 105 alone stop with both
sources, before any other operation. These are proposals in the
102–106 fragment before e.g. the separate am exception. -/
open VowelJunctions (CaseSite Site Merged Ic AfterLong intact)

def hold (q : CaseSite) := {q with w.out := q.w.same}

def direct (q : CaseSite) :=
  if VowelJunctions.noA (hold q) then
    normal ⟨q.w.x,q.w.y,q.w.connected⟩ q.w.out
  else if VowelJunctions.noLong (hold q) then
    VowelJunctions.noLong q || VowelJunctions.verseLong q
  else VowelJunctions.contraction q

def Bar (q : CaseSite) := Site q ∧ Sandhi.A q.w.x ∧ Ic q.w.y

def DirectReading (q : CaseSite) :=
  (Bar q ∧ Normal ⟨q.w.x,q.w.y,q.w.connected⟩ q.w.out) ∨
  (¬Bar q ∧
     ((AfterLong q ∧ intact q.w) ∨
      (Site q ∧ Merged q.w ∧ (AfterLong q → q.vedic = true))))

-- connects: Panini.Certified.VowelJunctions | Panini.Certified.Sandhi | direct_iff | The independent prohibition survives Vedic restoration and releases the pair for grading.
theorem direct_iff (q : CaseSite) : direct q = true ↔ DirectReading q := by
  have a : VowelJunctions.noA (hold q) = true ↔ Bar q := by
    rw [VowelJunctions.exactNoA.iff_spec]
    change Site q ∧ Sandhi.A q.w.x ∧ Ic q.w.y ∧ q.w.same = q.w.same ↔ _
    simp [Bar]
  have b : VowelJunctions.noLong (hold q) = true ↔ AfterLong q := by
    rw [VowelJunctions.exactNoLong.iff_spec]
    change AfterLong q ∧ q.w.same = q.w.same ↔ _
    simp
  unfold direct
  split
  · rename_i h
    simp [normal_iff,DirectReading,a.mp h]
  · rename_i h
    have n := mt a.mpr h
    split
    · rename_i t
      have l := b.mp t
      simp only [DirectReading,n,false_and,not_false_eq_true,true_and,false_or,
        Bool.or_eq_true,VowelJunctions.exactNoLong.iff_spec,VowelJunctions.exactVerseLong.iff_spec,
        VowelJunctions.VerseLong,l,l.1]
      simp [and_or_left,and_comm]
      exact ⟨by rintro (i|⟨_,i⟩|h) <;> first | exact .inl i | exact .inr h,
        by rintro (i|h) <;> first | exact .inl i | exact .inr (.inr h)⟩
    · rename_i t
      simp [DirectReading,n,mt b.mpr t,VowelJunctions.exactDirect.iff_spec]

def dual (x y : Letter) (s : Span) : CaseSite := ⟨.au,⟨x,y,true,s⟩,true⟩

theorem dual_cases :
    VowelJunctions.contraction (dual aa ii [aa]) = true ∧
    VowelJunctions.verseLong (dual aa ii [aa]) = true ∧
    direct (dual aa ii [aa]) = false ∧
    direct (dual aa ii [basic .e]) = true ∧
    direct (dual (basic .a) (basic .au) [basic .au]) = true ∧
    direct (dual ii (basic .au) [ii]) = true ∧
    direct (dual ii (basic .au) [ii,basic .au]) = true ∧
    direct {dual ii (basic .au) [ii] with vedic := false} = false := by decide

/-! ## Two sites at ṅasi and ṅas

The current stem is split immediately before its last phone. The
ending has already lost its markers. Test ec, short ṛ and the
i-family with the surviving a. Only the last route can supply a
derived y to 112. The final s remains outside the returned span.
An ec expansion is available only where 110 cannot absorb the a. -/

structure Oblique where
  pre : List Phone
  last : Phone
  ending : Sandhi.Sup
  joined : Bool := true

def nominal (q : Oblique) (s : Span) : Sandhi.Nominal :=
  {w := ⟨.ordinary q.last,basic .a,q.joined,s⟩, ending := q.ending}

def suffix : Sandhi.Sup → Hiatus.Sup
  | .ngasi => .ngasi
  | .ngas => .ngas
  | _ => .other

def slide (q : Oblique) :=
  Sandhi.beforeVowel Sandhi.yan (nominal q [basic .y,basic .a]).w

def secondary (q : Oblique) : Hiatus.Yan :=
  ⟨{x := Hiatus.lit .y, y := Hiatus.lit .a, connected := q.joined,
    out := .replace [Hiatus.lit .y,Hiatus.lit .u]},
    q.pre ++ [q.last],suffix q.ending,slide q⟩

def proceed (q : Oblique) (s : Span) :=
  Sandhi.obliqueEng (nominal q s) || VowelJunctions.oblique (nominal q s) ||
  ([Sandhi.Sup.ngasi,.ngas].contains q.ending && slide q &&
    s == [basic .y, if Hiatus.afterYan (secondary q) then basic .u else basic .a])

def ObliqueCase (q : Oblique) := q.ending = .ngasi ∨ q.ending = .ngas
def LastI (q : Oblique) := q.last = .p .i ∨ q.last = .ii
def Marked (q : Oblique) :=
  ∃ pre z, (z = Sound.kh ∨ z = .t) ∧ q.pre = pre ++ [.p z]

def ObliqueResult (q : Oblique) (s : Span) :=
  q.joined = true ∧ ObliqueCase q ∧
    (((q.last = .p .e ∨ q.last = .p .o) ∧ s = [.ordinary q.last]) ∨
     (q.last = .p .«ṛ» ∧ s = [basic .u,basic .r]) ∨
     (LastI q ∧ ((Marked q ∧ s = [basic .y,basic .u]) ∨
                 (¬Marked q ∧ s = [basic .y,basic .a]))))

theorem gliding (q : Oblique) : slide q = true ↔ q.joined = true ∧ LastI q := by
  have i : q.last.radical = .i ↔ LastI q := by
    unfold LastI
    cases q.last <;> simp [Phone.radical]
  rw [slide,Sandhi.exactGlide.iff_spec,Sandhi.BeforeVowel]
  have v : Sandhi.Ac (basic .a) := .inl (.head _)
  have cut (x : Span) : [basic .y,basic .a] = x ++ [basic .a] ↔ [basic .y] = x := by
    exact ⟨fun h => List.append_cancel_right (as := [basic .y]) h,fun h => by rw [← h]; rfl⟩
  simp [nominal,v,Sandhi.MapsTo,Sandhi.yanRows,Letter.base,i,cut] <;> simp [basic]

theorem follows (q : Oblique) :
    Hiatus.afterYan (secondary q) = true ↔
    q.joined = true ∧ LastI q ∧ ObliqueCase q ∧ Marked q := by
  have e : suffix q.ending = .ngasi ∨ suffix q.ending = .ngas ↔ ObliqueCase q := by
    unfold ObliqueCase
    cases q.ending <;> decide
  rw [Hiatus.exactYan.iff_spec,Hiatus.YanSpec]
  simp only [secondary,gliding,e]
  constructor
  · rintro ⟨j,⟨_,i⟩,_,⟨pre,z,v,h,_,m⟩,c,_⟩
    have eq := congrArg List.dropLast m
    refine ⟨j,i,c,pre,z,h,?_⟩
    simpa [List.dropLast_append_of_ne_nil] using eq.symm
  · rintro ⟨j,i,c,pre,z,h,m⟩
    exact ⟨j,⟨j,i⟩,rfl,⟨pre,z,q.last,h,i,by rw [m,List.append_assoc]; rfl⟩,c,⟨rfl,rfl⟩,rfl⟩

-- connects: Panini.Certified.Hiatus | Panini.Certified.Sandhi | oblique_iff | Only a derived glide carries the pre-glide stem into the test for the ending vowel.
theorem oblique_iff (q : Oblique) (s : Span) : proceed q s = true ↔ ObliqueResult q s := by
  have en : Sandhi.Eng (.ordinary q.last) ↔ q.last = .p .e ∨ q.last = .p .o := by
    unfold Sandhi.Eng
    cases q.last <;> simp [Letter.base,Phone.radical]
  have c : [Sandhi.Sup.ngasi,.ngas].contains q.ending = true ↔ ObliqueCase q :=
    by simp [ObliqueCase]
  have glide :
      ([Sandhi.Sup.ngasi,.ngas].contains q.ending && slide q &&
        s == [basic .y, if Hiatus.afterYan (secondary q) then basic .u else basic .a]) = true ↔
      q.joined = true ∧ ObliqueCase q ∧ LastI q ∧
      ((Marked q ∧ s = [basic .y,basic .u]) ∨ (¬Marked q ∧ s = [basic .y,basic .a])) := by
    simp only [Bool.and_eq_true,c,gliding,beq_iff_eq,follows]
    by_cases j : q.joined = true <;> by_cases b : ObliqueCase q <;>
      by_cases i : LastI q <;> simp [j,b,i]
    by_cases m : Marked q <;> simp [m,follows,j,b,i]
  rw [proceed,Bool.or_eq_true,Bool.or_eq_true,glide,Sandhi.exactObliqueEng.iff_spec,
    VowelJunctions.exactOblique.iff_spec]
  simp only [Sandhi.ObliqueEng,VowelJunctions.Oblique,nominal,en,ObliqueCase,
    ObliqueResult,show Letter.ordinary q.last = basic .«ṛ» ↔ q.last = .p .«ṛ» from by
      simp [basic],true_and]
  constructor
  · rintro ((⟨j,e,b,h⟩|⟨j,b,r,h⟩)|⟨j,b,i,h⟩)
    · exact ⟨j,b,.inl ⟨e,h⟩⟩
    · exact ⟨j,b,.inr (.inl ⟨r,h⟩)⟩
    · exact ⟨j,b,.inr (.inr ⟨i,h⟩)⟩
  · rintro ⟨j,b,⟨e,h⟩|⟨r,h⟩|⟨i,h⟩⟩
    · exact .inl (.inl ⟨j,e,b,h⟩)
    · exact .inl (.inr ⟨j,b,r,h⟩)
    · exact .inr ⟨j,b,i,h⟩

def resolve (q : Oblique) (s : Span) :=
  proceed q s ||
    ([Sandhi.Sup.ngasi,.ngas].contains q.ending && !proceed q [.ordinary q.last] &&
      Sandhi.beforeVowel Sandhi.ec (nominal q s).w)

def Resolution (q : Oblique) (s : Span) :=
  ObliqueResult q s ∨
  (q.joined = true ∧ ObliqueCase q ∧
    ((q.last = .p .ai ∧ s = [aa,basic .y,basic .a]) ∨
     (q.last = .p .au ∧ s = [aa,basic .v,basic .a])))

theorem resolve_iff (q : Oblique) (s : Span) : resolve q s = true ↔ Resolution q s := by
  have block : proceed q [.ordinary q.last] = true ↔
      q.joined = true ∧ ObliqueCase q ∧ (q.last = .p .e ∨ q.last = .p .o) := by
    rw [oblique_iff]
    simp [ObliqueResult]
  have ec (sym : Sound) (h : sym ∈ [Sound.e,.o,.ai,.au]) :
      q.last.radical = sym ↔ q.last = .p sym := by
    simp at h
    rcases h with rfl|rfl|rfl|rfl <;> cases q.last <;> simp [Phone.radical]
  have exp : Sandhi.beforeVowel Sandhi.ec (nominal q s).w = true ↔
      q.joined = true ∧
      ((q.last = .p .e ∧ s = [basic .a,basic .y,basic .a]) ∨
       (q.last = .p .o ∧ s = [basic .a,basic .v,basic .a]) ∨
       (q.last = .p .ai ∧ s = [aa,basic .y,basic .a]) ∨
       (q.last = .p .au ∧ s = [aa,basic .v,basic .a])) := by
    have v : Sandhi.Ac (basic .a) := .inl (.head _)
    rw [Sandhi.exactExpansion.iff_spec]
    simp [Sandhi.BeforeVowel,nominal,v,Sandhi.MapsTo,Sandhi.ecRows,Letter.base,
      or_and_right,exists_or,ec .e (by decide),ec .o (by decide),ec .ai (by decide),
      ec .au (by decide),and_assoc]
  rw [resolve,Bool.or_eq_true,Resolution,oblique_iff]
  apply or_congr_right
  have c : [Sandhi.Sup.ngasi,.ngas].contains q.ending = true ↔ ObliqueCase q :=
    by simp [ObliqueCase]
  simp only [Bool.and_eq_true,c,Bool.not_eq_true',← Bool.not_eq_true,block,exp]
  constructor
  · rintro ⟨⟨b,n⟩,j,⟨e,_⟩|⟨o,_⟩|h⟩
    · exact False.elim (n ⟨j,b,.inl e⟩)
    · exact False.elim (n ⟨j,b,.inr o⟩)
    · exact ⟨j,b,h⟩
  · rintro ⟨j,b,h⟩
    refine ⟨⟨b,?_⟩,j,.inr (.inr h)⟩
    rcases h with ⟨e,_⟩|⟨e,_⟩ <;> simp [e]

def friend : Oblique := {pre := [.p .s,.p .a,.p .kh],last := .p .i,ending := .ngas}

theorem contacts :
    resolve {friend with last := .p .e} [basic .a,basic .y,basic .a] = false ∧
    resolve {friend with last := .p .ai} [aa,basic .y,basic .a] = true ∧
    proceed friend [basic .y,basic .u] = true ∧
    proceed friend [basic .y,basic .a] = false ∧
    proceed {friend with last := .p .y} [basic .y,basic .u] = false ∧
    proceed {friend with last := .ii,pre := [.p .t]} [basic .y,basic .u] = true ∧
    proceed {friend with pre := [.p .k]} [basic .y,basic .a] = true ∧
    proceed {friend with last := .p .o} [basic .o] = true ∧
    proceed {friend with last := .p .«ṛ»} [basic .u,basic .r] = true ∧
    proceed {friend with last := .p .o,ending := .jas} [basic .o] = false := by decide

/-! ## The s of demonstrative su

One unprefixed analysed nominative singular, including its residue s,
and the next word. The supplied identifier records lexical origin.
Meter supplies two independent scans as at 134. A Vedic text can
support either reading of tyad or both. Use its joined comparison
spelling, but keep a retained s in the local result. Only loss before
a vowel can create a further a-vowel contact. -/

structure Demonstrative where
  lemma : String
  host : List Phone
  owner : Nat := 1
  numberOf : Nat := 1
  negative : Bool := false
  joined : Bool := true
  onset : Phone
  rest : List Phone := []
  target : Nat := 0
  kept : List VowelJunctions.Weight := []
  lost : List VowelJunctions.Weight := []
  register : Batch.B161.Register := .ordinary
  locus : String := ""
  earlier : List String := []
  later : List String := []
  witnesses : List (VedicLoss.Citation VedicLoss.Reference) := []

def letter (p : Phone) : Hiatus.Letter := {value := some p}

def pronoun (q : Demonstrative) : Hiatus.Pronoun :=
  ⟨⟨Hiatus.lit .s,letter q.onset,q.joined,.replace [letter q.onset]⟩,
   q.lemma,q.host,q.owner,q.numberOf,.su,q.negative⟩

def meter (q : Demonstrative) : VowelJunctions.Meter :=
  ⟨pronoun q,q.target,q.kept,q.lost⟩

def frame (q : Demonstrative) : VedicLoss.Window VedicLoss.Reference :=
  ⟨q.register,q.locus,q.earlier,FriendStem.spell (q.onset :: q.rest) :: q.later,q.witnesses⟩

def reference (q : Demonstrative) : VedicLoss.Reference :=
  ⟨q.lemma,[],(FriendStem.spell q.host).data,q.owner,q.numberOf,.nom,.sg⟩

def version (q : Demonstrative) (keep : Bool) : VedicLoss.Word :=
  ⟨(FriendStem.spell q.host).data,.su,"su".data,if keep then ['s'] else []⟩

def recital (q : Demonstrative) (keep : Bool) : VedicLoss.Junction :=
  ⟨frame q,reference q,q.joined,.su,['s'],.withRu,version q keep⟩

def dropSu (q : Demonstrative) :=
  Hiatus.pronounRun (pronoun q) || VowelJunctions.fill (meter q) ||
    VedicLoss.junction (recital q false)

def Related (q : Demonstrative) := q.joined = true ∧ q.owner = q.numberOf

def Common (q : Demonstrative) :=
  (q.lemma = "etad" ∨ q.lemma = "tad") ∧ Phone.p .k ∉ q.host ∧ q.negative = false

def Completes (q : Demonstrative) :=
  q.lemma = "tad" ∧ q.host = [.p .s,.p .a] ∧
  q.target = q.lost.length ∧ q.target ≠ q.kept.length

def Witness (q : Demonstrative) (keep : Bool) :=
  q.register = .vedic ∧ q.lemma = "tyad" ∧ (FriendStem.spell q.host).data = "sya".data ∧
    VedicLoss.Cited (frame q) (reference q)
      (VedicLoss.syaText (frame q).after .withRu (version q keep))

/-- The actual phone and the initial grapheme used in comparing
citations give the same hal test even for aspirated stops. -/
theorem initial (q : Demonstrative) :
    VedicLoss.Follows (frame q).after ↔ q.onset.vowel = false := by
  rw [← VedicLoss.hal_iff]
  have same : VedicLoss.hal (frame q).after = !q.onset.vowel := by
    unfold VedicLoss.hal
    rw [show VedicLoss.onset (frame q).after =
      (FriendStem.spell (q.onset :: q.rest)).data.head? from rfl]
    simp only [FriendStem.spell,Grammar.Phonemes.spell_data,List.map_cons,List.flatMap_cons]
    cases q.onset with
    | p sym => cases sym <;> rfl
    | _ => rfl
  simp [same]

theorem vocalic (x : Phone) : Hiatus.Vowel (letter x) ↔ x.vowel = true := by
  have d : decode .a 4 = [.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au] := by decide
  simp [Hiatus.Vowel,letter,Phone.vowel,d]

theorem variant (q : Demonstrative) (k : Bool) :
    VedicLoss.junction (recital q k) = true ↔
    Related q ∧ q.onset.vowel = false ∧ Witness q k := by
  rw [VedicLoss.exactSya.iff_spec]
  have v : (version q k).residue = [] ∨ (version q k).residue = ['s'] := by
    cases k <;> simp [version]
  have r : (frame q).register = q.register := rfl
  have b : (version q k).stem = (FriendStem.spell q.host).data := rfl
  simp only [VedicLoss.OfSya,recital,r,initial,v,b,Related,Witness]
  simp [reference,version,and_assoc,and_comm,and_left_comm]

theorem loss_iff (q : Demonstrative) :
    dropSu q = true ↔ Related q ∧
    ((q.onset.vowel = false ∧ (Common q ∨ Witness q false)) ∨
     (q.onset.vowel = true ∧ Completes q)) := by
  have c : Hiatus.pronounRun (pronoun q) = true ↔
      Related q ∧ q.onset.vowel = false ∧ Common q := by
    rw [Hiatus.exactPronoun.iff_spec]
    have p : ∃ x, (letter q.onset).value = some x := ⟨_,rfl⟩
    simp [Hiatus.PronounSpec,pronoun,p,vocalic,Hiatus.lit,Related,Common,
      and_assoc,and_comm,and_left_comm]
  have m : VowelJunctions.fill (meter q) = true ↔
      Related q ∧ q.onset.vowel = true ∧ Completes q := by
    rw [VowelJunctions.exactMeter.iff_spec]
    simp [VowelJunctions.Fills,meter,pronoun,Hiatus.lit,vocalic,Related,Completes,
      and_assoc,and_comm,and_left_comm]
  rw [dropSu,Bool.or_eq_true,Bool.or_eq_true,c,m,variant]
  constructor
  · rintro ((⟨r,v,t⟩|⟨r,v,t⟩)|⟨r,v,t⟩)
    · exact ⟨r,.inl ⟨v,.inl t⟩⟩
    · exact ⟨r,.inr ⟨v,t⟩⟩
    · exact ⟨r,.inl ⟨v,.inr t⟩⟩
  · rintro ⟨r,⟨v,t|t⟩|⟨v,t⟩⟩
    · exact .inl (.inl ⟨r,v,t⟩)
    · exact .inr ⟨r,v,t⟩
    · exact .inl (.inr ⟨r,v,t⟩)

def contact (p : Phone) : Edge := ⟨basic .a,.ordinary p,true⟩

def exposed (p : Phone) :=
  choices.filter fun s => normal (contact p) s || Sandhi.homogeneous ((contact p).atSpan s)

def Outcome (p : Phone) (s : Span) :=
  Normal (contact p) s ∨ (p.radical = .a ∧ s = [aa])

theorem exposed_iff (p : Phone) (s : Span) : s ∈ exposed p ↔ Outcome p s := by
  have same :
      Sandhi.Homogeneous ((contact p).atSpan s) ↔ p.radical = .a ∧ s = [aa] := by
    simp [Sandhi.Homogeneous,Sandhi.Family,contact,Edge.atSpan,Letter.base,basic,aa,
      Phone.radical,ii,Sandhi.uu,Sandhi.rr]
  rw [Outcome,exposed,List.mem_filter,Bool.or_eq_true,normal_iff,Sandhi.exactHomogeneous.iff_spec,
    same,and_iff_right_of_imp]
  rintro (g|⟨_,rfl⟩)
  · apply search (contact p)
    rcases g.2.2 with h|⟨_,h⟩
    · exact .inl h
    · exact .inr (.inl h)
  · decide

def bare (q : Demonstrative) := (q.host ++ q.onset :: q.rest).map Letter.ordinary

def retained (q : Demonstrative) :=
  (q.host ++ [Phone.p .s] ++ q.onset :: q.rest).map Letter.ordinary

def continueLoss (q : Demonstrative) : List Span :=
  if q.onset.vowel then
    (exposed q.onset).map fun s =>
      q.host.dropLast.map Letter.ordinary ++ s ++ q.rest.map Letter.ordinary
  else [bare q]

def readings (q : Demonstrative) : List Span :=
  (if dropSu q then continueLoss q else []) ++
  (if VedicLoss.junction (recital q true) then [retained q] else [])

def Sentence (q : Demonstrative) (w : Span) :=
  Related q ∧
  ((q.onset.vowel = false ∧
      (((Common q ∨ Witness q false) ∧ w = bare q) ∨ (Witness q true ∧ w = retained q))) ∨
   (q.onset.vowel = true ∧ Completes q ∧
      ∃ s, Outcome q.onset s ∧ w = basic .s :: (s ++ q.rest.map Letter.ordinary)))

private theorem given (b : Bool) (xs : List Span) (w : Span) :
    w ∈ (if b then xs else []) ↔ b = true ∧ w ∈ xs := by cases b <;> simp

-- connects: Panini.Certified.Hiatus | Panini.Certified.VedicLoss | readings_iff | The phone at the deletion site also supplies the onset of the next word for Vedic citation matching.
-- connects: Panini.Certified.VowelJunctions | Panini.Certified.Sandhi | readings_iff | A metrical loss exposes a to the actual next vowel for coalescence.
theorem readings_iff (q : Demonstrative) (w : Span) :
    w ∈ readings q ↔ Sentence q w := by
  rw [readings,List.mem_append,given,given,loss_iff,variant,Sentence]
  cases h : q.onset.vowel with
  | false =>
    simp [continueLoss,h,and_assoc,← and_or_left]
  | true =>
    simp only [h,Bool.true_eq_false,false_and,false_or,true_and,and_false,or_false]
    constructor
    · rintro ⟨⟨j,c⟩,m⟩
      rw [continueLoss,if_pos h,List.mem_map] at m
      obtain ⟨s,e,rfl⟩ := m
      exact ⟨j,c,s,(exposed_iff _ _).mp e,by rw [c.2.1]; rfl⟩
    · rintro ⟨j,c,s,e,rfl⟩
      refine ⟨⟨j,c⟩,?_⟩
      rw [continueLoss,if_pos h,List.mem_map]
      exact ⟨s,(exposed_iff _ _).mpr e,by rw [c.2.1]; rfl⟩

def verse : Demonstrative :=
  {lemma := "tad",host := [.p .s,.p .a],onset := .p .e,
   target := VowelJunctions.line.target,kept := VowelJunctions.line.retained,
   lost := VowelJunctions.line.deleted}

def horse : Demonstrative :=
  {lemma := "tyad",host := [.p .s,.p .y,.p .a],onset := .p .v,rest := [.aa,.p .j,.ii],
   register := .vedic, earlier := ["uta"],locus := "RV 4.40.4",witnesses := VedicLoss.verses}

def fall : Demonstrative :=
  {horse with
    earlier := ["yatra"],locus := "Kāśikā 6.1.133 c",
    onset := .p .n,rest := [.p .i,.p .p,.p .a,.p .t,.p .e,.p .t]}

/-- The extra witness is a synthetic competing reading at the same locus. -/
def both : Demonstrative :=
  {fall with witnesses := ⟨fall.locus,reference fall,["yatra"],"sya",["nipatet"]⟩ :: fall.witnesses}

theorem testimony :
    readings horse = [bare horse] ∧ readings fall = [retained fall] ∧
    readings both = [bare both,retained both] ∧
    readings {horse with owner := 2} = [] ∧ readings {fall with earlier := []} = [] ∧
    readings verse = [[basic .s,basic .ai]] ∧ readings {verse with kept := verse.lost} = [] ∧
    readings {verse with onset := .p .d} = [[basic .s,basic .a,basic .d]] ∧
    readings {verse with onset := .p .d,negative := true} = [] := by decide

/-! ## Doubling before ḍāc

The two purported copies are supplied independently. Use the SLP1
reading of 5.4.57 on those unedited units. Preserve the unaffixed
phrase alternative. On the affixed branch study only final -at and
stop before ṭi deletion. Output omits ḍāc itself. -/

structure Imitation where
  first : List Phone
  front : List Phone
  penult : Phone
  last : Phone
  verb : AdverbialChanges.Verb
  kind : AdverbialChanges.Sound
  withIti : Bool := false
  joined : Bool := true

def unit (q : Imitation) := q.front ++ [q.penult,q.last]

def slp (xs : List Phone) := Grammar.Phonemes.slp (xs.map Grammar.Phonemes.from126)

theorem slp_eq (xs ys : List Phone) : slp xs = slp ys ↔ xs = ys := by
  constructor
  · intro h
    have eq := congrArg (List.map Grammar.Phonemes.to126) (Grammar.Phonemes.slp_injective h)
    simpa only [(Grammar.Phonemes.form_roundtrip [] xs).2,
      (Grammar.Phonemes.form_roundtrip [] ys).2] using eq
  · rintro rfl
    rfl

theorem counting (xs : List Phone) :
    (AdverbialChanges.vowels (slp xs)).length = (xs.filter Phone.vowel).length := by
  have d : ((fun c => "aAiIuUfFxXeEoO".toList.contains c) ∘ FriendStem.slp) =
      Phone.vowel := by
    funext x
    cases x with
    | p sym => cases sym <;> decide
    | _ => decide
  have text : (slp xs).toList = xs.map FriendStem.slp := by
    change (xs.map Grammar.Phonemes.from126).map Integration.Strong.slp = _
    rw [List.map_map]
    rfl
  rw [AdverbialChanges.vowels,text,List.filter_map,List.length_map,d]

def showing (q : Imitation) : AdverbialChanges.Frame :=
  {parts := [slp q.first,slp (unit q)],verb := q.verb,sound := q.kind,withIti := q.withIti}

inductive Hearing where
  | phrase
  | attached (word : Span)
  deriving DecidableEq

def intention (q : Imitation) : Hearing → AdverbialChanges.Result
  | .phrase => .phrase
  | .attached _ => AdverbialChanges.attach (showing q) false .dac

def available (q : Imitation) (a : Hearing) :=
  AdverbialChanges.offer false .dac AdverbialChanges.echo ⟨showing q,intention q a⟩

def Pair (q : Imitation) :=
  q.kind = .indistinctEcho ∧ q.withIti = false ∧ AdverbialChanges.Three q.verb ∧
  q.first = unit q

theorem preparation (q : Imitation) (a : Hearing) :
    available q a = true ↔ Pair q ∧ 2 ≤ ((unit q).filter Phone.vowel).length := by
  have allowed : AdverbialChanges.Allows ⟨showing q,intention q a⟩ false .dac := by
    cases a with
    | phrase => exact .inl rfl
    | attached w =>
      refine .inr ⟨_,rfl,?_⟩
      simp [AdverbialChanges.material]
  rw [available,AdverbialChanges.exactEcho.iff_spec,AdverbialChanges.Echoed,
    and_iff_left allowed]
  simp [showing,Pair,counting,slp_eq,and_assoc]
  intro _ _ _
  by_cases e : q.first = unit q
  · simp [e]
  · simp [e,Ne.symm e]

def reduction (q : Imitation) (w : Span) :=
  VowelJunctions.repeatDac
    ⟨.repeatedImitation,q.front.map Letter.ordinary,.ordinary q.penult,.ordinary q.last,
     .dac,q.joined,w⟩

def Cut (q : Imitation) (w : Span) :=
  q.joined = true ∧ q.penult = .p .a ∧ q.last = .p .t ∧
  (∃ x ∈ q.front, x.vowel = true) ∧
  w = (q.first.dropLast ++ unit q).map Letter.ordinary

theorem first_cut (q : Imitation) (w : Span) (h : Pair q) :
    reduction q w = true ↔ Cut q w := by
  have vowel (p : Phone) : Sandhi.Ac (.ordinary p) ↔ p.vowel = true := by
    cases p with
    | p sym => cases sym <;> simp [Sandhi.Ac] <;> decide
    | _ => simp [Sandhi.Ac] <;> decide
  rw [reduction,VowelJunctions.exactRepeatDac.iff_spec]
  simp only [VowelJunctions.RepeatedDac,VowelJunctions.Multivocal,Cut,true_and]
  have inside : (∃ x ∈ q.front.map Letter.ordinary, Sandhi.Ac x) ↔
      ∃ x ∈ q.front, x.vowel = true := by
    constructor
    · rintro ⟨x,m,v⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
      exact ⟨p,hp,(vowel p).mp v⟩
    · rintro ⟨p,m,v⟩
      exact ⟨_,List.mem_map_of_mem m,(vowel p).mpr v⟩
  simp only [inside,h.2.2.2,basic,Letter.ordinary.injEq,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro pen
  apply and_congr_right
  intro last
  simp [unit,pen,last,List.dropLast_append_of_ne_nil,List.append_assoc]

def hear (q : Imitation) (a : Hearing) :=
  available q a && match a with
  | .phrase => true
  | .attached w => reduction q w

def Accepted (q : Imitation) (a : Hearing) :=
  Pair q ∧ match a with
  | .phrase => 2 ≤ ((unit q).filter Phone.vowel).length
  | .attached w => Cut q w

-- connects: Panini.Certified.AdverbialChanges | Panini.Certified.VowelJunctions | hearing_iff | Check the two unedited copies for the suffix before reducing the first copy alone.
theorem hearing_iff (q : Imitation) (a : Hearing) : hear q a = true ↔ Accepted q a := by
  rw [hear.eq_def,Bool.and_eq_true,preparation,Accepted.eq_def]
  cases a with
  | phrase => simp
  | attached w =>
    constructor
    · rintro ⟨⟨p,_⟩,r⟩
      exact ⟨p,(first_cut _ _ p).mp r⟩
    · rintro ⟨p,r⟩
      refine ⟨⟨p,?_⟩,(first_cut _ _ p).mpr r⟩
      obtain ⟨_,a,t,v,_⟩ := r
      have length := List.length_filter_pos_iff.mpr v
      rw [unit,a,t,List.filter_append,List.length_append,
        show ([Phone.p .a,.p .t].filter Phone.vowel).length = 1 from rfl]
      omega

def patat : Imitation :=
  {first := [.p .p,.p .a,.p .«ṭ»,.p .a,.p .t],front := [.p .p,.p .a,.p .«ṭ»],
   penult := .p .a,last := .p .t,verb := .kr,kind := .indistinctEcho}

def reduced : Hearing :=
  .attached ([Sound.p,.a,.«ṭ»,.a,.p,.a,.«ṭ»,.a,.t].map basic)

theorem echo_cases :
    hear patat .phrase = true ∧ hear patat reduced = true ∧
    hear patat (.attached ((patat.first ++ patat.first).map Letter.ordinary)) = false ∧
    hear {patat with first := patat.first.dropLast} reduced = false ∧
    hear {patat with withIti := true} reduced = false ∧
    hear {patat with verb := .other} reduced = false ∧
    hear {patat with joined := false} .phrase = true ∧
    hear {patat with joined := false} reduced = false := by decide

end Panini.Whole.JunctionScope
