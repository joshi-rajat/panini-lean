import Panini.Certified.InitialGrade
import Panini.Certified.VerbAlternation
import Panini.Certified.Sandhi
import Panini.Certified.AgreementEndings
import Panini.Certified.Declension
import Panini.Certified.VowelStrength

/-!
# Recover the boundary before deciding which vowel survives

Use the lexical analyses, markers and SLP1 of Certified.VrddhiBases,
Certified.VerbAlternation and Certified.InitialGrade. Each operation
reports a local stem or boundary, assuming a licensed morphological
analysis and no competing rules outside the stated family. No pitch,
tripādī or complete verbal paradigm. The effective affix and the lexical
root persist independently of the current sounds.

* Kāśikā on the different grade sites before ñit and ṇit
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
* The han replacement and the protection of jan and independent vadh
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
* The two current vowels of lī and the optional consonants
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.39.htm
* The effective ṇi-caṅ sequence, the copy of pā and the Vedic ṛ
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/
-/

namespace Panini.Whole.GradeBoundaries

open Certified VrddhiBases

/-! At a short penultimate a we take the marked kṛt, ṇi, ciṇ and
ṇal analyses, or another verbal suffix. Keep the two exclusions of
han separate from the ciṇ or marked kṛt test of 35. This window
ends before any independent h change. Exclude the high m veto. -/

structure ShortA where
  key : String
  left : Text
  final : Char
  a : Affix

def markers (a : Affix) : List VerbAlternation.Mark :=
  (if a.marks.contains 'Y' then [.ny] else []) ++
  (if a.marks.contains 'R' then [.nn] else [])

def lengthen (x : ShortA) :=
  VerbAlternation.penultRun
    {left := x.left, trial := 'a', right := [x.final],
     a := {cls := .ardha,text := [],marks := markers x.a},
     out := x.left ++ ['A',x.final]}

def inhibit (x : ShortA) :=
  janVadhRun
    {key := x.key,stem := x.left ++ ['a'],final := x.final,
     affix := x.a,out := x.left ++ ['a',x.final]}

def beforeFinal (x : ShortA) :=
  x.left ++ [if lengthen x && !inhibit x then 'A' else 'a']

def consonant (x : ShortA) (s : Text) :=
  hanRun {key := x.key,stem := s,final := x.final,affix := x.a,out := s ++ ['t']}

def root (x : ShortA) :=
  let s := beforeFinal x
  s ++ [if consonant x s then 't' else x.final]

def Small (x : ShortA) :=
  CinKrt x.a ∧ (x.key = "jan" ∨ x.key = "vaD")

def ChangeN (x : ShortA) :=
  x.key = "han" ∧ x.final = 'n' ∧ Ny x.a ∧
  (x.a.kind = .krt ∨ x.a.kind = .nic ∨ x.a.kind = .otherVerbal)

theorem lengthen_iff (x : ShortA) : lengthen x = true ↔ Ny x.a := by
  by_cases y : 'Y' ∈ x.a.marks <;> by_cases n : 'R' ∈ x.a.marks <;>
    simp [lengthen,VerbAlternation.exactPenult.iff_spec,VerbAlternation.Penult,
      VerbAlternation.Marked,markers,Ny,y,n]

theorem inhibit_iff (x : ShortA) : inhibit x = true ↔ Small x := by
  simp [inhibit,exactJanVadh.iff_spec,JanVadh,ShortSite,Effect,Small]

theorem consonant_iff (x : ShortA) (s : Text) :
    consonant x s = true ↔ ChangeN x := by
  simp [consonant,exactHan.iff_spec,Han,Effect,ChangeN]

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.VrddhiBases | root_iff | The marked suffix can trigger a vowel change even where it cannot replace the nasal.
theorem root_iff (x : ShortA) (w : Text) :
    root x = w ↔ ∃ v c, w = x.left ++ [v,c] ∧
      ((Ny x.a ∧ ¬Small x ∧ v = 'A') ∨ ((¬Ny x.a ∨ Small x) ∧ v = 'a')) ∧
      ((ChangeN x ∧ c = 't') ∨ (¬ChangeN x ∧ c = x.final)) := by
  simp only [root,← consonant_iff x (beforeFinal x),← lengthen_iff,← inhibit_iff]
  cases e : consonant x (beforeFinal x) <;> cases l : lengthen x <;>
    cases i : inhibit x <;> simp [beforeFinal,l,i,eq_comm (a := w)]

private def agent : Affix := ⟨.krt,['R','l'],"Rvul"⟩
private def passive : Affix := ⟨.cin,['R'],"ciR"⟩
private def causative : Affix := ⟨.nic,['R','c'],"Ric"⟩

example : root ⟨"han",['h'],'n',agent⟩ = "hAt".toList ∧
    root ⟨"han",['h'],'n',passive⟩ = "hAn".toList ∧
    root ⟨"jan",['j'],'n',passive⟩ = "jan".toList ∧
    root ⟨"vaD",['v'],'D',agent⟩ = "vaD".toList ∧
    root ⟨"jan",['j'],'n',causative⟩ = "jAn".toList := by decide

/-! At lī an added n removes the final-vowel site. The unaugmented
branch still presents ī to ṇic. At lā an optional l competes with
puk on the same original ā. Stop before any further vowel contact. -/

structure MeltSite where
  key : String
  stem : Text
  final : Char
  sense : VrddhiBases.Use

def editSite (x : MeltSite) (cs : Text) : Verb :=
  {key := x.key,stem := x.stem,final := x.final,affix := causative,
   out := x.stem ++ x.final :: cs,sense := x.sense}

def additions (x : MeltSite) := ([[],['n'],['l'],['p']] : List Text).filter fun cs =>
  meltRun (editSite x cs) && (cs != ['p'] || pukRun (editSite x cs))

def Addition (x : MeltSite) (cs : Text) :=
  x.sense = .meltFat ∧
    ((x.key = "lI" ∧ x.final = 'I' ∧ (cs = [] ∨ cs = ['n'])) ∨
      ((x.key = "lI" ∨ x.key = "lA") ∧ x.final = 'A' ∧ (cs = ['l'] ∨ cs = ['p'])))

theorem additions_iff (x : MeltSite) (cs : Text) :
    cs ∈ additions x ↔ Addition x cs := by
  have m : meltRun (editSite x cs) = true ↔ Addition x cs := by
    simp [exactMelt.iff_spec,Melt,Effect,editSite,causative,Addition,
      ← List.append_assoc,or_comm]
  rw [additions,List.mem_filter,Bool.and_eq_true,m]
  constructor
  · exact fun g => g.2.1
  · intro g
    refine ⟨?_,g,?_⟩
    · rcases g.2 with ⟨_,_,rfl|rfl⟩|⟨_,_,rfl|rfl⟩ <;> simp
    · by_cases p : cs = ['p']
      · have f : x.final = 'A' := by
          rcases g.2 with ⟨_,_,e⟩|⟨_,e,_⟩
          · simp [p] at e
          · exact e
        simp [p,exactPuk.iff_spec,Puk,editSite,causative,Effect,f]
      · simp [p]

def finishMelt (x : MeltSite) (cs : Text) :=
  let raised := x.stem ++ ['E']
  let q : VerbAlternation.Site :=
    {left := x.stem,trial := x.final,right := cs,out := raised,
     a := {cls := .ardha, text := ['i'],marks := markers causative}}
  if VerbAlternation.lastRun q then raised else (editSite x cs).out

def meltBase (x : MeltSite) := (additions x).map (finishMelt x)

-- connects: Panini.Certified.VrddhiBases | Panini.Certified.VerbAlternation | melt_iff | Grade only the exposed vowel left by the actual augmentation choice before ṇi.
theorem melt_iff (x : MeltSite) (w : Text) :
    w ∈ meltBase x ↔ x.sense = .meltFat ∧
      ((x.key = "lI" ∧ x.final = 'I' ∧
         (w = x.stem ++ ['E'] ∨ w = x.stem ++ ['I','n'])) ∨
       ((x.key = "lI" ∨ x.key = "lA") ∧ x.final = 'A' ∧
         (w = x.stem ++ ['A','l'] ∨ w = x.stem ++ ['A','p']))) := by
  have closed (cs : Text) (h : cs ≠ []) : finishMelt x cs = x.stem ++ x.final :: cs := by
    unfold finishMelt
    dsimp only
    rw [if_neg]
    · rfl
    · rw [VerbAlternation.exactLast.iff_spec]
      exact fun p => h p.2.1
  have exposed (e : x.final = 'I') : finishMelt x [] = x.stem ++ ['E'] := by
    unfold finishMelt
    dsimp only
    rw [if_pos]
    rw [VerbAlternation.exactLast.iff_spec]
    refine ⟨.inr (by exact List.mem_cons_self),rfl,['E'],?_,by simp⟩
    rw [e]
    unfold VerbAlternation.Raised
    simp
  simp only [meltBase,List.mem_map,additions_iff]
  constructor
  · rintro ⟨cs,⟨g,⟨k,f,rfl|rfl⟩|⟨k,f,rfl|rfl⟩⟩,rfl⟩
    · exact ⟨g,.inl ⟨k,f,.inl (exposed f)⟩⟩
    · exact ⟨g,.inl ⟨k,f,.inr (by rw [closed _ (by decide),f])⟩⟩
    · exact ⟨g,.inr ⟨k,f,.inl (by rw [closed _ (by decide),f])⟩⟩
    · exact ⟨g,.inr ⟨k,f,.inr (by rw [closed _ (by decide),f])⟩⟩
  · rintro ⟨g,⟨k,f,rfl|rfl⟩|⟨k,f,rfl|rfl⟩⟩
    · exact ⟨[],⟨g,.inl ⟨k,f,.inl rfl⟩⟩,exposed f⟩
    · exact ⟨['n'],⟨g,.inl ⟨k,f,.inr rfl⟩⟩,by rw [closed _ (by decide),f]⟩
    · exact ⟨['l'],⟨g,.inr ⟨k,f,.inl rfl⟩⟩,by rw [closed _ (by decide),f]⟩
    · exact ⟨['p'],⟨g,.inr ⟨k,f,.inr rfl⟩⟩,by rw [closed _ (by decide),f]⟩

example : meltBase ⟨"lI",['l'],'I',.meltFat⟩ = ["lE".toList,"lIn".toList] ∧
    meltBase ⟨"lI",['l'],'A',.meltFat⟩ = ["lAl".toList,"lAp".toList] ∧
    meltBase ⟨"lA",['l'],'I',.meltFat⟩ = [] ∧
    meltBase ⟨"lA",['l'],'A',.other⟩ = [] := by decide

/-! ## Before ṇi and caṅ

For the ordinary window of 1–3, take the aṅga after independent ṇi
operations. 2 protects even when an entire group containing an ak
sound was lost. The optional reading of 3 concerns the seven
unprotected lexical roots. A protected analysis retains the source.
The next windows instead take the ā roots before augmentation, or a
liquid before its ordinary rival. These are different input stages. -/

open InitialGrade (Aorist AtCang Stem Origin Morph spell source brief Reduced)

def short (x : Aorist) := spell x.stem [brief x.stem.v]

def ordinary (x : Aorist) :=
  let keep := source x.stem
  if InitialGrade.protection ⟨x,keep⟩ then [keep]
  else if InitialGrade.shorten ⟨x,short x⟩ then
    short x :: (if InitialGrade.shine ⟨x,keep⟩ then [keep] else [])
  else []

def Protected (x : Aorist) :=
  (∃ v ∈ x.lost, v ∈ "aAiIuUfFx".toList) ∨ x.entry = .root "SAsu" ∨ 'f' ∈ x.markers

def Shining (x : Aorist) :=
  x.entry = .root "BrAj" ∨ x.entry = .root "BAs" ∨
  x.entry = .root "BAz" ∨ x.entry = .root "dIp" ∨ x.entry = .root "jIv" ∨
  x.entry = .root "mIl" ∨ x.entry = .root "pIq"

theorem ordinary_iff (x : Aorist) (w : Text) :
    w ∈ ordinary x ↔ AtCang x ∧
      ((¬Protected x ∧ Reduced x.stem w) ∨
       ((Protected x ∨ Shining x) ∧ w = source x.stem)) := by
  have a : InitialGrade.shorten ⟨x,short x⟩ = true ↔ AtCang x := by
    simp [InitialGrade.exactShorten.iff_spec,InitialGrade.Shorten,
      ← InitialGrade.reduced_iff,short]
  have b : InitialGrade.protection ⟨x,source x.stem⟩ = true ↔ AtCang x ∧ Protected x := by
    simp [InitialGrade.exactProtection.iff_spec,InitialGrade.Protection,Protected]
  have c : InitialGrade.shine ⟨x,source x.stem⟩ = true ↔ AtCang x ∧ Shining x := by
    simp [InitialGrade.exactShine.iff_spec,InitialGrade.Shine,Shining]
  unfold short at a
  by_cases e : AtCang x <;> by_cases p : Protected x <;> by_cases s : Shining x <;>
    simp [ordinary,a,b,c,e,p,s,short,← InitialGrade.reduced_iff]

example : ordinary InitialGrade.lamp = ["dip".toList,"dIp".toList] ∧
    ordinary InitialGrade.garland = ["mAl".toList] ∧
    ordinary {InitialGrade.garland with lost := ['n']} = ["mal".toList] ∧
    ordinary {InitialGrade.lamp with chain := [.ni]} = [] := by decide

/-- Ordinary ṇi substitutions may already have been selected at the
pre-grade stage. Preserve the supplied rival only outside chandas. -/
def liquid (x : Aorist) (r : InitialGrade.Rival) :=
  let f := spell x.stem ['f']
  let g := spell x.stem (InitialGrade.rivalText r)
  [f,g].filter fun t =>
    InitialGrade.rChoice (r,⟨x,t⟩) &&
    (!InitialGrade.rVedic ⟨x,f⟩ || InitialGrade.rVedic ⟨x,t⟩)

theorem liquid_iff (x : Aorist) (r : InitialGrade.Rival) (w : Text) :
    w ∈ liquid x r ↔ AtCang x ∧ (x.stem.v = .r ∨ x.stem.v = .rr) ∧
      (w = x.stem.left ++ 'f' :: x.stem.right ∨
        (x.vedic = false ∧ InitialGrade.RivalGrade r ⟨x,w⟩)) := by
  simp only [liquid,List.mem_filter,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,InitialGrade.exactRChoice.iff_spec,
    InitialGrade.RChoice,InitialGrade.exactRVedic.iff_spec,InitialGrade.RVedic,
    InitialGrade.Liquid,← InitialGrade.rival_iff]
  by_cases t : AtCang x <;> by_cases u : x.stem.v = .r ∨ x.stem.v = .rr <;>
    by_cases e : w = x.stem.left ++ 'f' :: x.stem.right <;> cases v : x.vedic <;>
    simp [spell,t,u,e]

example : liquid InitialGrade.turn .guna = ["vft".toList,"vart".toList] ∧
    liquid InitialGrade.grow .guna = ["vfD".toList] ∧
    liquid InitialGrade.lamp .guna = [] := by decide

/-- Ā-final primary roots in 4–6. The drinking root changes the copy
and the base jointly. For sthā and ghrā report just the post-augment
base, before the normal copy stage. -/
structure LongRoot where
  key : String
  left : Text
  chain : List Morph
  copy : Stem

def augment (x : LongRoot) (c : Char) : Verb :=
  {key := x.key,stem := x.left,final := 'A',affix := causative,out := x.left ++ ['A',c]}

def candidates (x : LongRoot) :=
  if yukRun (augment x 'y') then ['y']
  else if pukRun (augment x 'p') then ['p'] else []

def niCan (x : LongRoot) := ∃ t, x.chain = .ni :: .cang :: t

def context (x : LongRoot) (c : Char) : Aorist :=
  {entry := .root x.key,stem := ⟨x.left,.aa,[c]⟩,chain := x.chain}

def transform (x : LongRoot) (c : Char) : List (Bool × Text) :=
  let a := context x c
  let joint := spell x.copy ['I'] ++ spell a.stem []
  let high := spell a.stem ['i']
  let low := short a
  (if InitialGrade.drink ⟨a,x.copy,joint⟩ then [(true,joint)] else []) ++
  (if InitialGrade.stand ⟨a,high⟩ || InitialGrade.smell ⟨a,high⟩
    then [(false,high)] else []) ++
  (if InitialGrade.shorten ⟨a,low⟩ && InitialGrade.smell ⟨a,low⟩
    then [(false,low)] else [])

def specialCan (x : LongRoot) := (candidates x).flatMap (transform x)

theorem transform_iff (x : LongRoot) (c : Char) (b : Bool) (w : Text) :
    (b,w) ∈ transform x c ↔ niCan x ∧
      ((x.key = "pA.drink" ∧ b = true ∧
        w = x.copy.left ++ 'I' :: (x.copy.right ++ x.left ++ [c])) ∨
       ((x.key = "sTA" ∨ x.key = "GrA") ∧ b = false ∧ w = x.left ++ ['i',c]) ∨
       (x.key = "GrA" ∧ b = false ∧ w = x.left ++ ['a',c])) := by
  have atc : AtCang (context x c) ↔ niCan x := by simp [context,AtCang,niCan]
  simp only [transform,List.mem_append,List.mem_ite_nil_right,Bool.or_eq_true,Bool.and_eq_true,
    InitialGrade.exactDrink.iff_spec,InitialGrade.exactStand.iff_spec,
    InitialGrade.exactSmell.iff_spec,InitialGrade.exactShorten.iff_spec,
    InitialGrade.Drink,InitialGrade.Stand,InitialGrade.Smell,InitialGrade.Shorten,atc,
    ← InitialGrade.reduced_iff]
  simp [context,spell,short,brief,List.append_assoc,List.mem_ite_nil_right,
    and_assoc,or_assoc,← and_or_left]

private theorem augment_iff (x : LongRoot) (c : Char) :
    c ∈ candidates x ↔
      (if x.key = "So" ∨ x.key = "Co" ∨ x.key = "so" ∨ x.key = "hve" ∨
          x.key = "vye" ∨ x.key = "ve" ∨ x.key = "pA.drink" ∨ x.key = "pE.dry"
       then c = 'y' else c = 'p') := by
  simp only [candidates,exactYuk.iff_spec,exactPuk.iff_spec,Yuk,Puk,augment,causative,Effect]
  simp
  split <;> simp_all

-- connects: Panini.Certified.VrddhiBases | Panini.Certified.InitialGrade | specialCan_iff | A newly added consonant makes ā penultimate and remains audible on all the special caṅ branches.
theorem specialCan_iff (x : LongRoot) (b : Bool) (w : Text) :
    (b,w) ∈ specialCan x ↔ niCan x ∧
      ((x.key = "pA.drink" ∧ b = true ∧
        w = x.copy.left ++ 'I' :: (x.copy.right ++ x.left ++ ['y'])) ∨
       ((x.key = "sTA" ∨ x.key = "GrA") ∧ b = false ∧ w = x.left ++ ['i','p']) ∨
       (x.key = "GrA" ∧ b = false ∧ w = x.left ++ ['a','p'])) := by
  simp only [specialCan,List.mem_flatMap,transform_iff,augment_iff]
  by_cases d : x.key = "pA.drink"
  · simp [d]
  by_cases s : x.key = "sTA"
  · simp [s]
  by_cases g : x.key = "GrA"
  · simp [g]
  simp [d,s,g]

example : specialCan ⟨"pA.drink",['p'],[.ni,.cang],⟨['p'],.aa,[]⟩⟩ =
      [(true,"pIpy".toList)] ∧
    specialCan ⟨"sTA",['s','T'],[.ni,.cang],⟨[],.a,[]⟩⟩ = [(false,"sTip".toList)] ∧
    specialCan ⟨"GrA",['G','r'],[.ni,.cang],⟨[],.a,[]⟩⟩ =
      [(false,"Grip".toList),(false,"Grap".toList)] ∧
    specialCan ⟨"pA.guard",['p'],[.ni,.cang],⟨['p'],.aa,[]⟩⟩ = [] := by decide

/-! ## A surviving i or u against a following vowel

Use one contact calculation for digi before the e of eś and for
ordinary short i/u stems before unreplaced jas. In the latter case
the optional Vedic suspension of guṇa changes the input to junction.
Stop with the s of jas still present. Assume no separate treatment
of hiatus, no neuter śi, no sarvanāman substitution and no special
stem operation. Compare Kāśikā on 3.4.81 and 6.1.77–78, and Nyāsa
on 7.3.109 for the Vedic reading.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.109.htm
-/

inductive EndVowel where
  | i | u
  deriving DecidableEq

open Sandhi (basic)

def weak : EndVowel → Sound
  | .i => .i | .u => .u
def strong : EndVowel → Sound
  | .i => .e | .u => .o
def glide : EndVowel → Sound
  | .i => .y | .u => .v
def link : EndVowel → Char
  | .i => 'y' | .u => 'v'

def junction (v : EndVowel) (g : Bool) (following : Sound) : Option Text :=
  let s := basic (glide v)
  if g then
    if Sandhi.beforeVowel Sandhi.ec
        ⟨basic (strong v),basic following,true,[basic .a,s,basic following]⟩ then some ['a',link v] else none
  else if Sandhi.beforeVowel Sandhi.yan
      ⟨basic (weak v),basic following,true,[s,basic following]⟩ then some [link v] else none

theorem junction_eq (v : EndVowel) (g : Bool) {following : Sound} (h : following = .a ∨ following = .e) :
    junction v g following = some (if g then ['a',link v] else [link v]) := by
  have ac : Sandhi.Ac (basic following) := by
    rcases h with rfl|rfl
    · exact .inl (by decide)
    · exact .inr (.inl (by decide))
  cases g
  · simp only [junction,Bool.false_eq_true,if_false]
    rw [if_pos]
    rw [Sandhi.exactGlide.iff_spec]
    exact ⟨rfl,ac,weak v,[basic (glide v)],rfl,by cases v <;> decide,rfl⟩
  · simp only [junction,if_true]
    rw [if_pos]
    rw [Sandhi.exactExpansion.iff_spec]
    exact ⟨rfl,ac,strong v,[basic .a,basic (glide v)],rfl,by cases v <;> decide,rfl⟩

def eEnding (c : AgreementEndings.Cell) :=
  AgreementEndings.middleRun .perfect ⟨c,"eś"⟩

def deGuard (x : InitialGrade.Perfect) (c : AgreementEndings.Cell) : Option Text :=
  let q : InitialGrade.Question := ⟨x,⟨"digi".toList,true⟩⟩
  if eEnding c && InitialGrade.protect q && q.proposed.suppressCopy &&
      q.proposed.base.getLast? == some 'i' then
    (junction .i false .e).map fun w => q.proposed.base.dropLast ++ w ++ ['e']
  else none

-- connects: Panini.Certified.AgreementEndings | Panini.Certified.InitialGrade | digye_iff | The directly adjacent perfect must also provide the middle singular ending for this contact.
theorem digye_iff (x : InitialGrade.Perfect) (c : AgreementEndings.Cell) (w : Text) :
    deGuard x c = some w ↔
      c = ⟨.lit,.atma,.prathama,.sg⟩ ∧ x.entry = .root "deN.guard" ∧
      x.next = .lit ∧ w = "digye".toList := by
  have e : eEnding c = true ↔ c = ⟨.lit,.atma,.prathama,.sg⟩ := by
    rw [eEnding,AgreementEndings.exactPerfectMiddle.iff_spec]
    rcases c with ⟨m,p,n,k⟩
    simp [AgreementEndings.middleSpec,AgreementEndings.Tit,and_assoc,and_left_comm,and_comm]
    intro _ _ _ e
    exact .inr (.inl e)
  have j := junction_eq .i false (following := .e) (.inr rfl)
  simp only [deGuard,Bool.and_eq_true,e,InitialGrade.exactProtect.iff_spec,
    InitialGrade.Protect,InitialGrade.Returned,j]
  simp [link,and_assoc,eq_comm (a := w)]

def jas (v : EndVowel) (vedic g : Bool) :=
  VowelStrength.jasGrade
    {last := if v == .i then .i else .u,ending := .pl .jas,right := [.a,.s],
     vedic := vedic,proposed := if g then
       VowelStrength.change (if v == .i then .e else .o) else VowelStrength.pass}

def plural (s : Text) (v : EndVowel) (vedic : Bool) :=
  ([true,false].filter (jas v vedic)).filterMap fun g =>
    (junction v g .a).map fun t => s ++ t ++ ['a','s']

-- connects: Panini.Certified.VowelStrength | Panini.Certified.Sandhi | plural_iff | Guṇa feeds ay or av, while the optional ungraded branch has y or v directly before as.
theorem plural_iff (s : Text) (v : EndVowel) (vedic : Bool) (w : Text) :
    w ∈ plural s v vedic ↔
      w = s ++ ['a',link v,'a','s'] ∨ vedic = true ∧ w = s ++ [link v,'a','s'] := by
  have e (g : Bool) : jas v vedic g = true ↔ g = true ∨ vedic = true := by
    rw [jas,VowelStrength.exactJas.iff_spec]
    cases v <;> cases g <;> simp [VowelStrength.jasSpec,VowelStrength.Graded,
      VowelStrength.Grade,VowelStrength.Optionally,VowelStrength.change,VowelStrength.pass]
  simp only [plural,List.mem_filterMap,List.mem_filter,e,junction_eq v _ (following := .a) (.inl rfl)]
  simp [Bool.exists_bool,or_comm,eq_comm (a := w)]

example : deGuard InitialGrade.guardian ⟨.lit,.atma,.prathama,.sg⟩ = some "digye".toList ∧
    deGuard InitialGrade.guardian ⟨.lit,.atma,.prathama,.pl⟩ = none ∧
    plural "agn".toList .i false = ["agnayas".toList] ∧
    plural "gur".toList .u true = ["guravas".toList,"gurvas".toList] := by decide

/-! ## Nominal k and pronominal su

First take the audible exponent ka on a nominal ending in ā. It is
essential to distinguish kap from another ka, then āp from lexical
ā. This is the operation on the final constituent before compounding.
At the separate 7.3.44 boundary we assume an actual short a in
contact with affixal k followed by āp, outside 46–49. A principal
tad can already present s. The pronoun identity survives.

For idam start at nominative singular, before application of neuter
luk. Keep the outer material separate from the initial replacement.
Stop at the stem before loss of residual s. Compare the distinct
oblique scope of Whole.DeicticStem and the diminutives in Whole.EarlyAp.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.45.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
-/

def kaSite (s : Text) (o : Option String) (k : InitialGrade.KaKind)
    (c : Char) : InitialGrade.Nominal :=
  let orig := match o with
    | some p => InitialGrade.Formation.ap p
    | none => .other (.nominal (String.mk (s ++ ['A'])))
  ⟨⟨s,.aa,[]⟩,orig,k,['k','a'],s ++ [c]⟩

def beforeKa (s : Text) (o : Option String) (k : InitialGrade.KaKind) :=
  let low := kaSite s o k 'a'
  let high := kaSite s o k 'A'
  let held := InitialGrade.kap high
  (if held then [high.out ++ high.exponent] else []) ++
  (if InitialGrade.ka low && (!held || InitialGrade.apChoice low)
    then [low.out ++ low.exponent] else [])

theorem beforeKa_iff (s : Text) (o : Option String) (k : InitialGrade.KaKind) (w : Text) :
    w ∈ beforeKa s o k ↔
      (k = .kap ∧ w = s ++ ['A','k','a']) ∨
      ((k ≠ .kap ∨ (∃ a, o = some a)) ∧ w = s ++ ['a','k','a']) := by
  simp only [beforeKa,List.mem_append,List.mem_ite_nil_right,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,InitialGrade.exactKa.iff_spec,
    InitialGrade.exactKap.iff_spec,InitialGrade.exactApChoice.iff_spec,
    InitialGrade.Ka,InitialGrade.Kap,InitialGrade.ApChoice,← InitialGrade.reduced_iff]
  cases o <;> cases k <;> simp [kaSite,InitialGrade.AnFinal,source,spell,brief,sound]

example : beforeKa "Kawv".toList (some "wAp") .kap =
      ["KawvAka".toList,"Kawvaka".toList] ∧
    beforeKa "Kawv".toList (some "wAp") (.other "ka") = ["Kawvaka".toList] ∧
    beforeKa "Kawv".toList none .kap = ["KawvAka".toList] := by decide

structure FeminineSite where
  key : String
  onset : Char
  inf : VerbAlternation.Inflection
  earlier : Text := []

def dentalSite (x : FeminineSite) : VerbAlternation.Dental :=
  ⟨x.key,.principal,x.inf,[],x.onset,['a','k','A'],x.earlier ++ ['s','a','k','A'],x.earlier⟩

def front (x : FeminineSite) :=
  if VerbAlternation.dentalRun (dentalSite x) then (dentalSite x).out.take (x.earlier.length + 1)
  else x.earlier ++ [x.onset]

def trial (x : FeminineSite) (c : Char) : Feminine :=
  {left := front x,vowel := 'a',next := 'k',position := .affix,following := .ap,
   lemma := x.key,out := front x ++ [c,'k','A']}

def preK (x : FeminineSite) :=
  if pronounsRun (trial x 'a') then (trial x 'a').out
  else if apRun (trial x 'i') then (trial x 'i').out
  else front x ++ ['a','k','A']

def Dental (x : FeminineSite) :=
  x.inf = VerbAlternation.first ∧
  (x.key = "tyad" ∨ x.key = "tad" ∨ x.key = "yad" ∨ x.key = "etad" ∨
   x.key = "idam" ∨ x.key = "adas" ∨ x.key = "dvi") ∧
  (x.onset = 't' ∨ x.onset = 'd')

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.VrddhiBases | preK_iff | The current dental and the lexical source condition different parts of the same feminine.
theorem preK_iff (x : FeminineSite) (w : Text) :
    preK x = w ↔ ∃ c v, w = x.earlier ++ [c,v,'k','A'] ∧
      ((Dental x ∧ c = 's') ∨ (¬Dental x ∧ c = x.onset)) ∧
      (((x.key = "yad" ∨ x.key = "tad") ∧ v = 'a') ∨
       (x.key ≠ "yad" ∧ x.key ≠ "tad" ∧ v = 'i')) := by
  have d : VerbAlternation.dentalRun (dentalSite x) = true ↔ Dental x := by
    simp [VerbAlternation.exactDental.iff_spec,VerbAlternation.DentalS,dentalSite,Dental]
  have p : pronounsRun (trial x 'a') = true ↔ x.key = "yad" ∨ x.key = "tad" := by
    simp [exactPronouns.iff_spec,Pronouns,Spells,Contact,trial]
  have a : apRun (trial x 'i') = true := (exactAp.iff_spec _).mpr
    ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  have f : (dentalSite x).out.take (x.earlier.length + 1) = x.earlier ++ ['s'] := by
    simp [dentalSite,List.take_append]
  rw [preK,if_pos a]
  simp only [p]
  by_cases t : Dental x <;> by_cases y : x.key = "yad" <;> by_cases z : x.key = "tad" <;>
    simp [p,y,z,trial,front,d,t,f,eq_comm (a := w)]

example : preK ⟨"tad",'t',VerbAlternation.first,[]⟩ = "sakA".toList ∧
    preK ⟨"tad",'t',.otherVibhakti,[]⟩ = "takA".toList ∧
    preK ⟨"yad",'y',VerbAlternation.first,[]⟩ = "yakA".toList ∧
    preK ⟨"other",'t',VerbAlternation.first,[]⟩ = "tikA".toList := by decide

open Batch.B170 (Gender)

def gender : Gender → Declension.Gender
  | .masc => .masculine | .fem => .feminine | .neut => .neuter

def original (k : Bool) := if k then "idakam".toList else "idam".toList

def lostSu (g : Gender) (k : Bool) :=
  Declension.singularRun .elision
    ⟨⟨original k,.lexical "idam",gender g,.ordinary⟩,.nom,.sg,.luk⟩

theorem lostSu_iff (g : Gender) (k : Bool) : lostSu g k = true ↔ g = .neut := by
  rw [lostSu,Declension.neuterLuk.iff_spec]
  cases g <;> cases k <;>
    simp [Declension.singularSpec,Declension.Slot,Declension.condition,
      Declension.shortA,← List.getLast?_eq_some_iff,original,gender]

def idam (g : Gender) (k : Bool) (u : Text) : Option Text :=
  let keep : VerbAlternation.Retain := ⟨"idam",VerbAlternation.first,k,original k,[]⟩
  let q := fun c => ({
    key := keep.key,inf := keep.inf,word := keep.out,sex := g,earlier := u,
    out := u ++ [c,'y'] ++ keep.out.drop 2} : VerbAlternation.Proximal)
  if lostSu g k then some (u ++ original k)
  else if VerbAlternation.retainRun keep then
    if VerbAlternation.femRun (q 'i') then some (q 'i').out
    else if VerbAlternation.mascRun (q 'a') then some (q 'a').out
    else none
  else none

def pronoun (g : Gender) (k : Bool) :=
  (match g with
    | .masc => ['a','y']
    | .fem => ['i','y']
    | .neut => ['i','d']) ++
  (if k then ['a','k','a','m'] else ['a','m'])

-- connects: Panini.Certified.Declension | Panini.Certified.VerbAlternation | idam_iff | Only an effective su triggers the retaining operation and then one of the two replacements of id.
theorem idam_iff (g : Gender) (k : Bool) (u w : Text) :
    idam g k u = some w ↔ w = u ++ pronoun g k := by
  simp only [idam,lostSu_iff,VerbAlternation.exactRetain.iff_spec,
    VerbAlternation.exactFem.iff_spec,VerbAlternation.exactMasc.iff_spec,
    VerbAlternation.RetainM,VerbAlternation.Fem,VerbAlternation.Masc,VerbAlternation.Changes]
  cases g <;> cases k <;> simp [original,pronoun,String.toList,eq_comm (a := w),
    VerbAlternation.exactRetain.iff_spec,VerbAlternation.exactFem.iff_spec,
    VerbAlternation.exactMasc.iff_spec,VerbAlternation.RetainM,VerbAlternation.Fem,
    VerbAlternation.Masc,VerbAlternation.Changes]

example : idam .masc false [] = some "ayam".toList ∧
    idam .fem false [] = some "iyam".toList ∧
    idam .neut false [] = some "idam".toList ∧
    idam .fem true [] = some "iyakam".toList := by decide


/-! ## The changed onset of a sārvadhātuka

Compare Certified.VerbAlternation.insertedBlocks and Kāśikā on
7.3.87–95 and 100. At stu the ī option can remove the consonant
needed for au, yet guṇa is still available. At an abhyasta a vowel
onset can instead veto the light-penult operation. Input focuses the
relevant final or penultimate sound in the actual aṅga, with no puk,
ūrṇu, rudādi, as/sic, or other independent competitor. Report both
members before junction, including the separate internal i of tṛṇah.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.95.htm
-/
namespace Live
open VerbAlternation hiding Text

structure Edge where
  left : Text
  nucleus : Char
  right : Text
  suffix : Suffix
  abhyasta : Bool := false
  luk : Bool := false
  intensive : Bool := false
  snam : Bool := false
  vedic : Bool := false

def host (x : Edge) := x.left ++ x.nucleus :: x.right

def site (x : Edge) (s t : Text) : Boundary :=
  {word := String.mk (host x),a := {x.suffix with text := s},out := t,
   repeated := x.abhyasta,vikLuk := x.luk,yanLuk := x.intensive,snam := x.snam,vedic := x.vedic}

def grants (x : Edge) :=
  let s := x.suffix.text
  [s,'I' :: s,'a' :: s].filter fun t =>
    let q := site x s t
    speechRun q || intensiveRun q || fiveRun q || eatRun q

def Grant (x : Edge) (t : Text) :=
  let a := x.suffix
  let w := String.mk (host x)
  (Strong a ∧ w = "brU" ∧ t = 'I' :: a.text) ∨
  (Strong a ∧ x.intensive = true ∧ (t = 'I' :: a.text ∨ t = a.text)) ∨
  (Hal a ∧ ((w = "tu" ∨ w = "ru" ∨ w = "stu") ∨
    (x.vedic = true ∧ x.luk = true ∧ (w = "Sam" ∨ w = "am"))) ∧
      (t = 'I' :: a.text ∨ t = a.text)) ∨
  (Single a ∧ w = "ad" ∧ t = 'a' :: a.text)

theorem grants_iff (x : Edge) (t : Text) : t ∈ grants x ↔ Grant x t := by
  simp only [grants,List.mem_filter,Bool.or_eq_true,exactSpeech.iff_spec,
    exactIntensive.iff_spec,exactFive.iff_spec,exactEat.iff_spec,Speech,Intensive,Five,
    Eat,EitherI,Adds,site,Grant,or_assoc]
  refine and_iff_right_of_imp ?_
  rintro (⟨_,_,e⟩|⟨_,_,e|e⟩|⟨_,_,e|e⟩|⟨_,_,e⟩) <;> simp [e]

def options (x : Edge) :=
  if (grants x).isEmpty then [x.suffix.text] else grants x

def Ending (x : Edge) (t : Text) :=
  Grant x t ∨ ((¬∃ a, Grant x a) ∧ t = x.suffix.text)

theorem options_iff (x : Edge) (t : Text) : t ∈ options x ↔ Ending x t := by
  simp only [options,Ending,← grants_iff]
  cases grants x <;> simp

def trial (x : Edge) (s t : Text) : Site :=
  {left := x.left,trial := x.nucleus,right := x.right,a := {x.suffix with text := s},
   out := t,abhyasta := x.abhyasta}

def grade (x : Edge) := x.left ++ Batch.B175.guna x.nucleus ++ x.right

def base (x : Edge) (s : Text) :=
  let v := (host x).dropLast ++ ['O']
  let i := (host x).dropLast ++ 'i' :: (host x).getLast?.toList
  let q := trial x s (grade x)
  if infixRun (site x s i) then i
  else if shortURun (site x s v) then v
  else if (regularRun q || internalRun q) &&
      !(repeatedRun (trial x s (host x)) || directRun (site x s (host x))) then grade x
  else host x

def Inward (x : Edge) (s : Text) :=
  Strong {x.suffix with text := s} ∧ x.snam = true ∧ host x = "tfRah".toList

def Au (x : Edge) (s : Text) :=
  Strong {x.suffix with text := s} ∧ x.luk = true ∧ x.abhyasta = false ∧
  ∃ l, host x = l ++ ['u']

def LightSite (x : Edge) :=
  (x.nucleus = 'i' ∨ x.nucleus = 'u' ∨ x.nucleus = 'f' ∨ x.nucleus = 'x') ∧
  ∃ c ∈ Batch.B175.consonants, x.right = [c]

def GunaSite (x : Edge) (s : Text) :=
  let a := {x.suffix with text := s}
  Free a ∧ (x.right = [] ∨ LightSite x) ∧ x.nucleus ∈ ik ∧
  ¬((x.abhyasta = true ∧ LightSite x ∧ a.cls = .sarva ∧ .p ∈ a.marks ∧
        Starts Batch.B175.vowels a) ∨
     (a.cls = .sarva ∧ a.tin = true ∧
        (host x = "BU".toList ∨ (host x = "sU".toList ∧ x.luk = true))))

theorem inward_iff (x : Edge) (s : Text) :
    infixRun (site x s ((host x).dropLast ++ 'i' :: (host x).getLast?.toList)) = true ↔
      Inward x s := by
  rw [exactInfix.iff_spec]
  have k : String.mk (host x) = "tfRah" ↔ host x = "tfRah".toList := by
    constructor
    · intro e; exact congrArg String.toList e
    · intro e; rw [e]; rfl
  simp only [Infix,site,k,Inward]
  by_cases e : host x = "tfRah".toList
  · simp [e,String.toList]
  · simp only [e,false_and]

theorem au_iff (x : Edge) (s : Text) :
    shortURun (site x s ((host x).dropLast ++ ['O'])) = true ↔ Au x s := by
  simp only [exactShortU.iff_spec,ShortU,site,Au]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨p,h,_⟩; exact ⟨p,h⟩
  · rintro ⟨p,h⟩; exact ⟨p,h,by simp [h]⟩

theorem guna_iff (x : Edge) (s : Text) :
    let q := trial x s (grade x)
    ((regularRun q || internalRun q) &&
      !(repeatedRun (trial x s (host x)) || directRun (site x s (host x)))) = true ↔
      GunaSite x s := by
  have g : Graded (trial x s (grade x)) ↔ x.nucleus ∈ ik := by
    rw [← applyGrade_iff]
    simp [applyGrade,grade,trial]
  have d : directRun (site x s (host x)) = true ↔
      x.suffix.cls = .sarva ∧ x.suffix.tin = true ∧
      (host x = "BU".toList ∨ (host x = "sU".toList ∧ x.luk = true)) := by
    rw [exactDirect.iff_spec]
    have k (t : String) : String.mk (host x) = t ↔ host x = t.toList := by
      constructor
      · exact fun e => congrArg String.toList e
      · intro e; simp [e]
    simp only [Direct,site,k]
    simp [String.toList,and_assoc,and_left_comm,and_comm]
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    exactRegular.iff_spec,exactInternal.iff_spec,exactRepeated.iff_spec,d,
    Regular,Internal,Repeated,g]
  by_cases m : x.nucleus ∈ ik <;> simp [m,GunaSite,Light,LightSite,trial,host,and_assoc,← and_or_left,← or_and_right]

def Outcome (x : Edge) (s w : Text) :=
  (Inward x s ∧ w = "tfRaih".toList) ∨
  (¬Inward x s ∧
    ((Au x s ∧ w = (host x).dropLast ++ ['O']) ∨
     (¬Au x s ∧ ((GunaSite x s ∧ w = grade x) ∨ (¬GunaSite x s ∧ w = host x)))))

def run (x : Edge) := (options x).map fun s => (base x s,s)

theorem complete (x : Edge) (w s : Text) :
    (w,s) ∈ run x ↔ Ending x s ∧ Outcome x s w := by
  simp only [run,List.mem_map,Prod.mk.injEq,options_iff]
  rw [show (∃ t, Ending x t ∧ base x t = w ∧ t = s) ↔ Ending x s ∧ base x s = w by
    simp [and_left_comm,and_comm,and_assoc]]
  apply and_congr_right
  intro _
  unfold base
  dsimp only
  split
  · rename_i h
    have i := (inward_iff ..).mp h
    have e := i.2.2
    simp [Outcome,i,e,String.toList,eq_comm (a := w)]
  · rename_i h
    have i := mt (inward_iff ..).mpr h
    split
    · rename_i a
      simp [Outcome,i,(au_iff ..).mp a,eq_comm (a := w)]
    · rename_i a
      have n := mt (au_iff ..).mpr a
      split
      · rename_i g
        simp [Outcome,i,n,(guna_iff ..).mp g,eq_comm (a := w)]
      · rename_i g
        simp [Outcome,i,n,mt (guna_iff ..).mpr g,eq_comm (a := w)]

private def ti : Suffix := {cls := .sarva,text := ['t','i'],marks := [.p],tin := true}

private def praise : Edge :=
  {left := ['s','t'],nucleus := 'u',right := [],suffix := ti,luk := true}
private def wash : Edge :=
  {left := "nen".toList,nucleus := 'i',right := ['j'],abhyasta := true,
   suffix := {ti with text := ['a','m']}}

example : run praise = [("stO".toList,"ti".toList),("sto".toList,"Iti".toList)] ∧
    run {praise with left := ['b','r'],nucleus := 'U'} =
      [("bro".toList,"Iti".toList)] ∧
    run {praise with left := ['B'],nucleus := 'U'} = [("BU".toList,"ti".toList)] ∧
    run wash = [("nenij".toList,"am".toList)] ∧
    run {wash with suffix := ti} = [("nenej".toList,"ti".toList)] := by decide

example : run {left := "tfR".toList,nucleus := 'a',right := ['h'],suffix := ti,snam := true} =
      [("tfRaih".toList,"ti".toList)] ∧
    run {left := [],nucleus := 'a',right := ['d'],suffix := {ti with text := ['t']}} =
      [("ad".toList,"at".toList)] ∧
    run {left := "lAl".toList,nucleus := 'a',right := ['p'],suffix := ti,intensive := true} =
      [("lAlap".toList,"ti".toList),("lAlap".toList,"Iti".toList)] := by decide

end Live
end Panini.Whole.GradeBoundaries
