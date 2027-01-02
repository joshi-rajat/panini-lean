import Panini.Certified.InitialGrade
import Panini.Certified.VerbAlternation
import Panini.Certified.Bases
import Panini.Certified.EndingChanges
import Panini.Certified.StemEndings
import Panini.Whole.YearGrade

/-!
# Where the initial grade lands and which sounds it changes

Follow the readings and SLP1 of Certified.VrddhiBases and
Certified.InitialGrade. Compare Kāśikā on 7.2.117–118, 7.3.1–7,
10–11, 14, 17–18, 20 and 24–31, in particular the late restriction
on the measure and the renewed choice on the derivative of Pravāhaṇa.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.27.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.29.htm

Input is a licensed affix with its effective markers, a base or a pair
before internal junction, and an analysis of senses, lexical units and
pada edges. The citation of a pair here is its uncontracted spelling.
The grade operation rejects a misplaced first-vowel focus or absence of
a marking licence. A grant binds sites before any lexical change. In
particular the ordinary second grade of Devikā need never be printed.

Scope excludes other placement competitors, śvan compounds governed by
8–9 and independent suffix operations (except for the intermediate eya
spelling studied below). Use 2 on the entire simple base. Where several
independent special grounds are supplied we report their local proposals,
without adjudicating unrelated conflicts. The explicit 27 veto is resolved
within 26. The ordinary target is available by default only in the absence
of all special proposals. No accent, coalescence or inflection.
-/

namespace Panini.Whole.DerivedGrade

open Certified VrddhiBases

/-- Only the three effective markers consulted at 7.2.117–118. -/
def suffix (a : Affix) : VerbAlternation.Suffix :=
  { cls := if a.kind == .taddhita then .taddhita else .other
    text := []
    marks := (if a.marks.contains 'Y' then [.ny] else []) ++
      (if a.marks.contains 'R' then [.nn] else []) ++
      (if a.marks.contains 'k' then [.k] else []) }

def starts (m : Member) := ∀ c ∈ m.onset, c ∉ Batch.B175.vowels

def eligible (a : Affix) (m : Member) (t : Text) :=
  let q : VerbAlternation.Site :=
    {left := m.onset, trial := sound m.vowel, right := m.rest ++ t,
     a := suffix a, out := render true m ++ t}
  VerbAlternation.initialRun q || VerbAlternation.kitRun q

theorem eligible_iff (a : Affix) (m : Member) (t : Text) :
    eligible a m t = true ↔ Marked a ∧ starts m := by
  have h : VerbAlternation.Raised (sound m.vowel) (raiseVowel m.vowel) := by
    cases m.vowel <;> unfold VerbAlternation.Raised <;> decide
  have e : render true m ++ t = m.onset ++ (raiseVowel m.vowel ++ (m.rest ++ t)) := by
    simp [render,List.append_assoc]
  simp only [eligible,Bool.or_eq_true,VerbAlternation.exactInitial.iff_spec,
    VerbAlternation.exactKit.iff_spec,VerbAlternation.Initial,VerbAlternation.Kit,
    VerbAlternation.First,VerbAlternation.RaisedSite,
    show (∃ g, VerbAlternation.Raised (sound m.vowel) g ∧
      render true m ++ t = m.onset ++ (g ++ (m.rest ++ t))) from ⟨_,h,e⟩, and_true]
  by_cases y : 'Y' ∈ a.marks <;> by_cases n : 'R' ∈ a.marks <;>
    by_cases k : 'k' ∈ a.marks <;>
    simp [Marked,Ny,starts,VerbAlternation.Marked,suffix,y,n,k]

structure Piece where
  m : Member
  initialUnit : Option String := none
  edge : Bool := false
  sense : InitialGrade.Use := .other

def headKey (s : Piece) := s.initialUnit.getD (name s.m)

def lex (s : Piece) (a : Affix) (w : Text) : InitialGrade.Initial :=
  { first := headKey s, others := [], whole := name s.m, member := s.m,
    affix := a, out := w, use := s.sense, padaBreak := s.edge }

def ordinary (s : Piece) (a : Affix) :=
  InitialGrade.mutualRun (lex s a (render true s.m)) ||
  InitialGrade.welcomes (lex s a (render true s.m))

def Restore (s : Piece) :=
  ((s.sense = .reciprocal ∧
      (s.edge = true ∨ InitialGrade.Doors (headKey s) ∨ name s.m = "nyagroDa")) ∨
    name s.m = "svAgata" ∨ name s.m = "svaDvara" ∨ name s.m = "svaNga" ∨
    name s.m = "vyaNga" ∨ name s.m = "vyaqa" ∨ name s.m = "svapati" ∨
    (name s.m = "vyavahAra" ∧ s.sense = .ordinaryConduct)) ∧
  ∃ t, AtGlide s.m t

theorem ordinary_iff (s : Piece) {a : Affix} (h : Marked a) :
    ordinary s a = true ↔ Restore s := by
  simp only [ordinary,Bool.or_eq_true,InitialGrade.exactMutual.iff_spec,
    InitialGrade.exactWelcomes.iff_spec,InitialGrade.Mutual,InitialGrade.Welcomes,
    InitialGrade.Restored,lex,← render_iff,h,true_and,and_true,Restore,
    or_and_right,and_assoc]

def insertion (s : Piece) (a : Affix) (l r : Text) :=
  let w := (aic s.m).getD []
  let q : Focus := ⟨s.m,a,l ++ w ++ r,l,r,s.edge⟩
  glideRun q || InitialGrade.insertRun (lex s a w) || figRun {q with out := w}

def Insertion (s : Piece) (l r t : Text) :=
  (s.edge = true ∨ InitialGrade.Doors (headKey s) ∨
    (l = [] ∧ r = [] ∧ name s.m = "nyagroDa")) ∧ AtGlide s.m t

theorem insertion_iff (s : Piece) {a : Affix} (h : Marked a) (l r t : Text) :
    insertion s a l r = true ∧ t = (aic s.m).getD [] ↔ Insertion s l r t := by
  simp only [insertion,Bool.or_eq_true,exactGlide.iff_spec,InitialGrade.exactInsert.iff_spec,
    exactFig.iff_spec,Glide,InitialGrade.Insert,Fig,lex,Insertion,h,true_and,← aic_iff]
  cases e : aic s.m with
  | none => simp
  | some u =>
    simp [or_and_right,and_assoc,or_assoc]
    rw [eq_comm (a := u) (b := t)]

def longA (s : Piece) := s.m.onset ++ 'A' :: s.m.rest

def change (s : Piece) (a : Affix) (l r : Text) :=
  devikaRun ⟨s.m,a,l ++ longA s ++ r,l,r,s.edge⟩

def Named (s : Piece) :=
  name s.m = "devikA" ∨ name s.m = "SiMSapA" ∨ name s.m = "dityavAw" ∨
    name s.m = "dIrGasatra" ∨ name s.m = "Sreyas"

theorem change_iff (s : Piece) {a : Affix} (h : Marked a) (l r : Text) :
    change s a l r = true ↔ Named s := by
  simp [change,exactDevika.iff_spec,Devika,h,Named,longA,List.append_assoc]

def iy (s : Piece) :=
  Batch.B171.gradeFirst ((name s.m).toList.dropLast.dropLast ++ ['i','y'])

def takeIy (s : Piece) (a : Affix) (l r : Text) :=
  l.isEmpty && r.isEmpty && iyaRun ⟨a,name s.m,iy s⟩

def WithIy (s : Piece) (l r t : Text) :=
  l = [] ∧ r = [] ∧
    ((name s.m = "kekaya" ∧ t = "kEkaiy".toList) ∨
     (name s.m = "mitrayu" ∧ t = "mEtraiy".toList) ∨
     (name s.m = "pralaya" ∧ t = "prAlaiy".toList))

theorem takeIy_iff (s : Piece) {a : Affix} (h : Marked a) (l r t : Text) :
    takeIy s a l r = true ∧ t = iy s ↔ WithIy s l r t := by
  simp only [takeIy,Bool.and_eq_true,List.isEmpty_iff,exactIya.iff_spec,
    IyaReading,h,true_and,WithIy]
  constructor
  · rintro ⟨⟨⟨hl,hr⟩,ht⟩,rfl⟩
    exact ⟨hl,hr,ht⟩
  · rintro ⟨hl,hr,(⟨e,rfl⟩|⟨e,rfl⟩|⟨e,rfl⟩)⟩ <;>
      unfold iy <;> rw [e,hl,hr] <;> decide

/-- Resolve the lexical exceptions on a targeted member, retaining the
two surrounding strings for deciding which instructions have scope. -/
def spell (s : Piece) (a : Affix) (l r : Text) (b : Bool) :=
  if !b then Word s.m
  else if change s a l r then longA s
  else if takeIy s a l r then iy s
  else if !ordinary s a && insertion s a l r then (aic s.m).getD []
  else render true s.m

def Spelling (s : Piece) (l r : Text) (b : Bool) (t : Text) :=
  (b = false ∧ t = Word s.m) ∨
  (b = true ∧
    ((Named s ∧ t = s.m.onset ++ 'A' :: s.m.rest) ∨
     (¬Named s ∧
       (WithIy s l r t ∨
        ((¬∃ u, WithIy s l r u) ∧
          ((¬Restore s ∧ Insertion s l r t) ∨
           ((Restore s ∨ ¬∃ u, Insertion s l r u) ∧ Reads true s.m t)))))))

-- connects: Panini.Certified.InitialGrade | Panini.Certified.VrddhiBases | spell_iff | A reciprocal or listed use suppresses an available ai or au insertion at the selected member.
theorem spell_iff (s : Piece) {a : Affix} (h : Marked a) (l r : Text) (b : Bool) (t : Text) :
    t = spell s a l r b ↔ Spelling s l r b t := by
  cases b with
  | false => simp [Spelling,spell]
  | true =>
    simp only [Spelling,← takeIy_iff s h,← insertion_iff s h,← change_iff s h l r,
      ← ordinary_iff s h,← render_iff]
    cases hc : change s a l r
    · cases hy : takeIy s a l r
      · cases ho : ordinary s a <;> cases hi : insertion s a l r <;>
          simp [spell,hc,hy,ho,hi]
      · simp [spell,hc,hy]
    · simp [spell,hc,longA]

def simple (s : Piece) (a : Affix) :=
  if eligible a s.m [] then some (spell s a [] [] true) else none

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.InitialGrade | simple_iff | Only a marked initial site can undergo insertion or its cancellation.
theorem simple_iff (s : Piece) (a : Affix) (t : Text) :
    simple s a = some t ↔ Marked a ∧ starts s.m ∧ Spelling s [] [] true t := by
  by_cases h : Marked a
  · simp [simple,eligible_iff,h,← spell_iff s h,eq_comm (a := t)]
  · simp [simple,eligible_iff,h]

/-! A placement instruction retains both actions, even if a vowel such
as the ā in vāhaṇa cannot change audibly. Test a local grant on one of
its permitted readings. Bind its instructions to the two actual members
by 7.3.10, recovering the admissible pairs from the four possible plans. -/

structure Pair where
  left : Piece
  right : Piece
  affix : Affix
  facts : List Fact := []
  additional : List String := []

abbrev Plan := Bool × Bool

def ask (x : Pair) (p : Plan) : Query :=
  let l := x.left.m
  let r := x.right.m
  ⟨l,r,x.affix,x.facts,⟨p.1,p.2,render p.1 l,render p.2 r⟩⟩

def allPlans : List Plan := [(false,false),(false,true),(true,false),(true,true)]

def issue (x : Pair) (n : Nat) (l r : Bool) :=
  allPlans.filter fun p =>
    InitialGrade.bindSecond ⟨7,3,n,if l then some .grade else none,
      if r then .grade else .preserve,ask x p⟩

private theorem target (x : Pair) (p : Plan) (l r : Bool) :
    Target (ask x p) l r ↔ p = (l,r) := by
  rw [← form_iff]
  rcases p with ⟨u,v⟩
  simp [ask,form]
  rintro rfl rfl
  exact ⟨rfl,rfl⟩

theorem issue_iff {x : Pair} (h : Marked x.affix) (n : Nat) (l r : Bool) (p : Plan) :
    p ∈ issue x n l r ↔ 11 ≤ n ∧ n ≤ 31 ∧ p = (l,r) := by
  have all : p ∈ allPlans := by rcases p with ⟨i,j⟩; cases i <;> cases j <;> decide
  have m : Marked (ask x p).affix := h
  cases l <;> cases r <;>
    simp only [issue,List.mem_filter,all,InitialGrade.exactBindSecond.iff_spec,
      InitialGrade.BindSecond,target,m] <;> simp

def send (ok : Bool) (ps : List Plan) := if ok then ps else []

private theorem mem_send (ok : Bool) (ps : List Plan) (p : Plan) :
    p ∈ send ok ps ↔ ok = true ∧ p ∈ ps := by cases ok <;> simp [send]

def transferred (x : Pair) :=
  let q := ask x (false,true)
  send (seasonRun q) (issue x 11 false true) ++
  send (easternRun q) (issue x 14 false true) ++
  send (measureRun q) (issue x 17 false true) ++
  send (birthRun q) (issue x 18 false true)

def Shift (x : Pair) :=
  (.part ∈ x.facts ∧ .season ∈ x.facts) ∨
  (.direction ∈ x.facts ∧ .eastern ∈ x.facts ∧
    (.villageName ∈ x.facts ∨ .city ∈ x.facts)) ∨
  (.numeralLeft ∈ x.facts ∧ .measure ∈ x.facts ∧
    .fixedName ∉ x.facts ∧ name x.right.m ≠ "SARa") ∨
  (.birth ∈ x.facts ∧ .prosthapada ∈ x.facts)

theorem transferred_iff {x : Pair} (h : Marked x.affix) (p : Plan) :
    p ∈ transferred x ↔ Shift x ∧ p = (false,true) := by
  simp only [transferred,List.mem_append,mem_send,issue_iff h,exactSeason.iff_spec,
    exactEastern.iff_spec,exactMeasure.iff_spec,exactBirth.iff_spec,
    Season,Eastern,Measure,Birth,target]
  simp [ask,Shift,h,or_and_right,and_assoc,or_assoc]

def doubleSites (x : Pair) :=
  let q := ask x (true,true)
  let k := name x.left.m ++ name x.right.m
  send (InitialGrade.seriesRun ⟨q,k,x.additional⟩) (issue x 20 true true) ++
  send (nagaraRun q) (issue x 24 true true)

def Both (x : Pair) :=
  let k := name x.left.m ++ name x.right.m
  (k = "rAjapuruza" ∧ x.affix.key = "zyaY") ∨
  (k ≠ "rAjapuruza" ∧ (k ∈ InitialGrade.printed ∨ k ∈ x.additional)) ∨
  (.eastern ∈ x.facts ∧ name x.right.m = "nagara")

theorem doubleSites_iff {x : Pair} (h : Marked x.affix) (p : Plan) :
    p ∈ doubleSites x ↔ Both x ∧ p = (true,true) := by
  simp only [doubleSites,List.mem_append,mem_send,issue_iff h,InitialGrade.exactSeries.iff_spec,
    InitialGrade.SeriesReading,exactNagara.iff_spec,Nagara,target]
  simp [ask,Both,h,or_and_right,and_assoc,or_assoc]

def freeLeft (x : Pair) (n : Nat) (r : Bool) :=
  issue x n false r ++ issue x n true r

theorem freeLeft_iff {x : Pair} (h : Marked x.affix) (n : Nat) (r : Bool) (p : Plan) :
    p ∈ freeLeft x n r ↔ 11 ≤ n ∧ n ≤ 31 ∧ p.2 = r := by
  rcases p with ⟨u,v⟩
  cases u <;> simp [freeLeft,issue_iff h]

def measures (x : Pair) :=
  if halfShortRun (ask x (false,false)) then freeLeft x 27 false
  else send (halfRun (ask x (false,true))) (freeLeft x 26 true)

def Ardha (x : Pair) := name x.left.m = "arDa" ∧ .measure ∈ x.facts

theorem measures_iff {x : Pair} (h : Marked x.affix) (p : Plan) :
    p ∈ measures x ↔ Ardha x ∧ (p.2 = false ↔ x.right.m.vowel = .a) := by
  have veto : halfShortRun (ask x (false,false)) = true ↔ Ardha x ∧ x.right.m.vowel = .a := by
    simp only [exactHalfShort.iff_spec,HalfShort,target]
    simp [ask,h,Ardha,and_assoc]
  have offer : halfRun (ask x (false,true)) = true ↔ Ardha x := by
    simp only [exactHalf.iff_spec,Half,target]
    simp [ask,h,Ardha]
  by_cases g : Ardha x <;> by_cases e : x.right.m.vowel = .a <;>
    simp [measures,veto,offer,freeLeft_iff h,mem_send,g,e]

def renewal (x : Pair) :=
  let q := ask x (false,true)
  send (pravahanaRun q) (freeLeft x 28 true) ++
  send (outerRun q) (freeLeft x 29 true) ++
  send (negativeRun q) (freeLeft x 30 true)

def OptionalLeft (x : Pair) :=
  let l := name x.left.m
  let r := name x.right.m
  (l = "pra" ∧ r = "vAhaRa" ∧ x.affix.key = "Qak") ∨
  (.innerDhak ∈ x.facts ∧ (l = "pra" ∨ l = "prA") ∧ r = "vAhaReya") ∨
  (.negative ∈ x.facts ∧ (r = "Suci" ∨ r = "ISvara" ∨ r = "kzetrajYa" ∨
    r = "kuSala" ∨ r = "nipuRa"))

theorem renewal_iff {x : Pair} (h : Marked x.affix) (p : Plan) :
    p ∈ renewal x ↔ OptionalLeft x ∧ p.2 = true := by
  simp only [renewal,List.mem_append,mem_send,freeLeft_iff h,exactPravahana.iff_spec,
    exactOuter.iff_spec,exactNegative.iff_spec,Pravahana,Outer,Negative,target]
  simp [ask,h,OptionalLeft,or_and_right,and_assoc,or_assoc]

def distinct (x : Pair) :=
  let q := ask x (true,false)
  send (optionalSecondRun q) (issue x 25 true false ++ issue x 25 true true) ++
  send (alternateRun q) (issue x 31 true false ++ issue x 31 false true)

def OptionalRight (x : Pair) :=
  name x.right.m = "jaNgala" ∨ name x.right.m = "Denu" ∨ name x.right.m = "valaja"

def One (x : Pair) :=
  .negative ∈ x.facts ∧ (name x.right.m = "yaTAtaTa" ∨ name x.right.m = "yaTApura")

theorem distinct_iff {x : Pair} (h : Marked x.affix) (p : Plan) :
    p ∈ distinct x ↔ (OptionalRight x ∧ p.1 = true) ∨ (One x ∧ p.1 ≠ p.2) := by
  simp only [distinct,List.mem_append,mem_send,issue_iff h,exactOptionalSecond.iff_spec,
    exactAlternate.iff_spec,OptionalSecond,Alternate,target]
  rcases p with ⟨u,v⟩
  cases u <;> cases v <;> simp [ask,h,OptionalRight,One]

def proposals (x : Pair) :=
  transferred x ++ doubleSites x ++ measures x ++ renewal x ++ distinct x

def Proposal (x : Pair) (p : Plan) :=
  (Shift x ∧ p = (false,true)) ∨ (Both x ∧ p = (true,true)) ∨
  (Ardha x ∧ (p.2 = false ↔ x.right.m.vowel = .a)) ∨
  (OptionalLeft x ∧ p.2 = true) ∨ (OptionalRight x ∧ p.1 = true) ∨
  (One x ∧ p.1 ≠ p.2)

def Selected (x : Pair) (p : Plan) :=
  Proposal x p ∨ ((¬∃ q, Proposal x q) ∧ p = (true,false))

def placements (x : Pair) :=
  let ps := proposals x
  if ps.isEmpty then [(true,false)] else ps

-- connects: Panini.Certified.InitialGrade | Panini.Certified.VrddhiBases | placements_iff | The unbound grade or prohibition is assigned to the right member before resorting to the ordinary initial target.
theorem placements_iff {x : Pair} (h : Marked x.affix) (p : Plan) :
    p ∈ placements x ↔ Selected x p := by
  have e (q : Plan) : q ∈ proposals x ↔ Proposal x q := by
    simp only [proposals,List.mem_append,transferred_iff h,doubleSites_iff h,
      measures_iff h,renewal_iff h,distinct_iff h,Proposal,or_assoc]
  simp only [placements,Selected,← e]
  cases proposals x with
  | nil => simp
  | cons q ps => simp

def Valid (x : Pair) := Marked x.affix ∧ starts x.left.m ∧ starts x.right.m

def valid (x : Pair) :=
  eligible x.affix x.left.m (Word x.right.m) && !x.right.m.onset.any Batch.B175.vowels.contains

theorem valid_iff (x : Pair) : valid x = true ↔ Valid x := by
  simp [valid,Valid,eligible_iff,starts,← Bool.not_eq_true,List.any_eq_true,and_assoc]

def applyPlan (x : Pair) (p : Plan) : Answer :=
  ⟨p.1,p.2,spell x.left x.affix [] (Word x.right.m) p.1,
    spell x.right x.affix (Word x.left.m) [] p.2⟩

def derive (x : Pair) :=
  if valid x then (placements x).map (applyPlan x) else []

def Result (x : Pair) (w : Answer) :=
  Valid x ∧ Selected x (w.first,w.second) ∧
  Spelling x.left [] (Word x.right.m) w.first w.left ∧
  Spelling x.right (Word x.left.m) [] w.second w.right

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.VrddhiBases | complete | Place the licensed grade on either or both members before consulting Devikā and glide conditions at precisely the selected sites.
theorem complete (x : Pair) (w : Answer) :
    w ∈ derive x ↔ Result x w := by
  by_cases h : Valid x
  · rw [derive,if_pos ((valid_iff x).mpr h),List.mem_map]
    rcases w with ⟨l,r,u,v⟩
    simp only [Result,h,true_and,← spell_iff _ h.1,placements_iff h.1]
    constructor
    · rintro ⟨⟨i,j⟩,hp,he⟩
      cases he
      exact ⟨hp,rfl,rfl⟩
    · rintro ⟨hp,rfl,rfl⟩
      exact ⟨(l,r),hp,rfl⟩
  · simp [derive,valid_iff,Result,h]

theorem progress (x : Pair) : (∃ w, w ∈ derive x) ↔ Valid x := by
  constructor
  · rintro ⟨w,hw⟩
    exact ((complete ..).mp hw).1
  · intro h
    rw [derive,if_pos ((valid_iff _).mpr h)]
    unfold placements
    cases proposals x with
    | nil => exact ⟨_,List.mem_map.mpr ⟨(true,false),by simp,rfl⟩⟩
    | cons q ps => exact ⟨_,List.mem_map.mpr ⟨q,by simp,rfl⟩⟩

/-! Regression cases from the local readings. 7.3.1 applies at an
eastern village site while an untargeted occurrence stays unaltered.
The fig exception cannot leak from the independent base into a pair. -/
private def piece (l : String) (v : Nucleus) (r : String) : Piece :=
  {m := ⟨l.toList,v,r.toList⟩}

private def an : Affix := ⟨.taddhita,['R'],"aR"⟩
private def thak : Affix := ⟨.taddhita,['k'],"Wak"⟩
private def dev := piece "d" .e "vikA"
private def east : Pair :=
  {left := piece "p" .uu "rva",right := dev,affix := an,
   facts := [.direction,.eastern,.villageName]}

private def answer (i j : Bool) (s t : String) : Answer :=
  ⟨i,j,s.toList,t.toList⟩

example : derive east = [answer false true "pUrva" "dAvikA"] ∧
    derive {east with left := piece "s" .u "", facts := []} =
      [answer true false "sO" "devikA"] ∧
    derive {east with affix := ⟨.krt,['R'],"Ra"⟩} = [] := by decide

private def fig := piece "ny" .a "groDa"
example : simple fig an = some "nEyagroDa".toList ∧
    derive {east with left := fig,right := piece "m" .uu "la",facts := []} =
      [answer true false "nyAgroDa" "mUla"] ∧
    simple (piece "m" .i "trayu") an = some "mEtraiy".toList := by decide

example : simple {piece "dv" .aa "rapAla" with initialUnit := some "dvAra"} an =
    some "dOvArapAla".toList ∧
    simple {piece "vy" .aa "karaRa" with edge := true} an =
    some "vEyAkaraRa".toList := by decide

private def cry : Piece := {piece "vy" .a "vakroSa" with
  initialUnit := some "vi",edge := true,sense := .reciprocal}
private def customs : Piece := {cry with
  m := (piece "vy" .a "vahAra").m,
  sense := .ordinaryConduct}

example : simple cry an = some "vyAvakroSa".toList ∧
    simple customs thak = some "vyAvahAra".toList ∧
    simple {customs with sense := .other} thak = some "vEyavahAra".toList ∧
    simple {customs with m := ⟨['v','a','y'],.a,[]⟩} thak = none := by decide

private def half : Pair :=
  {left := piece "" .a "rDa",right := piece "pr" .a "sTa",
   affix := ⟨.taddhita,['Y'],"WaY"⟩,facts := [.measure]}

example : halfRun (ask half (false,true)) = true ∧
    derive half = [answer false false "arDa" "prasTa",answer true false "ArDa" "prasTa"] ∧
    derive {half with right := piece "K" .aa "rI"} =
      [answer false true "arDa" "KArI",answer true true "ArDa" "KArI"] := by decide

private def counted : Pair :=
  {half with
   left := piece "dv" .i "",right := piece "k" .u "qava",
   facts := [.numeralLeft,.measure]}

example : derive counted = [answer false true "dvi" "kOqava"] ∧
    derive {counted with facts := .fixedName :: counted.facts} =
      [answer true false "dvE" "kuqava"] ∧
    derive {counted with right := piece "S" .aa "Ra"} =
      [answer true false "dvE" "SARa"] := by decide

private def royal : Pair :=
  {left := piece "r" .aa "ja",right := piece "p" .u "ruza",
    affix := ⟨.taddhita,['Y'],"zyaY"⟩,additional := ["rAjapuruza"]}

example : derive royal = [answer true true "rAja" "pOruza"] ∧
    derive {royal with affix := an} = [answer true false "rAja" "puruza"] ∧
    derive {royal with
      left := piece "" .a "",right := piece "y" .a "TAtaTa",
      facts := [.negative]} =
      [answer true false "A" "yaTAtaTa",answer false true "a" "yATAtaTa"] := by decide

example : derive {east with
    left := piece "s" .u "hma",right := piece "n" .a "gara",
    facts := [.eastern]} = [answer true true "sOhma" "nAgara"] ∧
    derive {east with left := piece "k" .u "ru",right := piece "j" .a "Ngala",facts := []} =
      [answer true false "kOru" "jaNgala",answer true true "kOru" "jANgala"] ∧
    derive {east with right := piece "v" .a "rzA",affix := thak,facts := [.part,.season]} =
      [answer false true "pUrva" "vArzA"] ∧
    derive {east with
      left := piece "B" .a "dra",right := piece "p" .a "da",
      facts := [.birth,.prosthapada]} = [answer false true "Badra" "pAda"] := by decide

/-! ## A derived base can be graded again

Restrict the first step to the ḍhak grant on Pravāhaṇa and the
second to the renewed grade under a supplied taddhita. Apply 7.1.2
to the residue ḍha. As at the YearGrade boundary, take the radical
of the newly exposed onset for 1.4.18, then apply 6.4.148. The
result of the second step retains the two choices of target in order.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
-/

def inner : Pair :=
  {left := piece "pr" .a "",right := piece "v" .aa "haRa",
   affix := ⟨.taddhita,['k'],"Qak"⟩}

def exponent : Text :=
  let body := inner.affix.key.toList.dropLast
  let e := 'e' :: 'y' :: body.tail
  if EndingChanges.initialRun ⟨.otherAffix,body,[],e⟩ then e else body

def boundary (w e : Text) : Bases.Edge :=
  ⟨w.map YearGrade.radical,
   some {family := .afterSupThroughKap inner.affix.key,
         onset := YearGrade.radical (e.headD ' '),
         markers := inner.affix.marks.filterMap Grammar.Phonemes.readSound?},.bha⟩

def appendDhak (u v : Text) :=
  let q : StemEndings.Junction :=
    ⟨Bases.classify Bases.bha (boundary (u ++ v) exponent),
      v.dropLast,v.getLast?.getD ' ',{tag := .dhaInitial,exposed := exponent},v.dropLast⟩
  (if StemEndings.elideAI q then q.out else v) ++ exponent

-- connects: Panini.Certified.EndingChanges | Panini.Certified.Bases | contact | The released e of eya supplies the vowel for bha before stem-final loss.
-- connects: Panini.Certified.Bases | Panini.Certified.StemEndings | contact | The exposed vowel admits the cut on the preceding member.
theorem contact (u v : Text) :
    appendDhak u (v ++ ['a']) = v ++ ['e','y','a'] := by
  have e : exponent = ['e','y','a'] := by
    unfold exponent
    dsimp only
    rw [if_pos]
    · rfl
    · rw [EndingChanges.exactInitial.iff_spec]
      exact ⟨rfl,by decide,['a'],.inr (.inl ⟨rfl,rfl⟩)⟩
  have b (s : Text) : Bases.classify Bases.bha (boundary s ['e','y','a']) = true := by
    rw [Bases.exactBha.iff_spec]
    exact ⟨_,rfl,⟨.inr ⟨_,rfl⟩,rfl⟩,by decide,.inr (by decide),rfl⟩
  simp [appendDhak,e,StemEndings.exactAI.iff_spec,b]

example : Bases.classify Bases.bha (boundary "pravAhaRa".toList ['Q','a']) = false ∧
    Bases.classify Bases.bha (boundary "pravAhaRa".toList exponent) = true ∧
    appendDhak "prA".toList "vAhaRa".toList = "vAhaReya".toList := by decide

/-- Reopen the two known first-vowel windows in the actual inner answer.
The left window ends at its vowel. On the right the onset v and the
long vowel precede the part on which the suffix operated. -/
def reopen (a : Affix) (w : Answer) : Pair :=
  {left := {m := ⟨w.left.dropLast,if w.left.getLast? == some 'A' then .aa else .a,[]⟩}
   right := {m := ⟨['v'],.aa,(appendDhak w.left w.right).drop 2⟩}
   affix := a, facts := [.innerDhak]}

def atPlan (x : Pair) (p : Plan) := (ask x p).proposed

def successive (a : Affix) : List (Bool × Bool × Text) :=
  (renewal inner).flatMap fun p =>
    let y := reopen a (atPlan inner p)
    if marked y.affix then (renewal y).map fun q =>
      let z := atPlan y q
      (p.1,q.1,z.left ++ z.right)
    else []

private def nextBase (a : Affix) (i : Bool) : Pair :=
  {left := piece "pr" (if i then .aa else .a) "",right := piece "v" .aa "haReya",
    affix := a,facts := [.innerDhak]}

private theorem reopen_eq (a : Affix) (i : Bool) :
    reopen a (atPlan inner (i,true)) = nextBase a i := by
  have v : (atPlan inner (i,true)).right = "vAhaR".toList ++ ['a'] := rfl
  simp only [reopen,v,contact]
  cases i <;> rfl

private theorem inner_iff (p : Plan) : p ∈ renewal inner ↔ p.2 = true := by
  have h : Marked inner.affix := (marked_iff _).mp rfl
  rw [renewal_iff h]
  exact and_iff_right (.inl ⟨rfl,rfl,rfl⟩)

private theorem outer_iff {a : Affix} (h : Marked a) (i : Bool) (p : Plan) :
    p ∈ renewal (nextBase a i) ↔ p.2 = true := by
  rw [renewal_iff (x := nextBase a i) h]
  apply and_iff_right
  refine .inr (.inl ⟨List.mem_cons_self,?_,rfl⟩)
  cases i
  · exact .inl rfl
  · exact .inr rfl

private theorem visible (a : Affix) (i j : Bool) :
    let w := atPlan (nextBase a i) (j,true)
    w.left ++ w.right =
      (if i || j then "prAvAhaReya" else "pravAhaReya").toList := by
  cases i <;> cases j <;> rfl

-- connects: Panini.Certified.StemEndings | Panini.Certified.VrddhiBases | successive_iff | Loss on the inner right member feeds the renewed choice and a declined outer grade never shortens an earlier prā.
theorem successive_iff (a : Affix) (i j : Bool) (t : Text) :
    (i,j,t) ∈ successive a ↔
      Marked a ∧ t = (if i || j then "prAvAhaReya" else "pravAhaReya").toList := by
  simp only [successive,List.mem_flatMap,inner_iff]
  constructor
  · rintro ⟨⟨u,v⟩,hv,h⟩
    change v = true at hv
    subst v
    rw [reopen_eq] at h
    split at h
    · rename_i m
      have g : Marked a := (marked_iff _).mp m
      obtain ⟨⟨b,c⟩,hc,e⟩ := List.mem_map.mp h
      have cc : c = true := (outer_iff g u _).mp hc
      subst c
      cases e
      exact ⟨g,visible _ _ _⟩
    · contradiction
  · rintro ⟨m,rfl⟩
    refine ⟨(i,true),rfl,?_⟩
    rw [reopen_eq,if_pos (show marked (nextBase a i).affix = true from (marked_iff a).mpr m)]
    exact List.mem_map.mpr ⟨(j,true),(outer_iff m _ _).mpr rfl,by simp only [visible]⟩

example : successive ⟨.taddhita,['Y'],"iY"⟩ =
    [(false,false,"pravAhaReya".toList),(false,true,"prAvAhaReya".toList),
     (true,false,"prAvAhaReya".toList),(true,true,"prAvAhaReya".toList)] ∧
    successive ⟨.taddhita,[],"a"⟩ = [] := by decide

end Panini.Whole.DerivedGrade
