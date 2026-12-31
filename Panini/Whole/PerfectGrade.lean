import Panini.Whole.Pass
import Panini.Certified.AgreementEndings
import Panini.Certified.Retention
import Panini.Certified.InitialGrade
import Panini.Certified.VerbAlternation
import Panini.Certified.Sandhi

/-!
# The right occurrence in the perfect of seven liquid-final roots

Input is a resolved primary root with a directly following finite position.
We take ordinary third-person parasmaipada liṭ, assuming entitlement to
the cell, with no intervening suffix or special marker transfer. The
output in SLP1 begins at the second occurrence and ends at the surviving
ending, **before** final-s treatment. Earlier material, copy formation,
preverbs (including any suṭ), accent and tripādī are outside this pass.
The onset for the cluster test is the root's own, before doubling.

The original p of tip and the new ṇ of ṇal play different roles. See
Kāśikā and Nyāsa on apit and the *final* cluster in 1.2.5 and the
ordered substitutions with ṇ for vṛddhi in 3.4.82.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.5.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.82.htm

Follow Kāśikā on smṛ, svṛ versus kṛ and on vṛddhi priority. For final ṝ
follow Nyāsa's affirmative guṇa reading (including kṝ in scattering).
The printed opening gloss on 11 conflicts with its own examples. Take
the kit restriction of Bālamanoramā on 12. Nyāsa explicitly derives
yaṇ after the short option in vi-śa-śr-atus. The unchanged short ṛ
of kṛ and the shortened ṝ of śṝ reach the same contact by different paths.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.115.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.10.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.11.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.12.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
-/

namespace Panini.Whole.PerfectGrade

open Batch Certified
open B062 (Number)
open VrddhiBases (Text)

inductive Root where
  | smr | svr | kr | scatter | hurt | split | fill
  deriving DecidableEq

def Root.onset : Root → Text
  | .smr => ['s','m'] | .svr => ['s','v'] | .kr | .scatter => ['k']
  | .hurt => ['S'] | .split => ['d'] | .fill => ['p']

def Root.vowel : Root → VrddhiBases.Nucleus
  | .smr | .svr | .kr => .r
  | _ => .rr

def Root.key : Root → String
  | .smr => "smf" | .svr => "svf" | .kr => "kf" | .scatter => "kF"
  | .hurt => "SF.hurt" | .split => "dF.split" | .fill => "pF.fillGuard"

/-- Quantity-neutral projection for the final cluster test only. -/
def Root.sounds : Root → Retention.Root
  | .smr => ⟨.other,.s,[.m,.«ṛ»],.other⟩
  | .svr => ⟨.other,.s,[.v,.«ṛ»],.other⟩
  | .kr | .scatter => ⟨.other,.k,[.«ṛ»],.other⟩
  | .hurt => ⟨.other,.«ś»,[.«ṛ»],.other⟩
  | .split => ⟨.other,.d,[.«ṛ»],.other⟩
  | .fill => ⟨.other,.p,[.«ṛ»],.other⟩

structure Input where
  word : Root
  cell : AgreementEndings.Cell
  prior : List (Option Retention.Root) := []

def Domain (x : Input) := x.cell.person = .prathama ∧
  x.cell.mode = .lit ∧ x.cell.pada = .para

def replacement (x : Input) := B061.perfectActive x.cell.slot

def active (x : Input) : Bool :=
  x.cell.person == .prathama &&
    AgreementEndings.test AgreementEndings.perfect ⟨x.cell,(replacement x).citation⟩

theorem active_iff (x : Input) : active x = true ↔ Domain x := by
  rw [active,Bool.and_eq_true,beq_iff_eq,AgreementEndings.exactPerfectActive.iff_spec]
  change (_ ∧ x.cell.mode = .lit ∧ x.cell.pada = .para ∧ _) ↔ _
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩,
    fun h => ⟨h.1,h.2.1,h.2.2,AgreementEndings.activeIndex _ h.2.2⟩⟩

def initial (s : Text) : Sound :=
  match s with
  | 'a' :: _ => .a
  | 'u' :: _ => .u
  | _ => .h

def inherited (x : Input) : Retention.Request :=
  {left := x.prior ++ [some x.word.sounds], suffix := .lit,
   front := .ordinary (initial (replacement x).text.toList), result := .asK,
   markers := if (B061.basic x.cell.row x.cell.slot).pit then [.p] else []}

structure Ending where
  affix : B061.Ending
  kit : Bool

def actual (x : Input) : Ending :=
  ⟨replacement x,Retention.perfect (inherited x)⟩

def expected : Number → Ending
  | .sg => ⟨⟨"a","l","ṇ"⟩,false⟩
  | .du => ⟨B061.plain "atus",true⟩
  | .pl => ⟨B061.plain "us",true⟩

private theorem open_final (w : Root) : ¬Retention.FinalCluster w.sounds.tokens := by
  rintro ⟨xs,penult,last,h,_,hv⟩
  have e : w.sounds.tokens.getLast? = some .«ṛ» := by cases w <;> rfl
  rw [h] at e
  have t : last = .«ṛ» := by simpa using e
  subst last
  exact hv (by simp [Retention.vowels])

-- connects: Panini.Certified.AgreementEndings | Panini.Certified.Retention | ending_ground | The selected third-person replacement and the inherited pit test determine two independent features of its grade environment.
theorem ending_ground (x : Input) (h : active x = true) :
    actual x = expected x.cell.number := by
  have hd := (active_iff x).mp h
  have a : Retention.After (inherited x) (fun r => ¬Retention.FinalCluster r.tokens) :=
    ⟨x.prior,x.word.sounds,rfl,open_final x.word⟩
  have k : Retention.perfect (inherited x) = true ↔ Sound.p ∉ (inherited x).markers := by
    rw [Retention.exactPerfect.iff_spec,Retention.perfectSpec]
    exact ⟨fun g => g.2.2.1,fun g => ⟨a,rfl,g,rfl⟩⟩
  rcases x with ⟨w,⟨m,d,p,n⟩,b⟩
  change p = .prathama ∧ m = .lit ∧ d = .para at hd
  rcases hd with ⟨rfl,rfl,rfl⟩
  cases n <;> apply congrArg (Ending.mk _) <;> apply Bool.eq_iff_iff.mpr <;>
    rw [k] <;> simp [inherited,AgreementEndings.Cell.row,AgreementEndings.Cell.slot,
      B061.basic,B061.Ending.pit,B061.plain]

/-! Both grade projections read the same marked replacement and conferred k. -/

def environment (w : Root) (e : Ending) : InitialGrade.Perfect :=
  ⟨.root w.key,⟨w.onset,w.vowel,[]⟩,.lit,
    (if e.affix.leftIt == "ṇ" then ['R'] else []) ++
    (if e.kit then ['k'] else [])⟩

def trial (w : Root) (e : Ending) (v : Text) : InitialGrade.Question :=
  ⟨environment w e,⟨w.onset ++ v,false⟩⟩

def site (w : Root) (e : Ending) (v : Text) : VerbAlternation.Site :=
  let a : VerbAlternation.Suffix :=
    {cls := .ardha, text := e.affix.text.toList, tin := true,
     tag := if e.affix.leftIt == "ṇ" then .nal else .other,
     marks := (if e.affix.leftIt == "ṇ" then [.nn] else []) ++
              (if e.kit then [.k] else [])}
  ⟨w.onset,VrddhiBases.sound w.vowel,[],a,w.onset ++ v,false,true⟩

def rise (w : Root) (e : Ending) := VerbAlternation.lastRun (site w e ['A','r'])
def ordinary (w : Root) (e : Ending) := VerbAlternation.regularRun (site w e ['a','r'])

def special (w : Root) (e : Ending) :=
  let q := trial w e ['a','r']
  InitialGrade.onsetGrade q || InitialGrade.lexGrade q

def brief (w : Root) (e : Ending) :=
  InitialGrade.breakChoice (trial w e ['f'])

theorem rise_ground (w : Root) (n : Number) :
    rise w (expected n) = (n == .sg) := by
  apply Bool.eq_iff_iff.mpr
  rw [rise,VerbAlternation.exactLast.iff_spec,VerbAlternation.Last]
  have g : VerbAlternation.RaisedSite (site w (expected n) ['A','r']) :=
    ⟨['A','r'],by change VerbAlternation.Raised (VrddhiBases.sound w.vowel) _
                  cases w <;> unfold VerbAlternation.Raised <;> decide,rfl⟩
  rw [and_iff_left ⟨rfl,g⟩]
  change VerbAlternation.Marked (site w (expected n) ['A','r']).a ↔ _
  cases n <;> unfold VerbAlternation.Marked <;> simp only [site] <;> decide

theorem ordinary_ground (w : Root) (n : Number) :
    ordinary w (expected n) = (n == .sg) := by
  apply Bool.eq_iff_iff.mpr
  rw [ordinary,VerbAlternation.exactRegular.iff_spec,VerbAlternation.Regular]
  have g : VerbAlternation.Graded (site w (expected n) ['a','r']) :=
    ⟨['a','r'],by change VerbAlternation.Guna (VrddhiBases.sound w.vowel) _
                  cases w <;> unfold VerbAlternation.Guna <;> decide,rfl⟩
  rw [and_iff_left ⟨rfl,g⟩]
  cases n <;> unfold VerbAlternation.Free VerbAlternation.Verbal <;>
    simp only [site] <;> decide

theorem special_ground (w : Root) (n : Number) :
    special w (expected n) = (n != .sg && w != .kr) := by
  apply Bool.eq_iff_iff.mpr
  simp only [special,Bool.or_eq_true,InitialGrade.exactOnsetGrade.iff_spec,
    InitialGrade.exactLexGrade.iff_spec,InitialGrade.OnsetGrade,InitialGrade.LexGrade,
    ← InitialGrade.cluster_iff,InitialGrade.Stronger,InitialGrade.Guna,InitialGrade.Returned]
  cases n <;> cases w <;> decide

theorem brief_ground (w : Root) (n : Number) :
    brief w (expected n) = (n != .sg && [Root.hurt,.split,.fill].contains w) := by
  apply Bool.eq_iff_iff.mpr
  simp only [brief,InitialGrade.exactBreakChoice.iff_spec,InitialGrade.BreakChoice,
    InitialGrade.Stronger,InitialGrade.Guna,InitialGrade.Returned]
  cases n <;> cases w <;> decide

inductive Route where
  | raised | guna | shortened | retained
  deriving DecidableEq

/-- Priority is global to the site. In a weak cell a positive special
grant can survive the loss of regular guṇa. Only its listed subset can
also offer the short alternative. -/
def grades (w : Root) (e : Ending) : List Route :=
  if rise w e then [.raised]
  else if special w e then
    if brief w e then [.guna,.shortened] else [.guna]
  else if ordinary w e then [.guna] else [.retained]

def Permitted (w : Root) (n : Number) : Route → Prop
  | .raised => n = .sg
  | .guna => n ≠ .sg ∧ w ≠ .kr
  | .shortened => n ≠ .sg ∧ w ∈ [.hurt,.split,.fill]
  | .retained => n ≠ .sg ∧ w = .kr

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.InitialGrade | grades_iff | ṇal selects vṛddhi, while in kit forms ordinary guṇa fails and the root's own onset, quantity and entry decide the exceptional alternatives.
theorem grades_iff (w : Root) (n : Number) (r : Route) :
    r ∈ grades w (expected n) ↔ Permitted w n r := by
  rw [grades,rise_ground,special_ground,brief_ground,ordinary_ground]
  cases n <;> cases w <;> cases r <;> unfold Permitted <;> decide

def base (w : Root) (r : Route) : Text :=
  w.onset ++ match r with
    | .raised => ['A','r']
    | .guna => ['a','r']
    | .shortened => ['f']
    | .retained => [VrddhiBases.sound w.vowel]

def edge (s : Text) : Sandhi.Window :=
  let y := Sandhi.basic (initial s)
  ⟨Sandhi.basic .«ṛ»,y,true,[Sandhi.basic .r,y]⟩

def join (b s : Text) :=
  if b.getLast? == some 'f' && Sandhi.beforeVowel Sandhi.yan (edge s)
  then b.dropLast ++ 'r' :: s
  else b ++ s

def exponent : Number → Text
  | .sg => ['a'] | .du => ['a','t','u','s'] | .pl => ['u','s']

def tail (w : Root) (n : Number) (r : Route) :=
  w.onset ++ (match r with
    | .raised => ['A','r']
    | .guna => ['a','r']
    | .shortened | .retained => ['r']) ++ exponent n

private theorem glide (n : Number) :
    Sandhi.beforeVowel Sandhi.yan (edge (exponent n)) = true := by
  rw [Sandhi.exactGlide.iff_spec]
  refine ⟨rfl,Or.inl ?_,.«ṛ»,[Sandhi.basic .r],rfl,by decide,rfl⟩
  cases n <;> decide

theorem contact (w : Root) (n : Number) (r : Route) (h : Permitted w n r) :
    join (base w r) (expected n).affix.text.toList = tail w n r := by
  have t : (expected n).affix.text.toList = exponent n := by cases n <;> rfl
  rw [t,join,glide]
  cases r with
  | retained =>
    have hw : w = .kr := h.2
    subst w
    rfl
  | _ => cases w <;> rfl

def run (x : Input) : List (Route × Text) :=
  if active x then
    let e := actual x
    (grades x.word e).map fun r => (r,join (base x.word r) e.affix.text.toList)
  else []

def Derivation (x : Input) (r : Route) (out : Text) :=
  Domain x ∧ Permitted x.word x.cell.number r ∧ out = tail x.word x.cell.number r

-- connects: Panini.Certified.InitialGrade | Panini.Certified.Sandhi | exact | The chosen grade reaches the surviving vowel of the selected ending. Only retained or newly short ṛ feeds yaṇ.
theorem exact (x : Input) (r : Route) (out : Text) :
    (r,out) ∈ run x ↔ Derivation x r out := by
  by_cases h : active x = true
  · simp only [run,h,if_true,ending_ground x h,List.mem_map,Prod.mk.injEq,
      grades_iff,Derivation,← active_iff,h,true_and]
    constructor
    · rintro ⟨s,k,rfl,rfl⟩
      exact ⟨k,contact _ _ _ k⟩
    · rintro ⟨k,rfl⟩
      exact ⟨r,k,rfl,contact _ _ _ k⟩
  · simp [run,h,Derivation,← active_iff]

def witness (w : Root) (n : Number) : Route :=
  if n == .sg then .raised else if w == .kr then .retained else .guna

theorem progress (x : Input) (h : Domain x) :
    let r := witness x.word x.cell.number
    (r,tail x.word x.cell.number r) ∈ run x := by
  apply (exact _ _ _).mpr
  refine ⟨h,?_,rfl⟩
  cases x.cell.number <;> cases x.word <;> simp [witness,Permitted]

def pass : Pass Input Route Text where
  accepts := Domain
  allows := Derivation
  run := run
  checked := exact
  progress x := by
    constructor
    · intro h
      exact ⟨_,_,(exact _ _ _).mp (progress x h)⟩
    · rintro ⟨_,_,h⟩
      exact h.1

/-- There is no iteration of the grade competition. Each underlying
query terminates, and the final map visits at most two grade choices. -/
theorem bounded (x : Input) : (run x).length ≤ 2 := by
  unfold run
  split
  · simp only [List.length_map,grades]
    split
    · decide
    · split <;> split <;> decide
  · decide

theorem two_iff (x : Input) :
    (run x).length = 2 ↔ Domain x ∧ x.cell.number ≠ .sg ∧
      x.word ∈ [.hurt,.split,.fill] := by
  by_cases h : active x = true
  · simp only [run,h,if_true,ending_ground x h,List.length_map,← active_iff,true_and,
      grades,rise_ground,special_ground,brief_ground,ordinary_ground]
    cases x.cell.number <;> cases x.word <;> decide
  · simp [run,h,← active_iff]

def third (w : Root) (n : Number) : Input := ⟨w,⟨.lit,.para,.prathama,n⟩,[]⟩

theorem contrast :
    run (third .smr .sg) = [(.raised,"smAra".toList)] ∧
    run (third .smr .du) = [(.guna,"smaratus".toList)] ∧
    run (third .kr .du) = [(.retained,"kratus".toList)] ∧
    run (third .scatter .du) = [(.guna,"karatus".toList)] ∧
    run (third .hurt .du) = [(.guna,"Saratus".toList),(.shortened,"Sratus".toList)] ∧
    run (third .fill .pl) = [(.guna,"parus".toList),(.shortened,"prus".toList)] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    (.guna,"smara".toList) ∉ run (third .smr .sg) ∧
    (.retained,"smratus".toList) ∉ run (third .smr .du) ∧
    (.shortened,"kratus".toList) ∉ run (third .scatter .du) ∧
    (.shortened,"Sfatus".toList) ∉ run (third .hurt .du) ∧
    run ⟨.hurt,⟨.lat,.para,.prathama,.du⟩,[]⟩ = [] ∧
    run ⟨.hurt,⟨.lit,.atma,.prathama,.du⟩,[]⟩ = [] ∧
    run ⟨.hurt,⟨.lit,.para,.madhyama,.sg⟩,[]⟩ = [] := by
  decide +kernel

end Panini.Whole.PerfectGrade
