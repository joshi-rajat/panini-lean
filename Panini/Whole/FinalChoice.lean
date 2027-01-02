import Panini.Whole.LostStop
import Panini.Whole.Unknown
import Panini.Whole.HardenStem

/-!
# Competing replacements at a visible root boundary

Three windows use the same principle. An actual proposal at the
current boundary takes precedence over carrying the old material
forward. The complete set of surviving alternatives then feeds the
next boundary test. The sections on sigmatic contact and on root
endings below state their own input and output conventions.

## Niṣṭhā from the taught suffix to the surviving junction

This is the direct-contact window of 8.2.42–61. The analyzed root has a
dictionary identity, the current sounds in SLP1 and any earlier marker
assignments. Its class and ordinal, when supplied, use the recension in
Certified.ConsonantChoice at 44. Zero means no lvādi claim. Preverbs
are those of this occurrence, nearest last. Meanings, roles, nañ and
register belong to this same construction. Neither argument structure
nor the presence of iṭ is inferred from spelling. Intervening material
excludes this window, including the fixed unaugmented expressions.

We check the identity and the entire teaching form of the proposed suffix.
The c of pac and añc may still be present. In that case 8.2.30 sees the
original t even if 48 or 52 later replaces it. Assume all other earlier
root edits complete. This differs from the d-only family of Whole.LostStop
and the derivation of the two vid readings in Whole.EndKnown.

A complete nipātana takes precedence over ordinary editing of its parts,
in particular the Vedic expressions with sad and und. At a productive
junction retain t under 57–59 even when 42 or 43 offered n. Otherwise
combine the direct prescriptions, including the alternatives of 54 and
56. Equivalent grants are recorded once. With none, the input t remains.
We assume coherent lexical analyses, without independent exceptions.
The program keeps all positive proposals in a tier even on artificially
inconsistent inputs.

Whole lexical stems are in IAST as in Certified.ConsonantChoice and
include any stipulated preverb or nañ. The productive result in SLP1
covers only the root and suffix, with dt devoiced to tt. No affix
selection, prefix sandhi, retroflexion, further changes or inflection.

* [Kāśikā, 8.2](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/)
  See also the readings at Certified.FinalConsonants.prescription and
  Batch.B188.vedicForms for the ordinary and Vedic sad contrast.
* [Direct contact before later changes](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.30.htm)
* [The lexical fragment](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.59.htm)
* [Devoicing](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm)
-/

namespace Panini.Whole.FinalChoice
open Batch Certified FinalConsonants Derivation
open B187 (Sounds)
open B188 (Nistha)

structure Input where
  key : String
  lead : Sounds
  last : Char
  affix : Labels.Affix := .kta
  citation : List B008.Phone := LostStop.taught .kta
  gap : Sounds := []
  preverbs : List String := []
  markers : Sounds := []
  meanings : List Feature := []
  gana : Nat := 0
  number : Nat := 0
  negative : Bool := false
  vedic : Bool := false
  deferredDebt : Bool := false

def Direct (x : Input) :=
  x.gap = [] ∧
    ((x.affix = .kta ∧ x.citation = LostStop.taught .kta) ∨
     (x.affix = .ktavatu ∧ x.citation = LostStop.taught .ktavatu))

def ready (x : Input) :=
  x.gap.isEmpty && PronounScope.tagged .nistha x.affix &&
    decide (LostStop.scan x.citation = LostStop.expected (LostStop.kind x.affix))

theorem ready_iff (x : Input) : ready x = true ↔ Direct x := by
  simp only [ready,Bool.and_eq_true,PronounScope.exactNistha.iff_spec,
    decide_eq_true_eq,LostStop.scan_iff]
  cases a : x.affix <;> simp [Direct,a,PronounScope.nisthaPair,LostStop.kind]

def heard (x : Input) := (Markers.spell (Markers.audible (LostStop.scan x.citation))).toList

def underlying (x : Input) : B187.Ending :=
  if x.affix = .ktavatu then .ktavatu else .kta

def changeC (x : Input) :=
  x.last == 'c' && ["pac","aYc"].contains x.key &&
    ConsonantChoice.cu
      {x := .c, right := (heard x).map LostStop.sound, padaEnd := false, out := .k}

def site (x : Input) : Frame :=
  {key := x.key, lead := x.lead, last := if changeC x then 'k' else x.last,
   ending := LostStop.ending (heard x), intervening := x.gap,
   preverbs := x.preverbs, markers := x.markers, meanings := x.meanings}

def prepared (x : Input) : Frame :=
  {key := x.key, lead := x.lead,
   last := if x.last = 'c' ∧ (x.key = "pac" ∨ x.key = "aYc") then 'k' else x.last,
   ending := underlying x, preverbs := x.preverbs, markers := x.markers, meanings := x.meanings}

theorem exposure (x : Input) (d : Direct x) :
    ∃ rest, heard x = 't' :: rest ∧ LostStop.ending (heard x) = underlying x := by
  rcases d.2 with ⟨k,t⟩|⟨k,t⟩
  · rw [heard,t,underlying,k]
    exact ⟨['a'],rfl,rfl⟩
  · rw [heard,t,underlying,k]
    exact ⟨['a','v','a','t'],rfl,rfl⟩

-- connects: Panini.Certified.PronounScope | Panini.Certified.ConsonantChoice | prepared_iff | The t exposed by a recognized niṣṭhā gives c its velar environment before any later suffix replacement.
theorem prepared_iff (x : Input) (h : ready x = true) : site x = prepared x := by
  have d := (ready_iff x).mp h
  obtain ⟨rest,e,k⟩ := exposure x d
  have cu : ConsonantChoice.cu
      {x := .c,right := (heard x).map LostStop.sound,padaEnd := false,out := .k} = true := by
    rw [ConsonantChoice.exactCu.iff_spec,e]
    exact ⟨.inr ⟨.t,rest.map LostStop.sound,rfl,(ConsonantChoice.jhal_iff .t).mp rfl⟩,
      (ConsonantChoice.velarize_iff ..).mp rfl⟩
  simp [site,prepared,changeC,cu,k,d.1]

/-! ## Productive junctions -/

def entry (x : Input) (f : Frame) : ConsonantChoice.Entry :=
  {gana := x.gana, number := x.number, out := .n,
   ending := match f.ending with
     | .kta => .kta | .ktavatu => .ktavatu | .other => .other}

def suffix (f : Frame) : Nistha :=
  if f.ending = .ktavatu then .ktavatu else .kta

def classForms (x : Input) (f : Frame) :=
  if f.intervening.isEmpty && ConsonantChoice.lvadi (entry x f) then
    [realize f (suffix f) 'n'] else []

def InClass (x : Input) (f : Frame) (w : Sounds) :=
  x.gana = 9 ∧ 16 ≤ x.number ∧ x.number ≤ 39 ∧ f.intervening = [] ∧
  ((f.ending = .kta ∧ contactForm f w 'n' ['a']) ∨
   (f.ending = .ktavatu ∧ contactForm f w 'n' ['a','v','a','t']))

theorem class_iff (x : Input) (f : Frame) (w : Sounds) :
    w ∈ classForms x f ↔ InClass x f w := by
  cases e : f.ending <;>
    simp [classForms,List.mem_ite_nil_right,ConsonantChoice.exactLvadi.iff_spec,
      ConsonantChoice.LvadiSpec,entry,e,suffix,InClass,eq_comm (a := w),
      contact_iff,B188.Nistha.tail,and_comm,and_left_comm,and_assoc]

private theorem by_rule {id : String} {r : NRule}
    (proof : RuleExact id (test (operations r)) (prescription r))
    (f : Frame) (w : Sounds) :
    w ∈ operations r f ↔ prescription r ⟨f,w⟩ :=
  (test_iff (operations r) ⟨f,w⟩).symm.trans (proof.iff_spec _)

def offered (x : Input) (f : Frame) :=
  operations .contact f ++ operations .cluster f ++ classForms x f ++
  operations .oMarker f ++ operations .kshi f ++ operations .shyai f ++
  operations .anc f ++ operations .div f ++ operations .va f ++
  operations .shush f ++ operations .pac f ++ operations .kshai f ++
  operations .styai f ++ operations .optional f

def Offered (x : Input) (f : Frame) (w : Sounds) :=
  let q := Proposal.mk f w
  prescription .contact q ∨ prescription .cluster q ∨ InClass x f w ∨
  prescription .oMarker q ∨ prescription .kshi q ∨ prescription .shyai q ∨
  prescription .anc q ∨ prescription .div q ∨ prescription .va q ∨
  prescription .shush q ∨ prescription .pac q ∨ prescription .kshai q ∨
  prescription .styai q ∨ prescription .optional q

theorem offered_iff (x : Input) (f : Frame) (w : Sounds) :
    w ∈ offered x f ↔ Offered x f w := by
  simp only [offered,List.mem_append,by_rule exactContact,by_rule exactCluster,class_iff,
    by_rule exactMarker,by_rule exactKshi,by_rule exactShyai,by_rule exactAnc,
    by_rule exactDiv,by_rule exactVa,by_rule exactShush,by_rule exactPac,
    by_rule exactKshai,by_rule exactStyai,by_rule exactOptional,Offered,or_assoc]

def veto (f : Frame) :=
  operations .block f ++ operations .vitta f ++ operations .bhitta f

def Protected (f : Frame) (w : Sounds) :=
  prescription .block ⟨f,w⟩ ∨ prescription .vitta ⟨f,w⟩ ∨ prescription .bhitta ⟨f,w⟩

theorem veto_iff (f : Frame) (w : Sounds) :
    w ∈ veto f ↔ Protected f w := by
  simp only [veto,List.mem_append,by_rule exactProhibition,by_rule exactVitta,
    by_rule exactBhitta,Protected,or_assoc]

/-- Precedence checks all alternatives at the higher tier. A failure
on the particular lower output is insufficient to authorize it. -/
def prefer {α : Type} (high low : List α) :=
  if high.isEmpty then low else high

theorem prefer_iff {α : Type} {high low : List α} {P Q : α → Prop}
    (hp : ∀ a, a ∈ high ↔ P a) (hq : ∀ a, a ∈ low ↔ Q a) (a : α) :
    a ∈ prefer high low ↔ P a ∨ ((¬ ∃ b, P b) ∧ Q a) := by
  have empty : high.isEmpty = true ↔ ¬ ∃ b, P b := by
    simp only [List.isEmpty_iff,List.eq_nil_iff_forall_not_mem,hp,not_exists]
  by_cases ex : ∃ b, P b
  · simp [prefer,empty,ex,hp]
  · simp [prefer,empty,ex,hq,show ¬ P a from fun h => ex ⟨_,h⟩]

def joins (x : Input) (f : Frame) :=
  prefer (veto f) (prefer (offered x f) [realize f (suffix f) 't'])

def Joined (x : Input) (f : Frame) (w : Sounds) :=
  Protected f w ∨ ((¬ ∃ z, Protected f z) ∧
    (Offered x f w ∨ ((¬ ∃ z, Offered x f z) ∧
      w = f.lead ++ f.last :: 't' :: (suffix f).tail.toList)))

theorem joins_iff (x : Input) (f : Frame) (w : Sounds) :
    w ∈ joins x f ↔ Joined x f w := by
  have stays (z : Sounds) : z ∈ [realize f (suffix f) 't'] ↔
      z = f.lead ++ f.last :: 't' :: (suffix f).tail.toList := by
    simp [realize]
  exact prefer_iff (veto_iff f) (prefer_iff (offered_iff x f) stays) w

/-! ## Fixed stems

Use a single lexical key at both tiers, especially for und, where
the optional junction would otherwise still be available. The two ṛ
entries carry sense labels. As with the vid keys in FinalConsonants,
the unqualified strings below denote the stipulated dictionary entries. -/

def radical : String → ConsonantChoice.Radical
  | "Pal" => .phal | "kzIb" => .ksib | "kfS" => .krs | "lAG" => .lagh
  | "f.gati" => .rMotion | "f.gatiprApaRa" => .rAttain
  | "sad" => .sad | "und" => .und | "tvar" => .tvar | "turvI" => .turvi
  | "sf" => .sr | "gUrI" => .guri | _ => .other

def lexical (x : Input) (f : Frame) (w : String) : ConsonantChoice.Lexical :=
  {root := radical f.key,preverbs := f.preverbs,negative := x.negative,
   vedic := x.vedic,deferredDebt := x.deferredDebt,out := w,
   ending := (entry x f).ending}

def citations :=
  ["phulla","phullavat","kṣība","kṛśa","ullāgha","ṛṇa",
   "nasatta","anutta","niṣatta","pratūrta","sūrta","gūrta"]

open ConsonantChoice in
def listed (x : Input) (f : Frame) :=
  citations.filter fun w =>
    let q := lexical x f w
    fixed q || debt q || vedic q

open ConsonantChoice in
def Listed (x : Input) (f : Frame) (w : String) :=
  let q := lexical x f w
  FixedSpec q ∨ DebtSpec q ∨ VedicSpec q

open ConsonantChoice in
private theorem inventory (q : Lexical)
    (h : FixedSpec q ∨ DebtSpec q ∨ VedicSpec q) : q.out ∈ citations := by
  rcases h with h|⟨_,_,_,e⟩|⟨_,_,h⟩
  · rcases h with ⟨_,h⟩|⟨_,_,_,e⟩
    · rcases h with ⟨_,⟨_,e⟩|⟨_,e⟩⟩|⟨_,⟨_,e⟩|⟨_,e⟩⟩ <;> rw [e] <;> decide
    · rw [e]
      decide
  · rw [e]
    decide
  · rcases h with ⟨_,_,⟨_,e⟩|⟨_,e⟩⟩|⟨_,⟨_,_,e⟩|⟨_,_,e⟩|⟨_,_,e⟩|⟨_,_,e⟩⟩ <;>
      rw [e] <;> decide

open ConsonantChoice in
theorem listed_iff (x : Input) (f : Frame) (w : String) :
    w ∈ listed x f ↔ Listed x f w := by
  simp only [listed,List.mem_filter,Bool.or_eq_true,exactFixed.iff_spec,
    exactDebt.iff_spec,exactVedic.iff_spec,or_assoc,Listed]
  exact and_iff_right_of_imp (inventory (lexical x f w))

/-! ## Devoicing reads the winning sounds

Only inspect the root-final d and an immediately following t. The
left and right strings can have arbitrary lengths. -/

def seam (n : Nat) (w l r : Sounds) := l.length = n ∧ w = l ++ 'd' :: 't' :: r

def Heard (n : Nat) (w z : Sounds) :=
  (∃ l r, seam n w l r ∧ z = l ++ 't' :: 't' :: r) ∨
  ((¬ ∃ l r, seam n w l r) ∧ z = w)

def hard (rest : Sounds) : ConsonantChoice.Contact :=
  {x := .d,right := .t :: rest.map LostStop.sound,padaEnd := false,out := .t}

def pronounce (n : Nat) (w : Sounds) :=
  match w.drop n with
  | 'd' :: 't' :: r =>
    if ConsonantChoice.hardContact (hard r) then w.take n ++ 't' :: 't' :: r else w
  | _ => w

theorem seam_iff (n : Nat) (w l r : Sounds) :
    seam n w l r ↔ w.take n = l ∧ w.drop n = 'd' :: 't' :: r := by
  constructor
  · rintro ⟨rfl,rfl⟩
    simp
  · rintro ⟨rfl,e⟩
    have h : n ≤ w.length := by
      have k := congrArg List.length e
      simp only [List.length_drop,List.length_cons] at k
      omega
    exact ⟨by rw [List.length_take,Nat.min_eq_left h],by rw [← e,List.take_append_drop]⟩

theorem heard_iff (n : Nat) (w z : Sounds) :
    pronounce n w = z ↔ Heard n w z := by
  have change (r : Sounds) : ConsonantChoice.hardContact (hard r) = true := by
    rw [ConsonantChoice.exactHard.iff_spec]
    exact ⟨⟨.t,r.map LostStop.sound,rfl,by decide⟩,(ConsonantChoice.car_iff ..).mp rfl⟩
  simp only [Heard,seam_iff,exists_and_left,exists_eq_right,← and_assoc]
  unfold pronounce
  split
  · rename_i r e
    simp [e,change,eq_comm (a := z),and_assoc]
  · rename_i h
    have no (r : Sounds) : w.drop n ≠ 'd' :: 't' :: r := h r
    simp [no,eq_comm (a := z)]

inductive Result where
  | fixed (iast : String)
  | junction (slp : Sounds)
  deriving DecidableEq

def Whole (x : Input) (f : Frame) (y : Result) :=
  ∃ w, Listed x f w ∧ y = .fixed w

def Productive (x : Input) (f : Frame) (y : Result) :=
  ∃ w z, Joined x f w ∧ Heard f.lead.length w z ∧ y = .junction z

def Outcome (x : Input) (f : Frame) (y : Result) :=
  Whole x f y ∨ ((¬ ∃ z, Whole x f z) ∧ Productive x f y)

def resolve (x : Input) (f : Frame) :=
  prefer ((listed x f).map Result.fixed)
    ((joins x f).map fun w => Result.junction (pronounce f.lead.length w))

theorem resolve_iff (x : Input) (f : Frame) (y : Result) :
    y ∈ resolve x f ↔ Outcome x f y := by
  apply prefer_iff
  · intro z
    simp only [List.mem_map,listed_iff,Whole,eq_comm (a := z)]
  · intro z
    simp only [List.mem_map,joins_iff,Productive,← heard_iff,eq_comm (a := z)]
    constructor
    · rintro ⟨w,h,e⟩
      exact ⟨w,_,h,rfl,e⟩
    · rintro ⟨w,b,h,rfl,e⟩
      exact ⟨w,h,e⟩

def run (x : Input) : List Result :=
  if ready x then Unknown.unique (resolve x (site x)) else []

def Derives (x : Input) (y : Result) :=
  Direct x ∧ Outcome x (prepared x) y

-- connects: Panini.Certified.FinalConsonants | Panini.Certified.ConsonantChoice | sound_complete | The fixed Vedic stems displace ordinary nasal and optional grants while a productive retention exposes dt for devoicing.
-- connects: Panini.Certified.PronounScope | Panini.Certified.FinalConsonants | sound_complete | Only the two recognized teaching forms can deliver their actual suffix to the direct junction and its lexical prohibitions.
theorem sound_complete (x : Input) (y : Result) : y ∈ run x ↔ Derives x y := by
  by_cases r : ready x = true
  · rw [run,if_pos r,Unknown.mem_unique,prepared_iff x r,resolve_iff,
      Derives,and_iff_right ((ready_iff x).mp r)]
  · simp [run,r,Derives,← ready_iff]

theorem distinct (x : Input) : (run x).Nodup := by
  unfold run
  split
  · exact Unknown.nodup _
  · exact List.nodup_nil

private theorem retains {α : Type} (high low : List α) (h : low ≠ []) :
    prefer high low ≠ [] := by
  cases high
  · exact h
  · exact List.cons_ne_nil _ _

/-- A recognized direct contact always has a continuation, including
the cases in which no special replacement is prescribed. -/
theorem progress (x : Input) : run x ≠ [] ↔ Direct x := by
  constructor
  · intro h
    obtain ⟨y,m⟩ := List.exists_mem_of_ne_nil _ h
    exact ((sound_complete ..).mp m).1
  · intro d
    have r := (ready_iff x).mpr d
    have live : joins x (site x) ≠ [] :=
      retains _ _ (retains _ _ (List.cons_ne_nil _ _))
    have survives : resolve x (site x) ≠ [] :=
      retains _ _ (by simpa using live)
    obtain ⟨y,m⟩ := List.exists_mem_of_ne_nil _ survives
    exact List.ne_nil_of_mem (show y ∈ run x by rw [run,if_pos r,Unknown.mem_unique]; exact m)

theorem finality (x : Input) (w : String) (h : Listed x (prepared x) w) (z : Sounds) :
    Result.junction z ∉ run x := by
  intro hz
  obtain ⟨_,a|b⟩ := (sound_complete ..).mp hz
  · obtain ⟨_,_,e⟩ := a
    contradiction
  · exact b.1 ⟨_,w,h,rfl⟩

/-! ## Recover the lexical reading of bhid

The ordinary contact licenses nn independently of the semantic list.
The recognized kta may nevertheless realize tt, and that realization
recovers both a positive and a negative condition on the meaning. -/

def bhid (ms : List Feature) : Input :=
  {key := "Bid",lead := ['B','i'],last := 'd',meanings := ms}

def Piece (ms : List Feature) := Feature.fragment ∈ ms ∧ Feature.splitting ∉ ms

theorem bhid_choice (ms : List Feature) (w : Sounds) :
    Result.junction w ∈ run (bhid ms) ↔
      (Piece ms ∧ w = "Bitta".toList) ∨ (¬ Piece ms ∧ w = "Binna".toList) := by
  let x := bhid ms
  let f := prepared x
  have kept (v : Sounds) : Protected f v ↔ Piece ms ∧ v = "Bidta".toList := by
    simp [Protected,prescription,authorized,f,x,prepared,underlying,bhid,
      Piece,contactForm,and_assoc]
  have usual (v : Sounds) : Offered x f v ↔ v = "Binna".toList := by
    simp [Offered,prescription,authorized,InClass,f,x,prepared,underlying,bhid,contactForm]
  have none (z : Result) : ¬ Whole x f z := by
    simp [Whole,Listed,ConsonantChoice.FixedSpec,ConsonantChoice.DebtSpec,
      ConsonantChoice.VedicSpec,lexical,f,x,prepared,bhid,radical]
  have joined (v : Sounds) : Joined x f v ↔
      (Piece ms ∧ v = "Bidta".toList) ∨ (¬ Piece ms ∧ v = "Binna".toList) := by
    simp [Joined,kept,usual]
  have dt : pronounce f.lead.length "Bidta".toList = "Bitta".toList :=
    (heard_iff ..).mpr (.inl ⟨['B','i'],['a'],⟨rfl,rfl⟩,rfl⟩)
  have nn : pronounce f.lead.length "Binna".toList = "Binna".toList := rfl
  rw [sound_complete]
  change Direct x ∧ Outcome x f _ ↔ _
  have d : Direct x := ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  simp only [d,true_and,Outcome,none,not_exists,not_false_eq_true,implies_true,
    false_or,Productive,joined,← heard_iff,Result.junction.injEq,exists_eq_left']
  simp at dt nn
  by_cases p : Piece ms <;> simp [p,dt,nn,eq_comm (a := w)]

/-! ## Whole-list controls

Compare the local examples at 45, 47–50, 52–55, 59 and 61, including
direct contact as a precondition. The productive bodies omit preverbs.
The stem akna still awaits later voicing before the nasal. -/

private def active (x : Input) :=
  {x with affix := .ktavatu, citation := LostStop.taught .ktavatu}

private def cook : Input := {key := "pac",lead := ['p','a'],last := 'c'}

theorem contact_controls :
    run cook = [.junction "pakva".toList] ∧
    run (active cook) = [.junction "pakvavat".toList] ∧
    run {cook with gap := ['i']} = [] ∧
    run {cook with affix := .other} = [] ∧
    run {cook with citation := [LostStop.t,B008.oral .a]} = [] ∧
    run {cook with affix := .ktavatu} = [] := by decide

theorem conditions :
    run {key := "lasj",lead := ['l','a'],last := 'g',markers := ['o']} =
      [.junction "lagna".toList] ∧
    run {key := "SyE",lead := ['S'],last := 'I',meanings := [.disease]} =
      [.junction "SIna".toList] ∧
    run {key := "SyE",lead := ['S'],last := 'I',meanings := [.disease,.tactile]} =
      [.junction "SIta".toList] ∧
    run {key := "aYc",lead := ['a'],last := 'c'} = [.junction "akna".toList] ∧
    run {key := "aYc",lead := ['a'],last := 'c',meanings := [.source]} =
      [.junction "akta".toList] := by decide

theorem roles :
    run {key := "div",lead := ['d','y'],last := 'U',preverbs := ["pari"]} =
      [.junction "dyUna".toList] ∧
    run {key := "div",lead := ['d','y'],last := 'U',meanings := [.aimingToWin]} =
      [.junction "dyUta".toList] ∧
    run {key := "vA",lead := ['v'],last := 'A',preverbs := ["nis"],meanings := [.windInstrument]} =
      [.junction "vAna".toList] ∧
    run {key := "vA",lead := ['v'],last := 'A',preverbs := ["nis"],meanings := [.windBearer]} =
      [.junction "vAta".toList] := by decide

theorem alternatives :
    run {key := "kzE",lead := ['k','z'],last := 'A'} = [.junction "kzAma".toList] ∧
    run (active {key := "styE",lead := ['s','t'],last := 'I',preverbs := ["pra"]}) =
      [.junction "stImavat".toList,.junction "stItavat".toList] ∧
    run (bhid [.fragment]) = [.junction "Bitta".toList] ∧
    run (bhid [.fragment,.splitting]) = [.junction "Binna".toList] ∧
    run (active (bhid [.fragment])) = [.junction "Binnavat".toList] := by decide

private def wet : Input :=
  {key := "und",lead := ['u'],last := 'd',negative := true,vedic := true}

theorem overrides :
    run (active {key := "Pal",lead := ['P','a'],last := 'l'}) = [.fixed "phullavat"] ∧
    run {key := "lAG",lead := ['l','A'],last := 'G',preverbs := ["ud"]} =
      [.fixed "ullāgha"] ∧
    operations .contact (site wet) = ["unna".toList] ∧
    operations .optional (site wet) = ["unna".toList,"udta".toList] ∧
    run wet = [.fixed "anutta"] ∧
    run {wet with vedic := false} = [.junction "unna".toList,.junction "utta".toList] ∧
    run {key := "sad",lead := ['s','a'],last := 'd',vedic := true,preverbs := ["ni"]} =
      [.fixed "niṣatta"] := by decide

/-! ## From the surviving suffix onset to the two adjacent consonants

Use an internal, non-niṣṭhā contact after a visible aṅga. The suffix
starts with a phone, with or without a separate s immediately before
it. The s is either sic or another morph. We exclude iṭ and īṭ here.
After the applicable sic losses, the surviving onset determines both
the aspiration of d in reduplicated dadh and the treatment of h. The
two tests concern disjoint final sounds. We keep the copy with its
root. DA denotes dadhāti and Ah denotes āh for brū. A changed root
boundary is then submitted to 40 and 41 in order.

This window projects 25–27, 31–35, 38, 40 and 41. As in B187 the
result is intermediate SLP1. Assume the other operations, including
the general 37 if needed, already accounted for or inapplicable at
this locus. No later assimilation or claim about tense selection.
See the readings in Certified.FinalConsonants and Kāśikā on
[āh](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.35.htm)
and [dadh](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.38.htm).
-/

namespace Suffix
open B186 (Phone Form SOrigin)
open B187 (Joint)

structure Contact where
  lead : Form
  last : Phone
  root : String
  doubled : Bool := false
  inserted : Option SOrigin := none
  first : Phone
  rest : Form := []

def spell : Phone → Char
  | .basic sym => B175.code sym
  | .«ā» => 'A' | .«ī» => 'I' | .«ū» => 'U' | .«ṝ» => 'F'

def dropProbe (x : Contact) (s : SOrigin) : Proposal Sigmatic Form :=
  ⟨⟨.anga x.lead x.last,s,.suffix x.first x.rest⟩,
    (x.lead ++ [x.last]) ++ x.first :: x.rest⟩

def cut (x : Contact) (s : SOrigin) :=
  let q := dropProbe x s
  test (dropS .dh) q || test (dropS .between) q || test (dropS .short) q

def Erased (x : Contact) (s : SOrigin) :=
  s = .sic ∧ (x.first = .basic .dh ∨
    (x.last.base ∈ decode .jh 14 ∧ x.first.base ∈ decode .jh 14) ∨
    (∃ sym, x.last = .basic sym ∧ sym ∈ decode .a 2 ∧ x.first.base ∈ decode .jh 14))

theorem cut_iff (x : Contact) (s : SOrigin) : cut x s = true ↔ Erased x s := by
  simp only [cut,Bool.or_eq_true,exactDh.iff_spec,exactBetween.iff_spec,exactShort.iff_spec]
  simp [dropProbe,lossSpec,environment,B186.Before.sounds,B186.After.sounds,
    Erased,or_assoc,← and_or_left,and_assoc]

def right (x : Contact) : Form :=
  match x.inserted with
  | none => x.first :: x.rest
  | some s => if cut x s then x.first :: x.rest else .basic .s :: x.first :: x.rest

def SuffixForm (x : Contact) (r : Form) :=
  (x.inserted = none ∧ r = x.first :: x.rest) ∨
  (∃ s, x.inserted = some s ∧
    ((Erased x s ∧ r = x.first :: x.rest) ∨
     (¬ Erased x s ∧ r = .basic .s :: x.first :: x.rest)))

theorem right_iff (x : Contact) (r : Form) : SuffixForm x r ↔ r = right x := by
  cases h : x.inserted with
  | none => simp [SuffixForm,right,h]
  | some s => by_cases k : Erased x s <;> simp [SuffixForm,right,h,cut_iff,k]

def shift (x : Contact) (r : Form) : ConsonantChoice.Shift :=
  {x := .d,rest := [.a,x.last.base],right := r.map Phone.base,
   underlyingRoot := if x.root = "DA" then "dhā" else x.root,
   doubled := x.doubled,out := .dh}

def copy (x : Contact) (r : Form) :=
  if x.lead == [.basic .d,.basic .a] && x.root == "DA" &&
    ConsonantChoice.doubledDha (shift x r) then ['D','a'] else x.lead.map spell

def Aspirated (x : Contact) (r : Form) :=
  x.lead = [.basic .d,.basic .a] ∧ x.root = "DA" ∧ x.doubled = true ∧
  x.last.base = .dh ∧
  (ConsonantChoice.BeforeS (r.map Phone.base) ∨
   ∃ sym cs, r.map Phone.base = sym :: cs ∧ (sym = .t ∨ sym = .th))

def CopyForm (x : Contact) (r : Form) (l : Sounds) :=
  (Aspirated x r ∧ l = ['D','a']) ∨ (¬ Aspirated x r ∧ l = x.lead.map spell)

theorem copy_iff (x : Contact) (r : Form) (l : Sounds) :
    CopyForm x r l ↔ l = copy x r := by
  have trigger :
      (x.lead == [.basic .d,.basic .a] && x.root == "DA" &&
        ConsonantChoice.doubledDha (shift x r)) = true ↔ Aspirated x r := by
    by_cases a : x.root = "DA" <;>
      simp [ConsonantChoice.exactDoubledDha.iff_spec,ConsonantChoice.DoubledDhaSpec,
        Aspirated,a,shift,and_assoc]
  by_cases h : Aspirated x r <;> simp [CopyForm,copy,trigger,h]

def locus (x : Contact) (l : Sounds) (r : Form) : Site :=
  ⟨⟨l,spell x.last,r.map spell⟩,some x.root,false⟩

def attempt (s : Site) (c : Char) :=
  let q := Proposal.mk s (rewriteAt s.x c)
  test (hActions .ordinary) q || test (hActions .fromD) q ||
  test (hActions .choice) q || test (hActions .nah) q || test (hActions .ah) q

def ChangedH (s : Site) (c : Char) :=
  let q := Proposal.mk s (s.x.lead ++ c :: s.x.right)
  hSpec .ordinary q ∨ hSpec .fromD q ∨ hSpec .choice q ∨ hSpec .nah q ∨ hSpec .ah q

def changes (s : Site) := ['Q','G','D','T'].filter (attempt s)

theorem changes_iff (s : Site) (c : Char) : c ∈ changes s ↔ ChangedH s c := by
  simp only [changes,List.mem_filter,attempt,Bool.or_eq_true,exactH.iff_spec,
    exactFromD.iff_spec,exactChoice.iff_spec,exactNah.iff_spec,exactAh.iff_spec,or_assoc]
  change (c ∈ ['Q','G','D','T'] ∧ ChangedH s c) ↔ _
  apply and_iff_right_of_imp
  intro h
  simp only [ChangedH,hSpec,List.append_cancel_left_eq,List.cons.injEq,
    and_true] at h
  rcases h with ⟨_,_,_,e⟩|⟨_,_,_,e⟩|⟨_,_,_,e|e⟩|⟨_,_,_,e⟩|⟨_,_,_,e⟩ <;>
    rw [e] <;> decide

def Step {α : Type} (P : α → Prop) (old z : α) :=
  P z ∨ ((¬ ∃ y, P y) ∧ z = old)

private theorem step_iff {α : Type} {P : α → Prop} {xs : List α}
    (h : ∀ a, a ∈ xs ↔ P a) (old z : α) :
    z ∈ prefer xs [old] ↔ Step P old z :=
  prefer_iff h (fun _ => List.mem_singleton) z

def replace (s : Site) (c : Char) : Site := {s with x := {s.x with last := c}}

def pairs (s : Site) :=
  (prefer (changes s) [s.x.last]).flatMap fun c =>
    let u := replace s c
    (prefer (dentalActions u) [u.x]).flatMap fun j =>
      prefer (kActions j) [j]

def Paired (s : Site) (z : Joint) :=
  ∃ c, Step (ChangedH s) s.x.last c ∧
    ∃ j, Step (fun y => dentalSpec ⟨replace s c,y⟩) (replace s c).x j ∧
      Step (fun y => kSpec ⟨j,y⟩) j z

theorem pairs_iff (s : Site) (z : Joint) : z ∈ pairs s ↔ Paired s z := by
  have d (t : Site) (j : Joint) : j ∈ dentalActions t ↔ dentalSpec ⟨t,j⟩ :=
    (test_iff dentalActions ⟨t,j⟩).symm.trans (exactDental.iff_spec _)
  have k (t j : Joint) : j ∈ kActions t ↔ kSpec ⟨t,j⟩ :=
    (test_iff kActions ⟨t,j⟩).symm.trans (exactBeforeS.iff_spec _)
  simp only [pairs,List.mem_flatMap,step_iff (changes_iff _),step_iff (d _),
    step_iff (k _),Paired]

def run (x : Contact) := pairs (locus x (copy x (right x)) (right x))

def Derives (x : Contact) (z : Joint) :=
  ∃ r l, SuffixForm x r ∧ CopyForm x r l ∧ Paired (locus x l r) z

-- connects: Panini.Certified.FinalConsonants | Panini.Certified.ConsonantChoice | contact_iff | Removing a sic exposes the actual onset to the copy test and the two later consonant edits.
theorem contact_iff (x : Contact) (z : Joint) : z ∈ run x ↔ Derives x z := by
  rw [run,pairs_iff]
  simp only [Derives,right_iff,copy_iff]
  constructor
  · exact fun h => ⟨_,_,rfl,rfl,h⟩
  · rintro ⟨_,_,rfl,rfl,h⟩
    exact h

private def longA : Contact :=
  {lead := [.basic .y],last := .«ā»,root := "yA",inserted := some .sic,
   first := .basic .dh,rest := [.basic .v,.basic .a]}

private def lick : Contact :=
  {lead := [.basic .l,.basic .e],last := .basic .h,root := "lih",
   inserted := some .sic,first := .basic .dh}

private def copyD : Contact :=
  {lead := [.basic .d,.basic .a],last := .basic .dh,root := "DA",
   first := .basic .t,doubled := true}

theorem sigmatic :
    run longA = [⟨['y'],'A',['D','v','a']⟩] ∧
    run {longA with inserted := some .other} = [⟨['y'],'A',['s','D','v','a']⟩] ∧
    run lick = [⟨['l','e'],'Q',['D']⟩] ∧
    run {lick with inserted := some .other} = [⟨['l','e'],'k',['s','D']⟩] := by decide

theorem dentals :
    run copyD = [⟨['D','a'],'D',['t']⟩] ∧
    run {copyD with doubled := false, root := "dadh"} = [⟨['d','a'],'D',['D']⟩] ∧
    run {lead := [.«ā»],last := .basic .h,root := "Ah",first := .basic .th,rest := [.basic .a]} =
      [⟨['A'],'T',['T','a']⟩] ∧
    run {lick with inserted := none,first := .basic .th} = [⟨['l','e'],'Q',['D']⟩] := by decide

end Suffix

/-! ## Final replacements and vowel length

The remaining projection focuses on a vowel and the last sound of
its base. A root key records that the base is a root ending exactly
here. Like Batch.B188.shWindow we take the two outputs for pada-final
naś before jaś. For m the two conditions may overlap, giving only one
n. At an internal boundary the next actual sound matters, including
any augmentation. In the length test the sequence after the focus
runs to the end of that same root, including its updated last segment.
A veto under 79 applies to 77 alone, leaving 76 and 78 independent.

Use the ordinary sound classes and the differentiated focal vowel
of Certified.ConsonantChoice. Other final changes, including the
special inventory of kvin roots, are assumed resolved or inapplicable.
Results are before further contact or pause. Examples with combined
features test this projection on synthetic inputs.
* [naś](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.63.htm)
* [Kāśikā on m and the r/v environments](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/)
-/

namespace Edge
open ConsonantChoice
open WordEndings (Vocalic)
open Suffix (Step step_iff)

structure Base where
  root : Option String
  left : List Sound := []
  focus : Vocalic
  gap : List Sound := []
  last : Sound
  pada : Bool := false
  right : List Sound := []
  bha : Bool := false

def point (b : Base) (old z : Sound) : ConsonantChoice.Contact :=
  {x := old,root := b.root,right := b.right,padaEnd := b.pada,out := z}

def first (b : Base) :=
  [Sound.kh,.«ṣ»,.n].filter fun z =>
    let q := point b b.last z
    disappear q || endM q || internalM q

def Changes (b : Base) (z : Sound) :=
  let q := point b b.last z
  DisappearSpec q ∨ EndMSpec q ∨ InternalMSpec q

theorem first_iff (b : Base) (z : Sound) : z ∈ first b ↔ Changes b z := by
  simp only [first,List.mem_filter,Bool.or_eq_true,exactDisappear.iff_spec,
    exactEndM.iff_spec,exactInternalM.iff_spec,or_assoc]
  change (z ∈ [Sound.kh,.«ṣ»,.n] ∧ Changes b z) ↔ _
  apply and_iff_right_of_imp
  rintro (⟨_,_,_,e|e⟩|⟨_,_,_,e⟩|⟨_,_,_,e⟩) <;>
    change z = _ at e <;> rw [e] <;> decide

def voices (b : Base) (old : Sound) :=
  (voice old).toList.filter fun z => finalVoiced (point b old z)

theorem voices_iff (b : Base) (old z : Sound) :
    z ∈ voices b old ↔ b.pada = true ∧ Voice old z := by
  simp [voices,exactFinalVoiced.iff_spec,FinalVoicedSpec,point,voice_iff,and_assoc,
    and_comm,and_left_comm]

def place (b : Base) (edge : Sound) (v : Vocalic) : LengthSite :=
  {isRoot := b.root.isSome,earlier := b.left,focus := b.focus,
   remaining := b.gap ++ [edge],padaEnd := b.pada,right := b.right,bha := b.bha,out := v}

def lengths (b : Base) (edge : Sound) :=
  (longer b.focus).toList.filter fun v =>
    let q := place b edge v
    longEnd q || internalRV q ||
      (longContact q && !inhibitLength (place b edge b.focus))

def Length (b : Base) (edge : Sound) (v : Vocalic) :=
  let q := place b edge v
  LongEndSpec q ∨ InternalRVSpec q ∨
    (LongContactSpec q ∧ ¬ InhibitLengthSpec (place b edge b.focus))

theorem length_iff (b : Base) (edge : Sound) (v : Vocalic) :
    v ∈ lengths b edge ↔ Length b edge v := by
  simp only [lengths,List.mem_filter,Option.mem_toList,Option.mem_def,longer_iff,
    Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,exactLongEnd.iff_spec,
    exactInternalRV.iff_spec,exactLongContact.iff_spec,exactInhibitLength.iff_spec,or_assoc]
  change (Longer b.focus v ∧ Length b edge v) ↔ _
  apply and_iff_right_of_imp
  rintro (h|h|h)
  · exact h.2.2
  · exact h.2.2
  · exact h.1.2

/-- Keep the pre-voicing sound so that the two paths remain inspectable. -/
def run (b : Base) : List (Sound × Sound × Vocalic) :=
  (prefer (first b) [b.last]).flatMap fun old =>
    (prefer (voices b old) [old]).flatMap fun edge =>
      (prefer (lengths b edge) [b.focus]).map fun v => (old,edge,v)

def Path (b : Base) (old edge : Sound) (v : Vocalic) :=
  Step (Changes b) b.last old ∧
  Step (fun z => b.pada = true ∧ Voice old z) old edge ∧
  Step (Length b edge) b.focus v

theorem path_iff (b : Base) (old edge : Sound) (v : Vocalic) :
    (old,edge,v) ∈ run b ↔ Path b old edge v := by
  simp only [run,List.mem_flatMap,List.mem_map,step_iff (first_iff b),
    step_iff (voices_iff b _),step_iff (length_iff b _),Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,_,k,_,m,rfl,rfl,rfl⟩
    exact ⟨h,k,m⟩
  · rintro ⟨h,k,m⟩
    exact ⟨_,h,_,k,_,m,rfl,rfl,rfl⟩

private def goes : Base :=
  {root := some "gam",left := [.g],focus := .a,last := .m,right := [.v,.a]}

private def murch : Base :=
  {root := some "mūrch",left := [.m],focus := .u,gap := [.r],last := .ch}

theorem controls :
    run {root := some "naś",left := [.n],focus := .a,last := .«ś»,pada := true,right := [.a]} =
      [(.kh,.g,.a),(.«ṣ»,.«ḍ»,.a)] ∧
    run goes = [(.n,.n,.a)] ∧
    run {goes with right := [.i,.v,.a]} = [(.m,.m,.a)] ∧
    run {goes with pada := true,right := []} = [(.n,.n,.a)] ∧
    run {goes with pada := true} = [(.n,.n,.a)] ∧
    run {goes with pada := true,root := none} = [(.m,.m,.a)] := by decide

theorem span :
    run murch = [(.ch,.ch,.uu)] ∧
    run {murch with last := .i} = [(.i,.i,.u)] ∧
    run {murch with root := none} = [(.ch,.ch,.u)] ∧
    run {root := some "kṛ",left := [.k],focus := .u,last := .r,right := [.y,.a]} =
      [(.r,.r,.u)] ∧
    run {root := some "div",left := [.d],focus := .i,last := .v,right := [.y,.a]} =
      [(.v,.v,.ii)] := by decide

end Edge
end Panini.Whole.FinalChoice
