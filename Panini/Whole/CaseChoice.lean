import Panini.Whole.ShortName
import Panini.Whole.Surface
import Panini.Certified.PronounChanges
import Panini.Certified.VerbAlternation
import Panini.Certified.Declension
import Panini.Certified.EndingChanges
import Panini.Certified.Sandhi
import Panini.Certified.VowelStrength

/-!
# Instrumental idam with and without internal akac

Ordinary principal masculine idam, with instrumental case already assigned
and ordinary cardinal number. Compare the simplex with the requested
5.3.73 derivation for an identified kind with a detail unknown. Within that
derivation take the stem insertion of akac. A failed request for the special
sense does not fall back to the simplex. No inference of sense, case or
compound status, no Vedic distribution, other akac placements, accent,
external junctions or adas. Outputs at pause use normalized IAST.

The Kāśikā and Nyāsa on 7.1.11 contrast ebhiḥ with imakaiḥ and explain
the retained identity of the deictic across internal insertion. On 7.2.112
they contrast anena with imakena. We resolve the live suffix on the
short-a stage before reading its onset, following the local certificates.
The calculation records dependencies, without asserting a unique order
of independent edits. The dual uses the consonant environment and 7.3.102.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.71.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.73.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.102.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.97.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.9.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.11.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.12.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.109.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.112.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.102.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.103.htm
-/

namespace Panini.Whole.CaseChoice

open Panini.Batch Panini.Certified
open B063 (Count)
open Panini.Integration.NumberCase (number? count_iff)

abbrev Tape := List Char

inductive Purpose where
  | simplex
  | detail (kindKnown detailKnown : Bool)
  deriving DecidableEq

structure Input where
  count : Nat
  purpose : Purpose
  use : PronounChanges.Use := .principal

def Supported (p : Purpose) := p = .simplex ∨ p = .detail true false

instance (p : Purpose) : Decidable (Supported p) := by unfold Supported; infer_instance

def Domain (x : Input) := 0 < x.count ∧ x.use = .principal ∧ Supported x.purpose

def request (k d : Bool) : ShortName.Input :=
  {first := "idam",host := .pronoun,intent := .speech (.knowledge k d)}

/-- Keep the material actually inserted by the earlier derivation. -/
def citation : Purpose → Option Tape
  | .simplex => some "idam".toList
  | .detail k d =>
    match (ShortName.derive (request k d)).head? with
    | some (.akac,w) => some w
    | _ => none

def extended : Purpose → Bool
  | .simplex => false
  | .detail .. => true

def member (k : Bool) := if k then "idaka".toList else "ida".toList

theorem detail (k d : Bool) (w : Tape) :
    citation (.detail k d) = some w ↔
      ShortName.Derivation (request k d) .akac w := by
  rw [← ShortName.derive_iff]
  have h : ShortName.derive (request k d) =
      if k && !d then [(.akac,"idakam".toList)] else [] := by
    cases k <;> cases d <;> decide
  simp only [citation,h]
  by_cases a : (k && !d) = true
  · rw [if_pos a]
    change some "idakam".toList = some w ↔ _
    simp only [Option.some.injEq,List.mem_singleton,Prod.mk.injEq,true_and]
    exact eq_comm
  · rw [if_neg a]
    change (none : Option Tape) = some w ↔ _
    simp

theorem citation_eq (p : Purpose) :
    citation p = if Supported p then some (member (extended p) ++ ['m']) else none := by
  cases p with
  | simplex => rfl
  | detail k d => cases k <;> cases d <;> rfl

def Origin (p : Purpose) (w : Tape) : Prop :=
  match p with
  | .simplex => w = "idam".toList
  | .detail k d => ShortName.Derivation (request k d) .akac w

theorem origin_iff (p : Purpose) (w : Tape) :
    Origin p w ↔ Supported p ∧ w = member (extended p) ++ ['m'] := by
  have a : Origin p w ↔ citation p = some w := by
    cases p with
    | simplex =>
      change w = "idam".toList ↔ some "idam".toList = some w
      rw [Option.some.injEq,eq_comm]
    | detail k d => exact (detail k d w).symm
  rw [a,citation_eq]
  by_cases h : Supported p <;> simp [h,eq_comm]

def rawSup : Count → List Sound
  | .sg => [.a]
  | .du => [.bh,.y,.a,.m]
  | .pl => [.bh,.i,.s]

def replaceLast (u : PronounChanges.Use) (n : Count) (w : Tape) :
    PronounChanges.MemberQuery :=
  ⟨[],⟨"idam",u,w.dropLast,w.getLast?.getD ' '⟩,
    ⟨.sup .instr n,rawSup n,false⟩,w.dropLast ++ ['a']⟩

def collapse : Sandhi.Context :=
  {w := ⟨Sandhi.basic .a,Sandhi.basic .a,true,[Sandhi.basic .a]⟩}

/-- The two a's are internal. Only the final m is replaced, then the
first vowel of the resulting aa is absorbed at this internal junction. -/
def base? (u : PronounChanges.Use) (n : Count) (w : Tape) : Option Tape :=
  let q := replaceLast u n w
  if PronounChanges.generalA q && q.result.reverse.take 2 == ['a','a'] &&
      Sandhi.internal collapse then some q.result.dropLast else none

open PronounChanges in
theorem base_eq (u : Use) (n : Count) (k : Bool) :
    base? u n (member k ++ ['m']) =
      if u = .principal then some (member k) else none := by
  have a : generalA (replaceLast u n (member k ++ ['m'])) = true ↔ u = .principal := by
    rw [exactGeneralA.iff_spec]
    exact ⟨fun h => h.2.1,fun h =>
      ⟨.inl ⟨.instr,n,rfl⟩,h,by unfold InSeries; simp [replaceLast],rfl⟩⟩
  have c : Sandhi.internal collapse = true :=
    (Sandhi.exactInternal.iff_spec _).mpr ⟨rfl,rfl,rfl,.inl rfl,rfl⟩
  simp only [base?,Bool.and_eq_true,a,c,and_true]
  cases k <;> simp [replaceLast,member]

inductive Ending where
  | ina | bhyam | bhis | ais
  deriving DecidableEq, Repr

/-- The same replacement supplies both its SLP1 spelling for id and its
onset for the two competing vowel operations. The inventory of Sound
abstracts from vowel quantity. Keep ā in the actual dual spelling. -/
def Ending.phones : Ending → List Sound
  | .ina => [.i,.n,.a]
  | .bhyam => [.bh,.y,.a,.m]
  | .bhis => [.bh,.i,.s]
  | .ais => [.ai,.s]

def Ending.code (e : Ending) : Tape :=
  if e == .bhyam then "ByAm".toList else e.phones.map B175.code

def column : Count → B161.Count
  | .sg => .sg | .du => .du | .pl => .pl

def pluralSite (n : Count) (w : Tape) (e : Ending) : EndingChanges.Instrumental :=
  ⟨w,B161.source .ins (column n),some .idam,(w.drop 2).dropLast,e.code⟩

def trial (n : Count) (w : Tape) : Ending → Bool
  | .ina => Declension.ShortA.run .triple
      ⟨w,some "idam".toList,.ins,column n,.replace "ina"⟩
  | .bhyam => B161.source .ins (column n) == .bhyAm
  | .bhis => EndingChanges.bhisRun (pluralSite n w .bhis)
  | .ais => EndingChanges.aisRun (pluralSite n w .ais)

def options (n : Count) (w : Tape) :=
  [Ending.ina,.bhyam,.bhis,.ais].filter (trial n w)

/-- A specification by number and derivational history. No slot,
replacement or grammatical rule is a parameter of the request. -/
def selected (k : Bool) : Count → Ending
  | .sg => .ina | .du => .bhyam | .pl => if k then .ais else .bhis

open EndingChanges in
theorem trial_iff (k : Bool) (n : Count) (e : Ending) :
    trial n (member k) e = true ↔ e = selected k n := by
  have a : ∃ z, member k = z ++ ['a'] := by
    cases k
    · exact ⟨"id".toList,rfl⟩
    · exact ⟨"idak".toList,rfl⟩
  have s (t : Ending) : AStem (pluralSite n (member k) t) ↔ n = .pl := by
    simp only [AStem,pluralSite,and_iff_left a]
    cases n <;> decide
  have p (t : Ending) : Plain (pluralSite n (member k) t) ↔ k = false := by
    change ((some B160.Demonstrative.idam = some .idam ∨
        some B160.Demonstrative.idam = some .adas) ∧
        'k' ∉ ((member k).drop 2).dropLast) ↔ _
    cases k <;> decide
  cases e with
  | ina =>
    simp only [trial,Declension.orderedObliques.iff_spec,Declension.ShortA.triple,
      Declension.ShortA.short,and_iff_right a]
    change (column n = .sg ∧ _) ↔ _
    cases n <;> cases k <;> simp [column,selected]
  | bhyam => cases n <;> cases k <;> decide
  | bhis =>
    rw [trial,exactBhis.iff_spec,Bhis,s,p,and_iff_left (show
      (pluralSite n (member k) .bhis).output = ['B','i','s'] from rfl)]
    cases k <;> cases n <;> decide
  | ais =>
    rw [trial,exactAis.iff_spec,Ais,s,p,and_iff_left (show
      (pluralSite n (member k) .ais).output = ['E','s'] from rfl)]
    cases k <;> cases n <;> decide

theorem unique_ending (k : Bool) (n : Count) :
    options n (member k) = [selected k n] := by
  have t : trial n (member k) = fun e => decide (e = selected k n) := by
    funext e
    exact Bool.eq_iff_iff.mpr ((trial_iff k n e).trans decide_eq_true_iff.symm)
  rw [options,t]
  cases selected k n <;> rfl

def num : Count → B170.NumName
  | .sg => .sg | .du => .du | .pl => .pl

def site (n : Count) (w : Tape) (e : Ending) (out : Tape) : VerbAlternation.Proximal :=
  {key := "idam",inf := .sup ⟨.ins,num n⟩,word := w,ending := e.code,out := out}

/-- The list of possible left replacements is independent of number.
The effective suffix and surviving k decide which one can pass. -/
def stems (n : Count) (w : Tape) (e : Ending) :=
  ([[],['a','n'],['i','m']].map (fun z => z ++ w.drop 2)).filter fun out =>
    VerbAlternation.proximalRun (site n w e out)

def host (k : Bool) (e : Ending) :=
  if k then "imaka".toList else
    match e with
    | .ina | .ais => "ana".toList
    | .bhyam | .bhis => ['a']

open VerbAlternation in
theorem stem_iff (k : Bool) (n : Count) (e : Ending) (out : Tape) :
    proximalRun (site n (member k) e out) = true ↔ out = host k e := by
  cases k with
  | true =>
    rw [akacOblique _ (by change 'k' ∈ "idaka".toList; decide) ⟨_,rfl,.inl rfl⟩]
    simp [DentalM,Changes,site,member,host]
  | false =>
    have a (f : Ending) (h : f = .ina ∨ f = .ais) :
        proximalRun (site n (member false) f out) = true ↔ out = host false f := by
      have v : proximalRun (site n (member false) f out) =
          anRun (site n (member false) f out) := by rcases h with rfl|rfl <;> rfl
      rw [v,exactAn.iff_spec,AnStem]
      have o : ObliqueSite (site n (member false) f out) B175.vowels := by
        rw [← obliqueSite_iff]
        rcases h with rfl|rfl <;> rfl
      rw [and_iff_right (show (site n (member false) f out).key = "idam" from rfl),
        and_iff_right o]
      rcases h with rfl|rfl <;> simp [Changes,site,member,host]
    have b (f : Ending) (h : f = .bhyam ∨ f = .bhis) :
        proximalRun (site n (member false) f out) = true ↔ out = host false f := by
      have c : proximalRun (site n (member false) f out) =
          lossRun (site n (member false) f out) := by rcases h with rfl|rfl <;> rfl
      rw [c,exactLoss.iff_spec,Loss]
      have o : ObliqueSite (site n (member false) f out) B175.consonants := by
        rw [← obliqueSite_iff]
        rcases h with rfl|rfl <;> rfl
      rw [and_iff_right (show (site n (member false) f out).key = "idam" from rfl),
        and_iff_right o]
      rcases h with rfl|rfl <;> simp [site,member,host]
    cases e
    · exact a _ (.inl rfl)
    · exact b _ (.inl rfl)
    · exact b _ (.inr rfl)
    · exact a _ (.inr rfl)

theorem unique_stem (k : Bool) (n : Count) (e : Ending) :
    stems n (member k) e = [host k e] := by
  have t : (fun out => VerbAlternation.proximalRun (site n (member k) e out)) =
      fun out => decide (out = host k e) := by
    funext out
    exact Bool.eq_iff_iff.mpr ((stem_iff k n e out).trans decide_eq_true_iff.symm)
  rw [stems,t]
  cases k <;> cases e <;> rfl

/-! Recompute both stem permissions on the resulting boundary. Both
are possible before retained bhis, but plural e takes precedence.
Neither survives replacement by ais. In that case one joint vowel
takes the place of a and the first sound of the new ending. -/

inductive Edit where
  | raise | lengthen | guna | vrddhi
  deriving DecidableEq, Repr

def test (n : Count) (s : Tape) (e : Ending) (r : VowelStrength.Replacement) :
    VowelStrength.Query :=
  {last := if s.getLast? == some 'a' then .a else .other
   ending := match n with
    | .sg => .sg .ta
    | .du => .du .other
    | .pl => .pl .other
   proposed := VowelStrength.change r
   right := e.phones
   sarvanaman := true}

def contact (s : Tape) (e : Ending) (out : Sound) : Sandhi.Window :=
  ⟨Sandhi.basic .a,Sandhi.basic (e.phones.head?.getD .h),
    s.getLast? == some 'a',[Sandhi.basic out]⟩

def priority (p l g v : Bool) : Option Edit :=
  if p then some .raise else if l then some .lengthen
  else if g then some .guna else if v then some .vrddhi else none

def Ranked (p l g v : Prop) (j : Edit) : Prop :=
  (p ∧ j = .raise) ∨ (¬ p ∧
    ((l ∧ j = .lengthen) ∨ (¬ l ∧
      ((g ∧ j = .guna) ∨ (¬ g ∧ v ∧ j = .vrddhi)))))

private theorem rank_iff (p l g v : Bool) (j : Edit) :
    priority p l g v = some j ↔ Ranked p l g v j := by
  cases p <;> cases l <;> cases g <;> cases v <;> simp [priority,Ranked,eq_comm]

def edit? (n : Count) (s : Tape) (e : Ending) :=
  priority (VowelStrength.pluralE (test n s e .e))
    (VowelStrength.nominal (test n s e .aa))
    (Sandhi.basicGuna (contact s e .e)) (Sandhi.elevated (contact s e .ai))

def Permitted (n : Count) (s : Tape) (e : Ending) :=
  Ranked (VowelStrength.pluralSpec (test n s e .e))
    (VowelStrength.nominalSpec (test n s e .aa))
    (Sandhi.Guna (contact s e .e)) (Sandhi.Elevated (contact s e .ai))

theorem edit_iff (n : Count) (s : Tape) (e : Ending) (j : Edit) :
    edit? n s e = some j ↔ Permitted n s e j := by
  rw [edit?,rank_iff,Permitted,VowelStrength.exactPlural.iff_spec,
    VowelStrength.exactNominal.iff_spec,Sandhi.exactGuna.iff_spec,
    Sandhi.exactVrddhi.iff_spec]

structure Trace where
  number : Count
  citation : Tape
  base : Tape
  suffix : Ending
  stem : Tape
  edit : Edit
  deriving DecidableEq, Repr

/-- Transcribe the only non-identity SLP1 codes in these four endings. -/
def render (cs : Tape) : String :=
  String.mk (cs.flatMap fun c => match c with
    | 'B' => ['b','h'] | 'A' => ['ā'] | 'E' => ['a','i'] | _ => [c])

def prePause (t : Trace) :=
  String.mk t.stem.dropLast ++ match t.edit with
    | .raise => "e" ++ render t.suffix.code
    | .lengthen => "ā" ++ render t.suffix.code
    | .guna => "e" ++ render t.suffix.code.tail
    | .vrddhi => "ai" ++ render t.suffix.code.tail

def paths (x : Input) :=
  (number? x.count).toList.flatMap fun n =>
  (citation x.purpose).toList.flatMap fun c =>
  (base? x.use n c).toList.flatMap fun b =>
  (options n b).flatMap fun e =>
  (stems n b e).flatMap fun s =>
  (edit? n s e).toList.map fun j => (⟨n,c,b,e,s,j⟩ : Trace)

def run (x : Input) : List (Trace × String) :=
  (paths x).flatMap fun t => (Nominal.edges (prePause t)).map fun y => (t,y)

/-- Case evidence and semantic information fix the head. Independently
of the executable candidate lists, the surviving ending fixes the
stem, the licensed contact and the spelling at the edge. -/
def Reading (x : Input) (t : Trace) (y : String) : Prop :=
  let k := extended x.purpose
  Nominal.Numbered x.count t.number ∧ Origin x.purpose t.citation ∧
  x.use = .principal ∧ t.base = member k ∧
  t.suffix = selected k t.number ∧ t.stem = host k t.suffix ∧
  Permitted t.number t.stem t.suffix t.edit ∧ Nominal.AtPause (prePause t) y

theorem steps (x : Input) (t : Trace) :
    t ∈ paths x ↔
      Nominal.Numbered x.count t.number ∧ citation x.purpose = some t.citation ∧
      base? x.use t.number t.citation = some t.base ∧
      t.suffix ∈ options t.number t.base ∧ t.stem ∈ stems t.number t.base t.suffix ∧
      Permitted t.number t.stem t.suffix t.edit := by
  rcases t with ⟨n,c,b,e,s,j⟩
  simp only [paths,List.mem_flatMap,List.mem_map,Option.mem_toList,Option.mem_def,
    Nominal.column,edit_iff,Trace.mk.injEq]
  constructor
  · rintro ⟨_,hn,_,hc,_,hb,_,he,_,hs,_,hj,rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨hn,hc,hb,he,hs,hj⟩
  · rintro ⟨hn,hc,hb,he,hs,hj⟩
    exact ⟨n,hn,c,hc,b,hb,e,he,s,hs,j,hj,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- connects: Panini.Whole.ShortName | Panini.Certified.EndingChanges | complete | Internal akac in the selected pronoun survives normalization and removes the veto on ais for exactly the plural of the supported derived use.
-- connects: Panini.Certified.Declension | Panini.Certified.VerbAlternation | complete | The actual ina substitute, in contrast with the consonant endings, admits an rather than loss of id precisely without inserted k.
-- connects: Panini.Certified.EndingChanges | Panini.Certified.VowelStrength | complete | Reevaluate the overlapping nominal edits after bhis has been retained or replaced and the effective deictic host has been formed.
-- connects: Panini.Certified.Sandhi | Panini.Whole.Surface | complete | Carry the complete vowel junction into the pausal spelling and check every recorded intermediate in both directions.
theorem complete (x : Input) (t : Trace) (y : String) :
    (t,y) ∈ run x ↔ Reading x t y := by
  have edge : (t,y) ∈ run x ↔ t ∈ paths x ∧ Nominal.AtPause (prePause t) y := by
    simp [run,Nominal.edges_iff]
  rw [edge,steps,Reading,origin_iff,citation_eq]
  by_cases d : Supported x.purpose
  · rw [if_pos d]
    constructor
    · rintro ⟨⟨hn,hc,hb,he,hs,hj⟩,hy⟩
      have c := (Option.some.inj hc).symm
      rw [c,base_eq] at hb
      split at hb
      · rename_i u
        have b := (Option.some.inj hb).symm
        rw [b,unique_ending,List.mem_singleton] at he
        rw [b,unique_stem,List.mem_singleton] at hs
        exact ⟨hn,⟨d,c⟩,u,b,he,hs,hj,hy⟩
      · contradiction
    · rintro ⟨hn,⟨_,c⟩,u,b,he,hs,hj,hy⟩
      refine ⟨⟨hn,by rw [c],by rw [c,base_eq,if_pos u,b],?_,?_,hj⟩,hy⟩
      · rw [b,unique_ending,List.mem_singleton,he]
      · rw [b,unique_stem,List.mem_singleton,hs]
  · simp [d]

/-! For progress and a sharp bound compute the unique successful
history by number and insertion. These witnesses are used only in the
proofs. The generator above does not consult this paradigm. -/

def history (k : Bool) (n : Count) : Trace :=
  let e := selected k n
  ⟨n,member k ++ ['m'],member k,e,host k e,
    match e with
    | .ina => .guna
    | .bhyam => .lengthen
    | .bhis => .raise
    | .ais => .vrddhi⟩

def paradigm (k : Bool) : Count → String
  | .sg => if k then "imakena" else "anena"
  | .du => if k then "imakābhyām" else "ābhyām"
  | .pl => if k then "imakaiḥ" else "ebhiḥ"

theorem continuation (k : Bool) (n : Count) :
    edit? n (host k (selected k n)) (selected k n) = some (history k n).edit ∧
    Nominal.edges (prePause (history k n)) = [paradigm k n] := by
  cases k <;> cases n <;> exact ⟨rfl,rfl⟩

theorem unique_path (x : Input) :
    paths x = if x.use = .principal ∧ Supported x.purpose then
      (number? x.count).toList.map (history (extended x.purpose)) else [] := by
  cases h : number? x.count with
  | none => simp [paths,h]
  | some n =>
    by_cases d : Supported x.purpose
    · by_cases u : x.use = .principal
      · simp only [paths,h,citation_eq,if_pos d,base_eq,if_pos u,if_pos (And.intro u d),
          Option.toList_some,List.flatMap_singleton,unique_ending,unique_stem,
          (continuation (extended x.purpose) n).1,List.map_singleton]
        rfl
      · simp [paths,h,citation_eq,d,base_eq,u]
    · simp [paths,h,citation_eq,d]

theorem result (x : Input) :
    run x = if x.use = .principal ∧ Supported x.purpose then
      (number? x.count).toList.map (fun n =>
        (history (extended x.purpose) n,paradigm (extended x.purpose) n)) else [] := by
  rw [run,unique_path]
  split
  · cases h : number? x.count with
    | none => rfl
    | some n => simp [(continuation (extended x.purpose) n).2]
  · rfl

theorem progress (x : Input) :
    Domain x ↔ ∃ t y, Reading x t y := by
  simp only [← complete,result]
  have count := (count_iff x.count).1
  cases h : number? x.count with
  | none =>
    have z := count.mp h
    simp [Domain,z]
  | some n =>
    have pos : 0 < x.count := Nat.pos_of_ne_zero (fun z => by rw [count.mpr z] at h; contradiction)
    by_cases a : x.use = .principal ∧ Supported x.purpose
    · simp [Domain,pos,a.1,a.2]
    · simp [Domain,pos,a]

def grammar : Pass Input Trace String where
  accepts := Domain
  allows := Reading
  run := run
  checked := complete
  progress := progress

/-- Fixed acyclic passes on finite lists. There are four suffix trials
and three id trials per admitted site. Earlier ShortName.derive has its
own seven-branch bound. The successful list has length at most one. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  rw [result]
  split
  · cases number? x.count <;> simp
  · decide

theorem witness (x : Input) (n : Count) (d : Domain x) (hn : Nominal.Numbered x.count n) :
    run x = [(history (extended x.purpose) n,paradigm (extended x.purpose) n)] := by
  rw [result,if_pos d.2,(Nominal.column _ _).mpr hn]
  rfl

-- connects: Panini.Whole.ShortName | Panini.Certified.VerbAlternation | contrast | At every plural cardinality internal insertion reverses the suffix choice, preserves the deictic material as im and displaces plural e by the joint ai.
theorem contrast (m : Nat) :
    run ⟨m + 3,.simplex,.principal⟩ =
        [(⟨.pl,"idam".toList,"ida".toList,.bhis,['a'],.raise⟩,"ebhiḥ")] ∧
    run ⟨m + 3,.detail true false,.principal⟩ =
        [(⟨.pl,"idakam".toList,"idaka".toList,.ais,"imaka".toList,.vrddhi⟩,"imakaiḥ")] := by
  have hn : Nominal.Numbered (m + 3) .pl := by change 3 ≤ m + 3; omega
  have pos : 0 < m + 3 := by omega
  constructor
  · exact witness ⟨m + 3,.simplex,.principal⟩ .pl ⟨pos,rfl,.inl rfl⟩ hn
  · exact witness ⟨m + 3,.detail true false,.principal⟩ .pl ⟨pos,rfl,.inr rfl⟩ hn

example :
    grammar.outputs ⟨1,.simplex,.principal⟩ = ["anena"] ∧
    grammar.outputs ⟨1,.detail true false,.principal⟩ = ["imakena"] ∧
    grammar.outputs ⟨2,.simplex,.principal⟩ = ["ābhyām"] ∧
    grammar.outputs ⟨2,.detail true false,.principal⟩ = ["imakābhyām"] := by
  simp only [Pass.outputs,grammar,result]
  decide

example :
    grammar.outputs ⟨3,.detail true true,.principal⟩ = [] ∧
    grammar.outputs ⟨3,.detail false false,.principal⟩ = [] ∧
    grammar.outputs ⟨0,.simplex,.principal⟩ = [] ∧
    grammar.outputs ⟨3,.simplex,.name⟩ = [] ∧
    grammar.outputs ⟨3,.simplex,.subordinate⟩ = [] := by
  simp only [Pass.outputs,grammar,result]
  decide

example : "ābhiḥ" ∉ grammar.outputs ⟨3,.simplex,.principal⟩ ∧
    "imakebhiḥ" ∉ grammar.outputs ⟨3,.detail true false,.principal⟩ ∧
    "ebhiḥ" ∉ grammar.outputs ⟨3,.detail true false,.principal⟩ ∧
    "imakaiḥ" ∉ grammar.outputs ⟨3,.simplex,.principal⟩ := by
  simp only [Pass.outputs,grammar,result]
  decide

end Panini.Whole.CaseChoice
