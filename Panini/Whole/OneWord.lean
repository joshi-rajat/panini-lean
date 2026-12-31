import Panini.Whole.ToolKrt
import Panini.Derivation.NamulObjects
import Panini.Certified.WordJoins
import Panini.Whole.PairBoundary
import Panini.Whole.MealJoin

/-!
# From an instrumental paraphrase to udapeṣaṃ pinaṣṭi

Kāśikā 6.3.58 explicitly derives the second member by 3.4.38. The same
commentary at 3.4.38 contrasts udapeṣaṃ and tailapeṣaṃ before pinaṣṭi.
At 3.4.37 it gives śaraghātaṃ hanti. The later optional series begins
at 3.4.47. The bare han reading here follows the priority stated at 37.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/

ToolKrt assumes unchanged combining forms. We take its analysed affix,
instrument and number, leaving its provisional compound string unused.
NamulObjects already computes the grade and internal sup loss, but expects
the combining form uda in its grinding vocabulary. Here 6.3.58 supplies
that form from udaka, before external sandhi. Samula treats objects.

Scope is ordinary descriptive use in the ToolKrt one-event analysis.
The tool inventory uses primary short-a nominal keys, excluding the
already converted key uda. Grinding is restricted to udaka and taila.
For bare han we assume an instrument needing no other stem edits. As in
ToolKrt, event links, lexical sense, homonym indices, control and rankings
are evidence. The two present singular main words are supplied readings
of the matching roots. We assume continuous speech, no words between
the compound and this verb, and no accent. Before p, final m after
parasavarṇa is a prediction alongside the attested anusvāra. The h of
hanti has a following vowel, outside the exceptions at 8.3.26–27.
-/

namespace Panini.Whole.OneWord

open Batch Certified Derivation
open ToolKrt (Frame Tool Trace Verbal Instrument Pending Usable)
open B063 (Count)
open B200 (Segment)

inductive Verb where
  | grind | strike
  deriving DecidableEq

def Verb.key : Verb → Nonfinite.Root
  | .grind => .pish
  | .strike => .han

def Verb.base : Verb → NamulObjects.Root
  | .grind => .grind
  | .strike => .strike

def Verb.present : Verb → String
  | .grind => "pinaṣṭi"
  | .strike => "hanti"

structure Site where
  raw : String
  count : Count
  verb : Verb

def Lexicon (a : String) : Verb → Prop
  | .grind => a = "udaka" ∨ a = "taila"
  | .strike => a ≠ "uda"

/-- The search reads the marked result of an actual mandatory compound.
No string ending in am is by itself evidence for ṇamul. -/
def candidate (t : Tool) (o : ToolKrt.Output) (v : Verb) :=
  o.marked == .build [.base v.key,.affix .namul] &&
    match v with
    | .grind => ["udaka","taila"].contains t.stem
    | .strike => t.stem != "uda"

theorem candidate_iff {f : Frame} {t : Tool} {s : ToolKrt.Source} {o : ToolKrt.Output}
    (v : Verb) (h : Verbal f t s) (a : ToolKrt.Realizes f t o) :
    candidate t o v = true ↔ f.root = v.key ∧ Lexicon t.stem v := by
  have addr : o.address = (f.root,f.index) :=
    Option.some.inj (a.1.symm.trans h.2.2.1.1)
  cases v <;> simp [candidate,a.2.2.2.2.1,addr,Lexicon]

def select (split : Bool) (f : Frame) (tools : List Tool) : List (Trace × Site) :=
  (ToolKrt.run split f tools).flatMap fun (tr,o) =>
    ([Verb.grind,.strike].filter (candidate tr.1 o)).map fun v =>
      (tr,⟨tr.1.stem,tr.2.2.1,v⟩)

def Evidence (f : Frame) (tools : List Tool) (tr : Trace) (e : Site) :=
  let (t,s,n,w) := tr
  t ∈ tools ∧ Instrument f t ∧ Pending f t ∧ Nominal.Numbered t.count n ∧
    (B063.Case.instr,n) ∈ Nouns.analyze t.noun w ∧ Verbal f t s ∧
    f.root = e.verb.key ∧ Lexicon t.stem e.verb ∧ e.raw = t.stem ∧ e.count = n

def Domain (f : Frame) (tools : List Tool) :=
  ∃ t ∈ tools, Usable f t ∧ ∃ s v, Verbal f t s ∧
    f.root = Verb.key v ∧ Lexicon t.stem v

theorem select_iff (split : Bool) (f : Frame) (tools : List Tool)
    (tr : Trace) (e : Site) : (tr,e) ∈ select split f tools ↔ Evidence f tools tr e := by
  rcases tr with ⟨t,s,n,w⟩
  rcases e with ⟨a,k,v⟩
  simp only [select,List.mem_flatMap,Prod.exists,List.mem_map,List.mem_filter,
    Prod.mk.injEq,Site.mk.injEq,ToolKrt.run_iff,ToolKrt.Licensed,Evidence]
  constructor
  · rintro ⟨_,_,_,_,_,⟨ht,i,j,b,p,h,q⟩,_,⟨_,c⟩,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
    obtain ⟨r,l⟩ := (candidate_iff _ h q).mp c
    exact ⟨ht,i,j,b,p,h,r,l,rfl,rfl⟩
  · rintro ⟨ht,i,j,b,p,h,r,l,ha,hk⟩
    subst a
    subst k
    have q := (ToolKrt.finish_iff f t s w _ h).mp rfl
    exact ⟨t,s,n,w,_,⟨ht,i,j,b,p,h,q⟩,v,
      ⟨by cases v <;> decide,(candidate_iff _ h q).mpr ⟨r,l⟩⟩,
      ⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

def formation (split : Bool) (f : Frame) : Pass (List Tool) Trace Site where
  accepts := Domain f
  allows := Evidence f
  run := select split f
  checked := select_iff split f
  progress := by
    intro ts
    constructor
    · rintro ⟨t,ht,u,s,v,h,r,l⟩
      obtain ⟨n,w,p⟩ := (ToolKrt.has_paraphrase split f t).mpr u
      obtain ⟨i,j,b,a⟩ := (ToolKrt.prior_iff ..).mp p
      exact ⟨(t,s,n,w),⟨t.stem,n,v⟩,ht,i,j,b,a,h,r,l,rfl,rfl⟩
    · rintro ⟨⟨t,s,n,w⟩,e,ht,i,j,b,a,h,r,l,_⟩
      exact ⟨t,ht,(ToolKrt.has_paraphrase split f t).mp
        ⟨n,w,(ToolKrt.prior_iff ..).mpr ⟨i,j,b,a⟩⟩,s,e.verb,h,r,l⟩

def right (v : Verb) := NamulObjects.member v.base

def substitute (e : Site) :=
  WordJoins.form "udaka" WordJoins.water "uda" false
    ⟨{left := e.raw,right := right e.verb,site := .member .tatpurusa},"uda"⟩

def first (e : Site) := if substitute e then "uda" else e.raw

-- connects: Panini.Derivation.NamulObjects | Panini.Certified.WordJoins | special_iff | Guṇa and marker loss give peṣam before the lexical test. The han transformation yields ghātam outside that list.
theorem special_iff (e : Site) :
    substitute e = true ↔ e.raw = "udaka" ∧ e.verb = .grind := by
  have p : right .grind = "peṣam" := NamulObjects.grades.2.2.2.2.2.2.1
  have g : right .strike = "ghātam" := NamulObjects.strike.2.2
  have site : WordJoins.Inside (.member .tatpurusa) := ⟨_,rfl⟩
  rw [substitute,WordJoins.exactWater.iff_spec]
  cases e with
  | mk a n v =>
    cases v <;> simp [WordJoins.Water,WordJoins.Takes,site,p,g]

def number : Count → B031.Num
  | .sg => .sg
  | .du => .du
  | .pl => .pl

/-- The independent combining-stem interface is rerun with the lexical
substitution, the actual verbal base and the instrumental number. -/
def compound (e : Site) :=
  if e.raw == "uda" then [] else
    NamulObjects.derive .instrument (first e) e.verb.base
      (some e.verb.base.verb) (number e.count)

def stem (e : Site) : String :=
  match e.verb with
  | .grind => (if e.raw = "udaka" then "uda" else e.raw) ++ "peṣa"
  | .strike => e.raw ++ "ghāta"

theorem compound_eq (e : Site) :
    compound e = if e.raw ≠ "uda" ∧
      (e.verb = .strike ∨ e.raw = "udaka" ∨ e.raw = "taila")
      then [stem e ++ "m"] else [] := by
  rcases e with ⟨a,n,v⟩
  have fixed : first ⟨a,n,v⟩ = if a = "udaka" ∧ v = .grind then "uda" else a := by
    simp only [first,special_iff]
  rw [compound,fixed,NamulObjects.render]
  cases v <;> by_cases water : a = "udaka" <;> by_cases old : a = "uda" <;>
    by_cases oil : a = "taila" <;>
    simp_all [Verb.base,stem,NamulObjects.observed,NamulObjects.Frame.slot,
      NamulObjects.Frame.sense,NamulObjects.Root.verb,NamulObjects.variants,
      B059.forms,B059.pairedBase,B059.independent,String.append_assoc] <;> rfl

/-- Raw udaka fails the earlier combining-form vocabulary in every
number. Supplying the derived word gives exactly one compound. -/
theorem bridge (n : Count) :
    NamulObjects.derive .instrument "udaka" .grind (some .pis) (number n) = [] ∧
    compound ⟨"udaka",n,.grind⟩ = ["udapeṣam"] ∧
    compound ⟨"uda",n,.grind⟩ = [] := by
  rw [NamulObjects.render,compound_eq,compound_eq]
  exact ⟨rfl,rfl,rfl⟩

/-- At a new boundary the h in ha has no homorganic partner. Failure of
the optional path leaves the required anusvāra intact. -/
def nasals (w : String) : List Segment :=
  match w.toList with
  | 'p' :: _ => [.anusvara,.bare .m].filter Pairs.nasalTest
  | 'h' :: 'a' :: _ =>
    if Sibilants.finalM (Meal.nasal .h) then
      let changes := [Segment.anusvara,.bare .m].filter fun x =>
        Consonants.wordNasal ⟨.anusvara,.h,true,true,x⟩
      if changes.isEmpty then [.anusvara] else changes
    else []
  | _ => []

theorem onset (v : Verb) :
    nasals v.present = match v with
      | .grind => [.anusvara,.bare .m]
      | .strike => [.anusvara] := by
  cases v with
  | grind =>
    have p := (Pairs.nasal_iff _).mpr ((Pairs.both_nasals .anusvara).mpr (.inl rfl))
    have m := (Pairs.nasal_iff _).mpr ((Pairs.both_nasals (.bare .m)).mpr (.inr rfl))
    change [Segment.anusvara,.bare .m].filter Pairs.nasalTest = _
    simp [p,m]
  | strike =>
    have h := (Sibilants.exactFinalM.iff_spec (Meal.nasal .h)).mpr
      ⟨rfl,rfl,rfl,⟨.h,rfl,by decide⟩,rfl⟩
    have none (x : Segment) : Consonants.wordNasal ⟨.anusvara,.h,true,true,x⟩ = false := by
      rw [← Bool.not_eq_true,Consonants.exactFinalAnusvara.iff_spec]
      simp [Consonants.wordNasalSpec,Consonants.NasalPartner]
    simp [nasals,Verb.present,show "hanti".toList = ['h','a','n','t','i'] from rfl,h,none]

def say (v : Verb) (u : String) : List (Segment × String) :=
  if u.toList.getLast? = some 'm' then
    (nasals v.present).map fun z =>
      (z,String.mk u.toList.dropLast ++ Meal.spellNasal z ++ " " ++ v.present)
  else []

def read (e : Site) := (compound e).flatMap (say e.verb)

def Spelling (e : Site) (z : Segment) (w : String) :=
  Lexicon e.raw e.verb ∧
    ((z = .anusvara ∧ w = stem e ++ "ṃ " ++ e.verb.present) ∨
     (e.verb = .grind ∧ z = .bare .m ∧ w = stem e ++ "m pinaṣṭi"))

theorem say_eq (v : Verb) (a : String) :
    say v (a ++ "m") = (nasals v.present).map fun z =>
      (z,a ++ Meal.spellNasal z ++ " " ++ v.present) := by
  have data : (a ++ "m").toList = a.toList ++ ['m'] := rfl
  simp [say,data,List.getLast?_concat,List.dropLast_concat]

theorem read_iff (e : Site) (z : Segment) (w : String) :
    (z,w) ∈ read e ↔ Spelling e z w := by
  have ok : (e.raw ≠ "uda" ∧ (e.verb = .strike ∨ e.raw = "udaka" ∨ e.raw = "taila")) ↔
      Lexicon e.raw e.verb := by
    cases e with
    | mk a n v =>
      cases v <;> by_cases p : a = "uda" <;> simp [Lexicon,p]
  rw [read,compound_eq,Spelling]
  split
  · next h =>
    rw [and_iff_right (ok.mp h)]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,say_eq,onset]
    cases hv : e.verb <;>
      simp [Meal.spellNasal,Verb.present,String.append_assoc,eq_comm]
  · next h => simp [mt ok.mpr h]

theorem reading_bound (e : Site) : (read e).length ≤ 2 := by
  rw [read,compound_eq]
  split
  · simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,say_eq,List.length_map,onset]
    cases e.verb <;> decide
  · exact Nat.zero_le _

def pronunciation : Pass Site Segment String where
  accepts e := Lexicon e.raw e.verb
  allows := Spelling
  run := read
  checked := read_iff
  progress := by
    intro e
    exact ⟨fun h => ⟨.anusvara,_,h,.inl ⟨rfl,rfl⟩⟩,fun ⟨_,_,h,_⟩ => h⟩

theorem feeds (split : Bool) (f : Frame) : (formation split f).Feeds pronunciation := by
  rintro ts ⟨t,s,n,w⟩ e ⟨_,_,_,_,_,_,_,l,r,_⟩
  change Lexicon e.raw e.verb
  exact r.symm ▸ l

/-- Structural termination. After the finite histories of ToolKrt we
test two root analyses, realize at most one compound and allow at most
two readings at the following boundary. No history is revisited. -/
def grammar (split : Bool) (f : Frame) :=
  (formation split f).chain pronunciation (feeds split f)

-- connects: Panini.Whole.ToolKrt | Panini.Certified.WordJoins | sound_complete | The actual verbal history and instrumental paraphrase supply the immediate lexical junction before 6.3.58.
-- connects: Panini.Derivation.NamulObjects | Panini.Whole.PairBoundary | sound_complete | The m of the graded compound feeds the two p-contact spellings only on the piṣ branch.
theorem sound_complete (split : Bool) (f : Frame) (ts : List Tool)
    (tr : Trace) (e : Site) (z : Segment) (w : String) :
    ((tr,e,z),w) ∈ (grammar split f).run ts ↔
      Evidence f ts tr e ∧ Spelling e z w :=
  (grammar split f).checked ts (tr,e,z) w

theorem productive (split : Bool) (f : Frame) (ts : List Tool) :
    (grammar split f).run ts ≠ [] ↔ Domain f ts :=
  ((grammar split f).productive ts).symm

theorem continues (split : Bool) (f : Frame) (ts : List Tool) (tr : Trace) (e : Site)
    (h : (tr,e) ∈ select split f ts) :
    ∃ z w, ((tr,e,z),w) ∈ (grammar split f).run ts :=
  (formation split f).continues pronunciation (feeds split f) h

/-- For every such trace, optional restoration of m at the outer edge
cannot undo obligatory substitution at the inner edge. -/
theorem water_forced {split : Bool} {f : Frame} {ts : List Tool} {t : Tool}
    {s : ToolKrt.Source} {n : Count} {u : String} {e : Site} {z : Segment} {w : String}
    (h : (((t,s,n,u),e,z),w) ∈ (grammar split f).run ts)
    (water : t.stem = "udaka") (grind : f.root = .pish) :
    s = .moisten ∧ w ∈ ["udapeṣaṃ pinaṣṭi","udapeṣam pinaṣṭi"] ∧
      w ∉ ["udakapeṣaṃ pinaṣṭi","udakapeṣam pinaṣṭi"] := by
  obtain ⟨⟨_,_,_,_,_,v,key,_,raw,_⟩,_,sp⟩ := (sound_complete ..).mp h
  have src : s = .moisten := by
    have a := v.2.1
    cases s <;> simp_all only [ToolKrt.Trigger,grind,reduceCtorEq,false_and,
      false_or,or_false]
  have kind : e.verb = .grind := by
    rw [grind] at key
    cases hv : e.verb <;> simp [hv,Verb.key] at key ⊢
  have left := raw.trans water
  refine ⟨src,?_⟩
  rcases sp with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> simp [stem,kind,left,Verb.present] <;> decide

private def event (r : Nonfinite.Root) : Frame :=
  {event := 5,agent := 1,scene := ⟨[1,2,3],[(1,2),(1,3)],[],[]⟩,
   efficacy := fun y => if y = 1 then 0 else 4,governor := 7,links := [(6,7),(7,8)],
   root := r,index := 11,main := some (r,11),mainAgent := 1,mainEvent := 5}

private def water : Tool := ⟨6,2,"udaka",.neuter,1,[.moistener]⟩
private def oil : Tool := ⟨8,3,"taila",.neuter,1,[.moistener]⟩
private def arrow : Tool := ⟨6,2,"śara",.masc,1,[]⟩

private def display (f : Frame) (ts : List Tool) :=
  ((grammar false f).run ts).map fun ((tr,_,_),w) => (tr.2.2.2,w)

theorem contrasts :
    display (event .pish) [water,oil] =
      [("udakena","udapeṣaṃ pinaṣṭi"),("udakena","udapeṣam pinaṣṭi"),
       ("tailena","tailapeṣaṃ pinaṣṭi"),("tailena","tailapeṣam pinaṣṭi")] ∧
    display (event .han) [arrow] = [("śareṇa","śaraghātaṃ hanti")] := by
  constructor <;> decide +kernel

theorem controls :
    display (event .pish) [{water with senses := [.other]}] = [] ∧
    display (event .pish) [{water with stem := "uda"}] = [] ∧
    display {event .pish with main := some (.han,11)} [water] = [] ∧
    display {event .pish with main := some (.pish,12)} [water] = [] ∧
    display {event .pish with links := [(7,8)]} [water,oil] =
      [("tailena","tailapeṣaṃ pinaṣṭi"),("tailena","tailapeṣam pinaṣṭi")] := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

end Panini.Whole.OneWord
