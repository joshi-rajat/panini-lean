import Panini.Whole.LimitJoin
import Panini.Whole.MeasureJoin
import Panini.Certified.FirstAccent
import Panini.Certified.FinalAccent

/-!
# When the exclusion particle loses its accent

The Kāśikā on 6.2.33 assigns initial pitch to pari and apa, including
parisauvīram and apasauvīram among the examples of retention. On
6.2.121 it gives parikūlam, paritīram, paritūlam and parimūlam. The
Nyāsa there derives parikūlam from exclusion with the ablative kūlāt
and expressly settles the conflict in favour of the second member.
The accent contours below are inferences from these prescriptions.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.33.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.121.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.10.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.1.11.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.83.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.107.htm

LimitJoin ends at the live ending of each reading. Here the same
analysis, including its ordered supports and ending, controls access
to both competing peaks and to the final a + am junction. The phrase
returns its two stems and live ablative, without compound pitch or
phrase sandhi. MeasureJoin supplies just the ordinary am contraction.
DirectionTone concerns external-referent compounds. EndTone treats
genitive compounds with a different gender and accent competition.

Scope is the five consonant-initial short-a keys below, interpreted as
ordinary nonpronominal nouns with no aluk, intervening stem change,
samāsānta, or other special pitch. Meaning, distinct token links and
internal number come from analysis. As in LimitJoin we study a fixed
external first singular on the compound. No particle repetition,
Vedic options, secondary recitation pitches, or external sandhi. This
does not treat the other three 6.2.121 members or 6.2.117–120.
-/

namespace Panini.Whole.MindTone

open Certified
open FirstAccent (Contour high)
open Batch.B134 (width)
open LimitJoin (Input Trace)

def nouns := ["kūla","tīra","tūla","mūla","sauvīra"]

def Pair (x : Input) :=
  (x.particle = .pari ∨ x.particle = .apa) ∧ x.stem ∈ nouns

def Domain (x : Input) :=
  Pair x ∧ x.reading = .exclusion ∧ LimitJoin.Linked x

def inScope (x : Input) :=
  (x.particle == .pari || x.particle == .apa) && nouns.contains x.stem

theorem scope_iff (x : Input) : inScope x = true ↔ Pair x := by
  simp [inScope,Pair]

theorem support (x : Input) : inScope x = true ∧ LimitJoin.Domain x ↔ Domain x := by
  rw [scope_iff]
  constructor
  · rintro ⟨p,(⟨_,r⟩ | ⟨a,_⟩),l,_⟩
    · exact ⟨p,r,l⟩
    · rcases p.1 with e|e <;> simp [e] at a
  · rintro ⟨p,e,l⟩
    refine ⟨p,.inl ⟨p.1.symm,e⟩,l,?_⟩
    rw [LimitJoin.Short,← List.getLast?_eq_some_iff]
    have h := p.2
    simp [nouns] at h
    rcases h with h|h|h|h|h <;> rw [h] <;> decide

def particle (x : Input) := (LimitJoin.first x).stem

theorem particle_key (x : Input) (h : Pair x) :
    particle x = "pari" ∨ particle x = "apa" := by
  rcases h.1 with e|e <;> simp [particle,LimitJoin.first,e]

def original : Contour := [high,none]

def kept (n : String) : Contour := original ++ List.replicate (width n) none

def retain (p n : String) (r : LimitJoin.Reading) :=
  FirstAccent.run FirstAccent.exclusion .retain
    ⟨{first := p,second := n,kind := .avyayibhava,
      senses := if r = .exclusion then [.excluding] else []},original,width n,kept n⟩

theorem retention (p n : String) (r : LimitJoin.Reading) :
    retain p n r = true ↔ (p = "pari" ∨ p = "apa") ∧ r = .exclusion := by
  rw [retain,FirstAccent.exactExclusion.iff_spec]
  by_cases e : r = .exclusion <;>
    simp [FirstAccent.Exclusion,e,FirstAccent.Event,FirstAccent.Realizes,
      FirstAccent.Preserved,FirstAccent.low_iff,kept,original,high]

/-- Neither prescription copies the original vowels of the noun.
The lexical pitch field there is unused. Its slot count matters. -/
def frame (p n : String) : FinalAccent.Frame :=
  {left := ⟨p,{lexical := .high},[{lexical := .low}]⟩,
   right := ⟨n,{lexical := .low},List.replicate (width n - 1) {lexical := .low}⟩,
   kind := .avyayibhava}

def front (p n : String) := FinalAccent.score (frame p n) .rightFirst

def shift (p n : String) :=
  FinalAccent.run .rightFirst
    (FinalAccent.stems .avyayibhava ["kūla","tīra","tūla","mūla","śālā","akṣa","sama"])
    ⟨frame p n,front p n⟩

abbrev Listed (n : String) :=
  n = "kūla" ∨ n = "tīra" ∨ n = "tūla" ∨ n = "mūla"

theorem shift_iff (p n : String) (h : n ∈ nouns) :
    shift p n = true ↔ Listed n := by
  rw [shift,FinalAccent.exactAdverb.iff_spec,FinalAccent.Assign,FinalAccent.pattern_iff]
  simp [nouns] at h
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [Listed,front,frame]

def mark : FinalAccent.Pitch → Option Batch.B134.Pitch
  | .low => none
  | .high => high
  | .svarita => some .svarita

def selected (p n : String) : Contour :=
  if shift p n then (front p n).map mark else kept n

/-- A positional specification, with every non-primary position low.
It requires explicit evidence for either location, independently of
the priority test and of the generated score. -/
def Pitch (n : String) (c : Contour) :=
  (Listed n ∧ ∃ l r, FirstAccent.Low l 2 ∧ FirstAccent.Low r (width n - 1) ∧
    c = l ++ high :: r) ∨
  (n = "sauvīra" ∧ FirstAccent.Preserved [high,none] (width n) c)

theorem selected_iff (p n : String) (h : n ∈ nouns) (c : Contour) :
    c = selected p n ↔ Pitch n c := by
  have k : n = "sauvīra" ↔ ¬ Listed n := by
    simp [nouns] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> decide
  by_cases a : Listed n <;>
    simp [selected,shift_iff p n h,Pitch,k,a,FirstAccent.Preserved,FirstAccent.low_iff,
      original,kept,front,frame,FinalAccent.score,FinalAccent.mute,FinalAccent.Member.all,
      List.map_replicate,mark]

inductive Output where
  | word (text : String) (tones : Contour)
  | phrase (first second ending : String)
  deriving DecidableEq, Repr

def joinText (p n : String) (long : Bool) :=
  p ++ (if long then n.dropRight 1 ++ "ām" else n ++ "m")

/-- The phrase never reaches the compound accent competition. On
the joined branch we require a genuine retention proposal before
arbitrating, and only actual outer am enters the contraction. -/
def finish (r : LimitJoin.Reading) (a : String) : CompoundClass.Result → List Output
  | .free u v => [.phrase u.stem v.stem a]
  | .joined .avyayibhava u v =>
    if a = "am" ∧ retain u.stem v.stem r = true then
      MeasureJoin.vowels.map fun long =>
        .word (joinText u.stem v.stem long) (selected u.stem v.stem)
    else []
  | .joined _ _ _ => []

def surface (x : Input) := particle x ++ (x.stem ++ "m")

def compound (x : Input) := Output.word (surface x) (selected (particle x) x.stem)

def separate (x : Input) :=
  Output.phrase (particle x) x.stem (LimitJoin.freeEnding x.number)

-- connects: Panini.Certified.FirstAccent | Panini.Certified.FinalAccent | priority | For an exclusion compound the licensed initial particle accent yields to the kūla group, with only the contracted outer am surviving.
theorem priority (x : Input) (d : Domain x) (o : Output) :
    o ∈ finish x.reading "am" (LimitJoin.joined x .abl) ↔
    ∃ c, Pitch x.stem c ∧ o = .word (surface x) c := by
  have h := (retention (particle x) x.stem x.reading).mpr ⟨particle_key x d.1,d.2.1⟩
  change o ∈ (if "am" = "am" ∧ retain (particle x) x.stem x.reading = true then
    MeasureJoin.vowels.map fun long =>
      Output.word (joinText (particle x) x.stem long) (selected (particle x) x.stem)
    else []) ↔ _
  simp [h,MeasureJoin.vowels_eq,← selected_iff (particle x) x.stem d.1.2,joinText,surface]

def run (x : Input) : List (Trace × Output) :=
  if inScope x then (LimitJoin.run x).flatMap fun (t,a) =>
    (finish x.reading a t.2).map fun o => (t,o)
  else []

def Evidence (x : Input) (t : Trace) (o : Output) :=
  Domain x ∧ t.1 = .abl ∧
   ((t.2 = LimitJoin.joined x .abl ∧
      ∃ c, Pitch x.stem c ∧ o = .word (surface x) c) ∨
    (t.2 = LimitJoin.free x .abl ∧ o = separate x))

theorem reject (x : Input) (h : ¬Domain x) : run x = [] := by
  unfold run
  split
  · rename_i s
    rw [LimitJoin.reject x (fun a => h ((support x).mp ⟨s,a⟩))]
    rfl
  · rfl

-- connects: Panini.Whole.LimitJoin | Panini.Certified.FinalAccent | complete | Only the actual joined branch of the governed ablative receives a whole-word score, while the external ablative remains separate.
theorem complete (x : Input) (t : Trace) (o : Output) :
    (t,o) ∈ run x ↔ Evidence x t o := by
  by_cases d : Domain x
  · have s := (support x).mpr d
    rw [run,if_pos s.1,LimitJoin.both x s.2]
    rcases t with ⟨c,r⟩
    have f : finish x.reading (LimitJoin.freeEnding x.number) (LimitJoin.free x .abl) =
        [separate x] := rfl
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
      List.mem_map,Prod.mk.injEq,priority x d,f,List.mem_singleton,Evidence,d]
    simp [and_assoc,and_or_left]
    constructor
    · rintro (⟨a,k,e,j,rfl⟩ | ⟨e,f,b⟩)
      · exact .inl ⟨e.symm,j.symm,k⟩
      · exact .inr ⟨e.symm,f.symm,b.symm⟩
    · rintro (⟨e,j,k⟩ | ⟨e,f,b⟩)
      · exact .inl ⟨o,k,e.symm,j.symm,rfl⟩
      · exact .inr ⟨e.symm,f.symm,b.symm⟩
  · simp [reject x d,Evidence,d]

theorem progress (x : Input) : Domain x ↔ ∃ t o, Evidence x t o := by
  constructor
  · intro d
    exact ⟨(.abl,LimitJoin.joined x .abl),compound x,d,rfl,.inl ⟨rfl,_,
      (selected_iff (particle x) x.stem d.1.2 _).mp rfl,rfl⟩⟩
  · rintro ⟨_,_,h⟩
    exact h.1

def grammar : Pass Input Trace Output := ⟨Domain,Evidence,run,complete,progress⟩

/-- Neither input alternative is silently discarded. -/
theorem continues (x : Input) (s : Pair x) (t : Trace) (a : String)
    (m : (t,a) ∈ LimitJoin.run x) :
    ∃ o, o ∈ finish x.reading a t.2 ∧ (t,o) ∈ run x := by
  have e := (LimitJoin.complete x t a).mp m
  have h := (scope_iff x).mpr s
  have d := (support x).mp ⟨h,e.1⟩
  have k : ∃ o, o ∈ finish x.reading a t.2 := by
    rcases e.2.2 with ⟨r,rfl⟩|⟨r,rfl⟩
    · rw [r]
      exact ⟨compound x,(priority x d _).mpr
        ⟨_,(selected_iff (particle x) x.stem s.2 _).mp rfl,rfl⟩⟩
    · rw [r]
      exact ⟨separate x,List.mem_singleton.mpr rfl⟩
  obtain ⟨o,fo⟩ := k
  rw [run,if_pos h]
  exact ⟨o,fo,List.mem_flatMap.mpr ⟨(t,a),m,List.mem_map.mpr ⟨o,fo,rfl⟩⟩⟩

/-- Zero-based vowel 2 is the first vowel of the noun. Its high
pitch is observable exactly on the listed heads. We count au once
in sauvīra and check the count against the actual contracted text. -/
theorem audible (x : Input) (t : Trace) (w : String) (c : Contour)
    (m : (t,.word w c) ∈ run x) :
    t.2 = LimitJoin.joined x .abl ∧ c.length = width w ∧
      (c[2]? = some high ↔ Listed x.stem) ∧
      (c[0]? = some high ↔ x.stem = "sauvīra") := by
  obtain ⟨d,_,⟨r,v,k,e⟩|⟨_,e⟩⟩ := (complete ..).mp m
  · cases e
    refine ⟨r,?_⟩
    rcases k with ⟨l,b,f,hb,hf,rfl⟩|⟨n,b,hb,rfl⟩
    · rw [FirstAccent.low_iff] at hb hf
      rw [hb,hf,surface]
      rcases particle_key x d.1 with p|p <;> rw [p] <;>
        rcases l with n|n|n|n <;> rw [n] <;> decide
    · rw [FirstAccent.low_iff] at hb
      rw [hb,surface,n]
      rcases particle_key x d.1 with p|p <;> rw [p] <;> decide
  · contradiction

/-- Seven case probes and at most two structures per case in LimitJoin,
then two local pitch probes and one finite contraction search. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  by_cases d : Domain x
  · have s := (support x).mpr d
    have h := (retention (particle x) x.stem x.reading).mpr ⟨particle_key x d.1,d.2.1⟩
    unfold particle at h
    simp [run,s.1,LimitJoin.both x s.2,LimitJoin.joined,LimitJoin.free,finish,
      LimitJoin.second,h,MeasureJoin.vowels_eq]
  · simp [reject x d]

private def bank : Input := ⟨.pari,.exclusion,"kūla",.sg,7,3,[(3,7)]⟩
private def land : Input := {bank with stem := "sauvīra",number := .pl}

example : grammar.outputs bank =
    [.word "parikūlam" [none,none,high,none],.phrase "pari" "kūla" "āt"] := by decide

example : grammar.outputs land =
    [.word "parisauvīram" [high,none,none,none,none],.phrase "pari" "sauvīra" "bhyas"] :=
  by decide

example : grammar.outputs {bank with stem := "tīra"} =
    [.word "paritīram" [none,none,high,none],.phrase "pari" "tīra" "āt"] := by decide

example : grammar.outputs {land with particle := .apa} =
    [.word "apasauvīram" [high,none,none,none,none],.phrase "apa" "sauvīra" "bhyas"] :=
  by decide

example : retain "pari" "kūla" .exclusion = true ∧
    .word "parikūlam" [high,none,none,none] ∉ grammar.outputs bank ∧
    .word "parikūlām" [none,none,high,none] ∉ grammar.outputs bank := by decide

example : run {bank with reading := .landmark} = [] ∧
    run {bank with links := [(3,8)]} = [] ∧ run {bank with stem := "śālā"} = [] := by decide

end Panini.Whole.MindTone
