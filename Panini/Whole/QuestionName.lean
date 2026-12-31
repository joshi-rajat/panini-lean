import Panini.Certified.InstrumentNames
import Panini.Certified.VerbAlternation
import Panini.Derivation.Markers
import Panini.Whole.Nominal

/-!
# Pasture and other masculine names from denotation to a declined word

Kāśikā and Nyāsa on 3.3.119 explicitly treat the listed gha formations
as exceptions to the coming ghañ of 3.3.121. Keep the Kāśikā's two
additional touchstones with the locus interpretation of InstrumentNames.
For the productive contrast take the Laghu on 3.3.121, where yogins
delight in the referent of rāma. The underlying dhātu is ram.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.119.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.121.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm

This extends the local pre-inflectional stipulations. Both suffixes expose
a. Only the second has the deleted ñ which licenses vṛddhi of the
penultimate a. Feed the surviving spelling into the full short-a masculine
paradigm, retaining both pause outcomes in the ablative singular.
This differs from YuVuStem's ci/lū contact with a glide substitution.
The neighbouring yuc cases are outside this interface.

Assume the conventional lexical readings and the already analysed role
of the derivative itself. Accept just the nine site keys of 119 and
unprefixed ram in the cited locus sense. No free gh(a)/ghañ extension
to other meanings, accents, or independent lyuṭ branch is tested here.
The internal junctions of the listed stems, including vyaja and saṃcara,
come from the stipulation itself. The case is supplied independently of
the role denoted by the kṛt. Use the ordinary paradigm with internally
settled IAST stems, the anusvāra spelling in saṃcara and no external
sandhi. Finite scans over nine entries, a two- or three-phone citation,
one root grade site and the terminating Nominal pass suffice.
-/

namespace Panini.Whole.QuestionName

open Batch Certified
open B054 (Site Affix)
open InstrumentNames
open Derivation

abbrev Proposal := Affix × String

def joy : Site := ⟨"","ram",.locus⟩

def keys : List Site := joy :: pasture.map Item.key

structure Request where
  frame : Frame
  cas : B063.Case
  count : Nat

def Domain (x : Request) : Prop :=
  0 < x.count ∧ IL x.frame ∧ x.frame.naming = true ∧ x.frame.site ∈ keys

def General (f : Frame) := IL f ∧ f.naming = true ∧ Hal f.site

/-- The first component of the proposal remains marked. Its spelling
is the stipulated stem or, for a regular name, the ungraded join. -/
def Wins (f : Frame) (p : Proposal) :=
  General f ∧ (Pasture ⟨f,p⟩ ∨ (f.site = joy ∧ p = (.ghan,f.site.root ++ "a")))

def pool (f : Frame) := prescribed pasture .gha f

theorem listed (f : Frame) (p : Proposal) :
    Pasture ⟨f,p⟩ ↔ IL f ∧ f.naming = true ∧ p.1 = .gha ∧
      ∃ it ∈ pasture, f.site = it.key ∧ p.2 = it.stem := by
  rw [← exactPasture.iff_spec, prescribed_iff]
  rfl

/-- Filtering the exception list by the complete lexical key leaves
exactly one entry when it succeeds, so a head test loses no reading. -/
theorem singleton {f : Frame} {p : Proposal} (h : Pasture ⟨f,p⟩) :
    pool f = [p] := by
  obtain ⟨hi,hn,ha,it,he,hk,hs⟩ := (listed f p).mp h
  have unique : ∀ i ∈ pasture,
      ((pasture.filter (fun e => e.key == i.key)).map fun e => (Affix.gha,e.stem)) =
        [(.gha,i.stem)] := by decide
  unfold pool prescribed
  rw [(il_iff f).mpr hi,hn,if_pos (by decide),hk,unique it he,← ha,← hs]

theorem found (f : Frame) (p : Proposal) :
    (pool f).head? = some p ↔ Pasture ⟨f,p⟩ := by
  constructor
  · intro h
    rw [← exactPasture.iff_spec, CompoundGender.check_iff]
    exact List.mem_of_mem_head? h
  · intro h
    rw [singleton h]
    rfl

theorem outside {f : Frame} (h : f.site = joy) : (pool f).head? = none := by
  unfold pool prescribed
  rw [h]
  split <;> rfl

def competes (f : Frame) := CompoundGender.check consonant ⟨f,.ghan⟩

theorem competes_iff (f : Frame) : competes f = true ↔ General f := by
  rw [competes,exactConsonant.iff_spec]
  simp [General]

theorem eligible {f : Frame} (hi : IL f) (hn : f.naming = true) (hk : f.site ∈ keys) :
    General f := by
  exact ⟨hi,hn,(hal_correct _).mp ((by decide : ∀ s ∈ keys, s.hal = true) _ hk)⟩

theorem overlap {f : Frame} {p : Proposal} (h : Pasture ⟨f,p⟩) :
    competes f = true ∧ f.site ≠ joy := by
  obtain ⟨hi,hn,_,it,he,hk,_⟩ := (listed f p).mp h
  refine ⟨(competes_iff f).mpr (eligible hi hn (List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨it,he,hk.symm⟩))),?_⟩
  intro e
  have m := (found _ _).mpr h
  rw [outside e] at m
  contradiction

/-! The grade-relevant information in a parsed suffix. Only gha and
ghañ can arrive here from the selector. -/
def citation (a : Affix) : List B008.Phone :=
  [.c (.stop .velar .voicedAsp),B008.oral .a] ++
    (if a = .ghan then [.c (.stop .palatal .nasal)] else [])

def log (a : Affix) := Markers.parse (.affix false false) (citation a)

def heard (a : Affix) := Markers.spell (Markers.audible (log a))

def suffix (a : Affix) : VerbAlternation.Suffix :=
  {cls := .ardha, text := (heard a).toList,
   marks := if (Markers.deleted (log a)).contains (.c (.stop .palatal .nasal))
      then [.ny] else []}

theorem markers (a : Affix) (h : a = .gha ∨ a = .ghan) :
    Markers.source (log a) = citation a ∧ heard a = "a" ∧
      (VerbAlternation.Marked (suffix a) ↔ a = .ghan) := by
  refine ⟨(Markers.accounting _ _).1,?_⟩
  rcases h with rfl | rfl <;> exact ⟨rfl,by unfold VerbAlternation.Marked; decide⟩

def choose (f : Frame) : Option Proposal :=
  if competes f then
    match (pool f).head? with
    | some p => some p
    | none => if f.site == joy then some (.ghan,f.site.root ++ heard .ghan) else none
  else none

theorem choose_iff (f : Frame) (p : Proposal) : choose f = some p ↔ Wins f p := by
  unfold choose Wins
  rw [← competes_iff]
  by_cases g : competes f = true
  · rw [if_pos g,and_iff_right g,← found]
    cases e : (pool f).head? with
    | none =>
      by_cases j : f.site = joy
      · simp [j,(markers .ghan (.inr rfl)).2.1,eq_comm]
      · simp [j]
    | some v =>
      have ne := (overlap ((found _ _).mp e)).2
      simp [ne]
  · simp [g]

theorem covers (f : Frame) :
    (∃ p, Wins f p) ↔ IL f ∧ f.naming = true ∧ f.site ∈ keys := by
  constructor
  · rintro ⟨p,⟨hi,hn,_⟩,h|⟨j,_⟩⟩
    · obtain ⟨_,_,_,it,he,hk,_⟩ := (listed _ _).mp h
      exact ⟨hi,hn,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨it,he,hk.symm⟩)⟩
    · exact ⟨hi,hn,List.mem_cons.mpr (.inl j)⟩
  · rintro ⟨hi,hn,hk⟩
    have g := eligible hi hn hk
    rcases List.mem_cons.mp hk with j | h
    · exact ⟨_,g,.inr ⟨j,rfl⟩⟩
    · obtain ⟨it,he,e⟩ := List.mem_map.mp h
      exact ⟨(.gha,it.stem),g,.inl ((listed _ _).mpr ⟨hi,hn,rfl,it,he,e.symm,rfl⟩)⟩

/-- Encode the root alone in the local SLP1 alphabet. The two exceptional
characters of these roots are ṇ and ṣ. -/
def phones (s : Site) := s.root.toList.map Integration.Retroflex.project

def trial (s : Site) (a : Affix) : VerbAlternation.Site :=
  let l := (phones s).dropLast.dropLast
  let v := (phones s).dropLast.getLast?.getD '?'
  let r := [(phones s).getLast?.getD '?']
  {left := l, trial := v, right := r, a := suffix a, out := l ++ ['A'] ++ r}

-- connects: Panini.Derivation.Markers | Panini.Certified.VerbAlternation | lengthens_iff | The deleted palatal nasal distinguishes the two homophonous affixes at a short penultimate a.
theorem lengthens_iff (s : Site) (a : Affix) (hk : s ∈ keys)
    (ha : a = .gha ∨ a = .ghan) :
    VerbAlternation.penultRun (trial s a) = true ↔ a = .ghan := by
  have shape : (phones s).dropLast.getLast?.getD '?' = 'a' :=
    (by decide : ∀ k ∈ keys, (phones k).dropLast.getLast?.getD '?' = 'a') s hk
  rw [VerbAlternation.exactPenult.iff_spec]
  simp [VerbAlternation.Penult,trial,shape,(markers a ha).2.2]

/-- Every stipulated name meets the general condition. Replacing just
its surviving suffix by that general competitor would activate 7.2.116
at the very same root site, even though the audible suffix is identical. -/
-- connects: Panini.Certified.InstrumentNames | Panini.Certified.VerbAlternation | priority | Only the displaced ghañ would lengthen the vowel at each site named by 3.3.119.
theorem priority {f : Frame} {p : Proposal} (h : Pasture ⟨f,p⟩) :
    competes f = true ∧ choose f = some p ∧ heard p.1 = heard .ghan ∧
    VerbAlternation.penultRun (trial f.site p.1) = false ∧
    VerbAlternation.penultRun (trial f.site .ghan) = true := by
  have c := (overlap h).1
  have w : Wins f p := ⟨(competes_iff _).mp c,.inl h⟩
  have hk := ((covers _).mp ⟨p,w⟩).2.2
  have ha := ((listed _ _).mp h).2.2.1
  refine ⟨c,(choose_iff _ _).mpr w,?_,?_,(lengthens_iff _ _ hk (.inr rfl)).mpr rfl⟩
  · rw [ha]
    rfl
  · rw [← Bool.not_eq_true,lengthens_iff _ _ hk (.inl ha),ha]
    decide

def realize (f : Frame) (p : Proposal) : String :=
  let q := trial f.site p.1
  if VerbAlternation.penultRun q then
    String.mk (q.out.map fun c => if c = 'A' then 'ā' else c) ++ heard p.1
  else p.2

def Realized (f : Frame) (p : Proposal) (s : String) :=
  (p.1 = .gha ∧ s = p.2) ∨
  (p.1 = .ghan ∧ s = String.mk (f.site.root.data.dropLast.dropLast ++
    ['ā'] ++ f.site.root.data.reverse.take 1 ++ ['a']))

-- connects: Panini.Certified.InstrumentNames | Panini.Certified.VerbAlternation | grade_iff | A surviving special gha bars the otherwise available penultimate vṛddhi of a competing ghañ.
theorem grade_iff {f : Frame} {p : Proposal} (h : Wins f p) (s : String) :
    realize f p = s ↔ Realized f p s := by
  have hk := ((covers f).mp ⟨p,h⟩).2.2
  rcases h.2 with hg | ⟨hj,rfl⟩
  · have ha := ((listed f p).mp hg).2.2.1
    have no : ¬ VerbAlternation.penultRun (trial f.site p.1) = true := by
      rw [lengthens_iff _ _ hk (.inl ha),ha]
      decide
    simp only [realize,if_neg no]
    simp [Realized,ha,eq_comm]
  · have r : realize f (.ghan,f.site.root ++ "a") = "rāma" := by
      unfold realize
      simp only [if_pos ((lengthens_iff f.site .ghan hk (.inr rfl)).mpr rfl),hj]
      rfl
    rw [r]
    have pat : String.mk (joy.root.data.dropLast.dropLast ++ ['ā'] ++
        joy.root.data.reverse.take 1 ++ ['a']) = "rāma" := rfl
    unfold Realized
    rw [hj,pat]
    simp [eq_comm]

theorem available {f : Frame} {p : Proposal} (h : Wins f p) :
    ∃ b, Nominal.BaseOf (realize f p) b := by
  have g := (grade_iff h _).mp rfl
  simp only [← Nominal.parse_iff,← Option.isSome_iff_exists]
  rcases h.2 with hg | ⟨hj,rfl⟩
  · obtain ⟨_,_,ha,it,he,_,hs⟩ := (listed _ _).mp hg
    have e : realize f p = p.2 := by simpa [Realized,ha] using g
    rw [e,hs]
    exact (by decide : ∀ i ∈ pasture,
      (Integration.Retroflex.base? i.stem).isSome = true) it he
  · have e : realize f (.ghan,f.site.root ++ "a") = "rāma" := by
      unfold realize
      rw [hj]
      rfl
    rw [e]
    decide

def next (x : Request) (s : String) : Nominal.Request := ⟨s,.masc,x.cas,x.count⟩

def prepare (x : Request) : Option (Proposal × Nominal.Request) :=
  if 0 < x.count then (choose x.frame).map fun p => (p,next x (realize x.frame p))
  else none

def Ready (x : Request) (p : Proposal) (m : Nominal.Request) :=
  0 < x.count ∧ Wins x.frame p ∧ ∃ s, Realized x.frame p s ∧ m = next x s

theorem ready_iff (x : Request) (p : Proposal) (m : Nominal.Request) :
    (p,m) ∈ (prepare x).toList ↔ Ready x p m := by
  by_cases pos : 0 < x.count
  · simp only [prepare,if_pos pos,Option.mem_toList,Option.mem_def,Option.map_eq_some',
      Prod.mk.injEq,choose_iff,Ready,and_iff_right pos]
    constructor
    · rintro ⟨p,h,rfl,rfl⟩
      exact ⟨h,_,(grade_iff h _).mp rfl,rfl⟩
    · rintro ⟨h,s,g,rfl⟩
      exact ⟨p,h,rfl,by rw [(grade_iff h s).mpr g]⟩
  · simp [prepare,Ready,pos]

def formation : Pass Request Proposal Nominal.Request where
  accepts := Domain
  allows := Ready
  run x := (prepare x).toList
  checked := ready_iff
  progress x := by
    constructor
    · rintro ⟨pos,hk⟩
      obtain ⟨p,h⟩ := (covers _).mpr hk
      exact ⟨p,_,pos,h,_,(grade_iff h _).mp rfl,rfl⟩
    · rintro ⟨p,_,pos,h,_⟩
      exact ⟨pos,(covers _).mp ⟨p,h⟩⟩

theorem feeds : formation.Feeds (Nominal.grammar false) := by
  rintro x p m ⟨pos,h,s,g,rfl⟩
  rw [← (grade_iff h s).mpr g]
  exact ⟨available h,pos⟩

def grammar := formation.chain (Nominal.grammar false) feeds

def Word (x : Request) (w : String) :=
  ∃ p s, Wins x.frame p ∧ Realized x.frame p s ∧
    ∃ n, Nominal.Numbered x.count n ∧
      (x.cas,n) ∈ Grammar.Paradigm.analyze s .masc w

-- connects: Panini.Certified.InstrumentNames | Panini.Whole.Nominal | sound_complete | A lexical exception or a surviving ghañ supplies the very stem whose inverse nominal analysis returns the requested case and number.
theorem sound_complete (x : Request) (w : String) :
    w ∈ grammar.outputs x ↔ Word x w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨p,m,h⟩,⟨_,a,s,g,rfl⟩,l⟩
    exact ⟨p,s,a,g,(Nominal.inverse (next x s) w).mp ⟨h,l⟩⟩
  · rintro ⟨p,s,a,g,n,num,cell⟩
    obtain ⟨h,l⟩ := (Nominal.inverse (next x s) w).mpr ⟨n,num,cell⟩
    have pos : 0 < x.count := by
      cases n <;> simp [Nominal.Numbered] at num <;> omega
    exact ⟨(p,next x s,h),⟨pos,a,s,g,rfl⟩,l⟩

theorem progress (x : Request) : Domain x ↔ ∃ w, Word x w := by
  simp only [← sound_complete,Pass.realizes]
  exact (grammar.progress x).trans (exists_comm)

theorem bound (x : Request) : (grammar.outputs x).length ≤ 2 := by
  rw [grammar,Pass.outputs_chain]
  change (((prepare x).toList.map Prod.snd).flatMap _).length ≤ 2
  cases prepare x with
  | none => exact Nat.zero_le _
  | some u =>
    simp only [Option.toList_some,List.map_cons,List.map_nil,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Nominal.agreement]
    unfold Grammar.Paradigm.derive?
    cases Integration.Retroflex.base? u.2.stem <;>
      cases Integration.NumberCase.number? u.2.count <;>
      simp [Grammar.Paradigm.alternatives] <;> split <;> decide

def sample (l r : String) (a : B054.Role) (c : B063.Case) (k : Nat) : Request :=
  ⟨exampleFrame l r a,c,k⟩

theorem examples :
    grammar.outputs (sample "go" "car" .locus .instr 1) = ["gocareṇa"] ∧
    grammar.outputs (sample "sam" "car" .instrument .loc 2) = ["saṃcarayoḥ"] ∧
    grammar.outputs (sample "" "vah" .instrument .instr 1) = ["vahena"] ∧
    grammar.outputs (sample "" "ram" .locus .instr 1) = ["rāmeṇa"] ∧
    grammar.outputs (sample "ni" "gam" .locus .abl 1) = ["nigamāt","nigamād"] := by
  decide +kernel

theorem further_names :
    grammar.outputs (sample "" "vraj" .instrument .nom 1) = ["vrajaḥ"] ∧
    grammar.outputs (sample "vi" "aj" .instrument .nom 1) = ["vyajaḥ"] ∧
    grammar.outputs (sample "ā" "paṇ" .locus .nom 1) = ["āpaṇaḥ"] ∧
    grammar.outputs (sample "" "kaṣ" .locus .nom 1) = ["kaṣaḥ"] ∧
    grammar.outputs (sample "ni" "kaṣ" .locus .nom 1) = ["nikaṣaḥ"] := by
  decide +kernel

theorem controls :
    let q := sample "go" "car" .locus .nom 1
    competes q.frame = true ∧ choose q.frame = some (.gha,"gocara") ∧
    "gocāraḥ" ∉ grammar.outputs q ∧
    "ramaḥ" ∉ grammar.outputs (sample "" "ram" .locus .nom 1) ∧
    grammar.outputs (sample "go" "car" .instrument .nom 1) = [] ∧
    grammar.outputs {q with frame.naming := false} = [] ∧
    grammar.outputs {q with frame.gender := .neuter} = [] ∧
    grammar.outputs {q with count := 0} = [] := by
  decide +kernel

end Panini.Whole.QuestionName
