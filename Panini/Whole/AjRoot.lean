import Panini.Whole.YuVuStem
import Panini.Whole.RuNoun
import Panini.Derivation.VerbalReplacements
import Panini.Certified.RootChanges
import Panini.Batch.B168

/-!
# The driver and the driving stick

Kāśikā 2.4.56 gives pravāyakaḥ, identified as ṇvul by Nyāsa.
At 2.4.57 it gives pravayaṇo daṇḍaḥ and prājano daṇḍaḥ. Nyāsa
explicitly reads the stick as an instrument. The isolated masculine
instrument forms below are predictions. Joined spelling omits spaces.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.56.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.57.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.133.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.117.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.114.htm

Ordinary pra + aj, two chosen kṛt branches, masculine nominative
singular. The intended role, count and nasal glide positions are supplied.
The optional accompanying word is the already inflected daṇḍaḥ used
with the instrument. No locus, tṛc, anīyar, other preverbs or accent.
Use the operative onset of aka/ana in testing val, keeping the original
marked suffix for the lyuṭ exception. This follows the obligatory ṇvul
reading in VerbalReplacements. Its drive_eq stops at stems and its
implement_eq considers the neuter accusative. Here the semantic grant
and parsed suffix determine the root paths and a new external contact.
-/

namespace Panini.Whole.AjRoot

open Batch Certified Derivation
open YuVuStem (Affix citation classification residue replacement)
open VerbalReplacements (Derivative drive drive_eq beforeKrt join pra)
open RootChanges (Edit)

structure Input where
  sense : ActionRelations.Sense
  staff : Bool
  count : Nat := 1
  nasalAt : List Nat := [0]

def agent (x : Input) : KrtFormation.Query :=
  let i : KrtFormation.Input := {key := "aj",preverbs := ["pra"],gender := .m}
  let r := if x.sense == .agent then KrtFormation.Role.agent else .object
  ⟨i,KrtFormation.assemble i r (Markers.spell (citation .nvul))⟩

def means (x : Input) : ActionRelations.Query :=
  let i : ActionRelations.Input :=
    {key := "aj",sounds := "aj",left.chain := [.pra],sense := x.sense,transitive := true}
  ⟨i,i.left,i.sounds,ActionRelations.add .lyut⟩

def grant (x : Input) : Affix → Bool
  | .nvul => !x.staff && KrtFormation.run KrtFormation.agents (agent x)
  | .lyut => x.sense != .locus &&
      ActionRelations.applyOne ActionRelations.instrumentOrLocusTest .lyut .ordinary (means x)

def Role (x : Input) : Affix → Prop
  | .nvul => x.sense = .agent ∧ x.staff = false
  | .lyut => x.sense = .means

theorem grant_iff (x : Input) (a : Affix) : grant x a = true ↔ Role x a := by
  cases a with
  | nvul =>
    rw [grant,Bool.and_eq_true,KrtFormation.exactAgents.iff_spec]
    simp [agent,KrtFormation.Parses,KrtFormation.assemble,Role,
      (YuVuStem.citations .nvul).2.1,and_comm]
  | lyut =>
    rw [grant,Bool.and_eq_true,ActionRelations.exactInstrumentOrLocus.iff_spec]
    cases h : x.sense <;> simp [means,Role,ActionRelations.InstrumentOrLocusReading,
      ActionRelations.Gives,ActionRelations.Result,ActionRelations.add,h]

def glide (x : Input) (a : Affix) : EndingChanges.Glide :=
  ⟨.afterRoot,residue a,x.nasalAt,replacement a⟩

def select (x : Input) := if x.sense == .agent then Affix.nvul else .lyut

def admitInput (x : Input) :=
  grant x (select x) && EndingChanges.glideRun (glide x (select x)) &&
  Nominal.acceptsNumber .nom x.count .sg

def Allows (x : Input) (a : Affix) :=
  Role x a ∧ 0 ∈ x.nasalAt ∧ x.count = 1

theorem selected {x : Input} {a : Affix} (h : Allows x a) : select x = a := by
  cases a with
  | nvul => simp [select,h.1.1]
  | lyut =>
    have e : x.sense = .means := h.1
    simp [select,e]

-- connects: Panini.Certified.ActionRelations | Panini.Whole.YuVuStem | admission | The 3.3.117 grant selects the nasal yu analysis independently of neuter action.
theorem admission (x : Input) : admitInput x = true ↔ Allows x (select x) := by
  have g (a : Affix) : EndingChanges.glideRun (glide x a) = true ↔ 0 ∈ x.nasalAt := by
    rw [EndingChanges.exactYuVu.iff_spec]
    cases a <;> simp [EndingChanges.YuVu,glide,replacement,(YuVuStem.citations _).2.2.1]
  simp only [admitInput,Bool.and_eq_true,grant_iff,g,Nominal.number_iff,
    Nominal.Numbered,Allows,and_assoc]

def query (a : Affix) (e : Edit) : RootChanges.Query :=
  {root := .aj,edit := e,first := if a == .lyut then .lyut else .other,
   ardha := Absolutives.assigns (classification a) .ardhadhatuka,
   valInitial := (replacement a).head?.any B168.valSound}

def permit (a : Affix) (e : Edit) :=
  RootChanges.ajGeneral (query a e) || RootChanges.ajLyut (query a e)

-- connects: Panini.Certified.Absolutives | Panini.Certified.RootChanges | alternatives | Neither suffix is tiṅ or śit. Only lyuṭ adds retention at the vowel onset.
theorem alternatives (a : Affix) (e : Edit) :
    permit a e = true ↔ e = .vi ∨ (a = .lyut ∧ e = .keep) := by
  have cl : Absolutives.assigns (classification a) .ardhadhatuka = true := by
    rw [Absolutives.exactRemainder.iff_spec]
    cases a <;> simp [Absolutives.RemainderSpec,classification,(YuVuStem.citations _).2.2.2]
  have onset : (replacement a).head?.any B168.valSound = false := by cases a <;> rfl
  rw [permit,Bool.or_eq_true,RootChanges.exactAj.iff_spec,RootChanges.exactAjLyut.iff_spec]
  simp only [RootChanges.ajSpec,RootChanges.ajLyutSpec,query,cl,onset]
  cases a <;> simp [or_assoc]

def edits (a : Affix) := [Edit.vi,.keep].filter (permit a)

theorem options (a : Affix) :
    edits a = if a = .lyut then [.vi,.keep] else [.vi] := by
  cases a <;> simp [edits,List.filter_cons,alternatives]

def kind : Affix → Derivative
  | .nvul => .agent
  | .lyut => .instrument

def current (e : Edit) : B030.Root := if e == .vi then .vI else .aj

/-- Specialize the continuation inside drive to one selected edit.
    The earlier grade, join, nasal path and preverb contraction are reused. -/
def branch (a : Affix) (e : Edit) : List String :=
  let joined := join (beforeKrt (kind a) (current e)) (replacement a)
  match joined.reverse with
  | 'a' :: 'n' :: xs => (B198.krtN .pra false (String.mk xs.reverse) "a").map pra
  | _ => [pra ("pra" ++ String.mk joined)]

-- connects: Panini.Certified.RootChanges | Panini.Derivation.VerbalReplacements | transfer | The licensed edits recover every old stem in order, including the dental n after retained j.
theorem transfer (a : Affix) :
    (edits a).flatMap (branch a) = drive (kind a) := by
  rw [options]
  cases a <;> rfl

def site (staff : Bool) (b : String) : Ru.Site :=
  {body := b,right := if staff then [.p .d,.p .a,.p .«ṇ»,.p .«ḍ»,.p .a] else []}

/-- The final visarga of the right word is supplied outside the phone list. -/
def contact (staff : Bool) (b : String) :=
  ((Ru.grammar Ru.chosen).outputs (site staff b)).map fun w =>
    w ++ (if staff then "ḥ" else "")

def heard (staff : Bool) (b : String) := b ++ (if staff then "odaṇḍaḥ" else "aḥ")

theorem junction (staff : Bool) (b : String) : contact staff b = [heard staff b] := by
  rw [contact,Ru.actual,Ru.schedule]
  cases staff
  · change [(b ++ "aḥ") ++ ""] = [b ++ "aḥ"]
    simp
  · change [(b ++ "odaṇḍa") ++ "ḥ"] = [b ++ "odaṇḍaḥ"]
    rw [String.append_assoc]
    rfl

def finish (x : Input) (s : String) :=
  ((prePause false).outputs ⟨s,.masc,.nom,x.count⟩).flatMap fun t =>
    (Ru.Noun.body? t).toList.flatMap (contact x.staff)

-- connects: Panini.Whole.PrePause | Panini.Whole.RuNoun | finish_eq | The masculine singular actually exposes as for the external change before daṇḍaḥ.
theorem finish_eq (x : Input) (h : x.count = 1) {s b : String} (k : Nominal.BaseOf s b) :
    finish x s = [heard x.staff b] := by
  rw [finish,pre_eq false ⟨s,.masc,.nom,x.count⟩ b .sg k h]
  have e : Ru.Noun.body? ⟨b,Nominal.underlying .masc .nom .sg⟩ = some b :=
    (Ru.Noun.eligible ..).mpr ⟨.inl ⟨rfl,rfl,rfl⟩,rfl⟩
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,e,Option.toList_some,junction]

def run (x : Input) :=
  let a := select x
  if admitInput x then ((edits a).flatMap (branch a)).flatMap (finish x) else []

def Reading (x : Input) (w : String) :=
  ∃ a, Allows x a ∧ ∃ s ∈ drive (kind a), ∃ b, Nominal.BaseOf s b ∧ w = heard x.staff b

theorem bases (a : Affix) {s : String} (h : s ∈ drive (kind a)) :
    ∃ b, Nominal.BaseOf s b := by
  rw [drive_eq] at h
  cases a <;> simp [kind] at h
  · subst s
    exact ⟨"pravāyak",(Nominal.parse_iff ..).mp rfl⟩
  · rcases h with rfl | rfl
    · exact ⟨"pravayaṇ",(Nominal.parse_iff ..).mp rfl⟩
    · exact ⟨"prājan",(Nominal.parse_iff ..).mp rfl⟩

-- connects: Panini.Derivation.VerbalReplacements | Panini.Whole.RuGrammar | sound_complete | The full old stem family survives the new semantic, count and contact constraints.
theorem sound_complete (x : Input) (w : String) : w ∈ run x ↔ Reading x w := by
  simp only [run,transfer,Reading]
  constructor
  · intro mem
    split at mem
    · rename_i ok
      have h := (admission x).mp ok
      obtain ⟨s,hs,hw⟩ := List.mem_flatMap.mp mem
      obtain ⟨b,k⟩ := bases _ hs
      rw [finish_eq x h.2.2 k] at hw
      exact ⟨_,h,s,hs,b,k,List.mem_singleton.mp hw⟩
    · simp at mem
  · rintro ⟨a,h,s,hs,b,k,rfl⟩
    have ok := (admission x).mpr (by rw [selected h]; exact h)
    rw [selected h,if_pos ok]
    exact List.mem_flatMap.mpr ⟨s,hs,by rw [finish_eq x h.2.2 k]; simp⟩

theorem progress (x : Input) : (∃ a, Allows x a) ↔ ∃ w, w ∈ run x := by
  constructor
  · rintro ⟨a,h⟩
    have ne : drive (kind a) ≠ [] := by rw [drive_eq]; cases a <;> simp [kind]
    obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨b,k⟩ := bases _ hs
    exact ⟨_,(sound_complete ..).mpr ⟨a,h,s,hs,b,k,rfl⟩⟩
  · rintro ⟨w,h⟩
    obtain ⟨a,g,_⟩ := (sound_complete ..).mp h
    exact ⟨a,g⟩

/-- Finite scans over the supplied nasal positions and two proposals,
    then one nominal and ru pass per stem. No recursive feedback. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  simp only [run,transfer]
  split
  · rename_i ok
    have h := (admission x).mp ok
    have one (s : String) (hs : s ∈ drive (kind (select x))) : (finish x s).length = 1 := by
      obtain ⟨b,k⟩ := bases _ hs
      rw [finish_eq x h.2.2 k]
      rfl
    rw [drive_eq] at one ⊢
    cases e : select x <;> rw [e] at one <;> simp [kind] at one ⊢
    · omega
    · omega
  · decide

theorem cited :
    run {sense := .agent,staff := false} = ["pravāyakaḥ"] ∧
    run {sense := .means,staff := true} = ["pravayaṇodaṇḍaḥ","prājanodaṇḍaḥ"] := by
  exact ⟨rfl,rfl⟩

theorem controls :
    RootChanges.ajGeneral (query .lyut .keep) = false ∧
    permit .lyut .keep = true ∧ permit .nvul .keep = false ∧
    RootChanges.ajLyut {(query .lyut .vi) with root := .other} = false ∧
    branch .lyut .vi = ["pravayaṇa"] ∧ branch .lyut .keep = ["prājana"] ∧
    run {sense := .means,staff := false} = ["pravayaṇaḥ","prājanaḥ"] ∧
    run {sense := .means,staff := true,nasalAt := [1]} = [] ∧
    run {sense := .means,staff := true,count := 2} = [] ∧
    run {sense := .object,staff := false} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.AjRoot
