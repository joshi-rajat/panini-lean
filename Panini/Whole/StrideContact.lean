import Panini.Whole.StackForced
import Panini.Whole.PrefixVoice
import Panini.Whole.TimeEdge
import Panini.Whole.FinalLoss
import Panini.Certified.PronounScope
import Panini.Certified.RootChanges
import Panini.Certified.Technical

/-!
# Anu or sam before krīḍ in the ordinary agent present

PrefixVoice starts with an already classified left context and produces
the tail starting at the thematic vowel. Here the input has no such label.
Resolve one preceding lexical token at the same action, recover its pada
edge after avyaya su-luk, and use the real edge before k. Both spellings
of the nasal preserve the same marked tiṅ and its eventual pause outcome.
The counted controller and any associated pronoun are independent of the
companion in the instrumental sense. The latter is external to this span.

Kāśikā and Nyāsa on 1.3.21 contrast verbal anu with anu in accompaniment.
Kāśikā gives saṅkrīḍate and the noise reading saṅkrīḍanti for carts.
Bālamanoramā also gives saṃkrīḍati of a wheel. Follow the akūjane supplement.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.21.htm
For prādi, kriyāyoga, coexistence with gati and 1.4.85 see
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
For the connected m | k edge and the two final anusvāra outcomes see
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm

Assume ordinary position, joined recitation, the stipulated lexical base
krīḍ before thematic a, and the canonical singular su slot for a particle
when present. A missing slot cannot supply the lost affix. Use the final
s convention of FinalLoss at pause. No accent, extra doubling, other
preverbs, additional voice grants, Vedic variants or companion inflection.
Spaces are omitted even at nonverbal anu. Rejection means out of scope.
-/

namespace Panini.Whole.StrideContact
open Batch Certified Grammar Derivation
open B018 (Pada)

inductive Lexeme where
  | sam | anu
  deriving DecidableEq

def Lexeme.text : Lexeme → String
  | .sam => "sam"
  | .anu => "anu"

def Lexeme.code : Lexeme → B009.Preverb
  | .sam => .sam
  | .anu => .anu

inductive Reading where
  | play | noise | accompaniment
  deriving DecidableEq

structure Input where
  word : Lexeme
  reading : Reading
  reference : Certified.Particles.Reference := .nonSubstantial
  event : Nat
  related : List Nat
  su : Bool := true
  party : Personal.Party
  associate : Option B018.Associate := none
  time : Tense.Calendar

def act (x : Input) : Certified.Particles.Action := ⟨x.event,.other "krīḍ",false⟩

def token (x : Input) : Stack.Token :=
  ⟨x.word.text,if x.reading = .accompaniment then .association else .other,
   x.reference,x.related⟩

def companion (x : Input) := Stack.designates (act x) true (token x)
def verbal (x : Input) := Stack.bit (act x) true (token x)

def Company (x : Input) := x.word = .anu ∧ x.reading = .accompaniment

theorem member (x : Input) :
    Stack.Member (token x) ↔ x.reference = .nonSubstantial := by
  have l : x.word.text ∈ B015.pradi := by cases x.word <;> decide
  exact and_iff_right l

theorem company_iff (x : Input) : companion x = true ↔
    x.reference = .nonSubstantial ∧ Company x := by
  rw [companion,Stack.is_kp]
  cases w : x.word <;> cases r : x.reading <;>
    simp [Stack.KP,token,Stack.context,B017.candidates,Company,w,r,Lexeme.text,Stack.key]

theorem verbal_iff (x : Input) :
    verbal x = true ↔ x.reference = .nonSubstantial ∧ x.event ∈ x.related ∧ ¬Company x := by
  have k : Stack.KP (act x) true (token x) ↔
      x.reference = .nonSubstantial ∧ Company x :=
    (Stack.is_kp ..).symm.trans (company_iff x)
  rw [verbal,Stack.bit_iff _ _ _ (by simp [act]),Stack.Prefix,Stack.Basis,member,k]
  change (_ ∧ x.event ∈ x.related) ∧ _ ↔ _
  by_cases h : x.reference = .nonSubstantial <;> simp [h]

def left (x : Input) : B009.Left :=
  if verbal x then .upasarga x.word.code
  else if companion x then .karmapravacaniya x.word.code
  else .separateWord

/-- The lost occurrence is the one retained for the whole-word test.
Its s is not a phonetic neighbor of k. -/
def indeclinable (x : Input) :=
  let names := if Stack.registered (act x) (token x) then [x.word.text] else []
  PronounScope.lexical ⟨⟨[],names⟩,x.word.text⟩

def erased (x : Input) :=
  x.su && RootChanges.avyayaBase
    ⟨if indeclinable x then .otherAvyaya else .other,false,.sup .first .sg,.luk⟩

def slot (x : Input) : Technical.Test :=
  ⟨if erased x then Technical.erased 0 (.named .luk) else ⟨none,[],.plain⟩,
   .suffix [0],.other,0⟩

def pada (x : Input) :=
  Bases.word (if Technical.retain (slot x)
    then [.material x.word.text,.affix (.sup 0)] else [.material x.word.text])

theorem luk_iff (x : Input) :
    erased x = true ↔ x.su = true ∧ x.reference = .nonSubstantial := by
  have i : indeclinable x = true ↔ x.reference = .nonSubstantial := by
    simp [indeclinable,PronounScope.exactLexical.iff_spec,PronounScope.lexicalSpec,
      Stack.registered_iff,member,List.mem_ite_nil_right]
  by_cases h : x.reference = .nonSubstantial <;>
    simp [erased,RootChanges.exactAvyaya.iff_spec,RootChanges.avyayaSpec,i,h]

-- connects: Panini.Certified.Technical | Panini.Certified.Bases | boundary | Recover a pada from the actual lost particle suffix without reintroducing its phoneme.
theorem boundary (x : Input) :
    (pada x = true ↔ x.su = true ∧ x.reference = .nonSubstantial) ∧
    Technical.retain {(slot x) with need := .phonetic .s} = false := by
  have e : Technical.retain (slot x) = true ↔ erased x = true := by
    rw [Technical.exactRetention.iff_spec]
    cases h : erased x <;>
      simp [Technical.retained,Technical.evidence,Technical.forbidden,Technical.whole,
        Technical.unheard,Technical.erased,slot,h]
  constructor
  · rw [← luk_iff,pada]
    simp only [e]
    cases erased x
    · rfl
    · exact iff_of_true ((Bases.exactWord.iff_spec _).mpr
        (.inl ⟨[.material x.word.text],0,rfl⟩)) rfl
  · unfold slot
    split <;> rfl

def Coherent (x : Input) :=
  (x.reading = .noise → x.word = .sam) ∧ (x.reading = .accompaniment → x.word = .anu)

def Setup (x : Input) :=
  x.su = true ∧ x.reference = .nonSubstantial ∧ Coherent x ∧
    (x.event ∈ x.related ∨ Company x)

def ready (x : Input) :=
  pada x && (x.reading != .noise || x.word == .sam) &&
  (x.reading != .accompaniment || x.word == .anu) && (verbal x || companion x)

theorem ready_iff (x : Input) : ready x = true ↔ Setup x := by
  simp only [ready,Bool.and_eq_true,Bool.or_eq_true,(boundary x).1,
    verbal_iff,company_iff,bne_iff_ne,beq_iff_eq,Setup,Coherent]
  by_cases c : Company x <;> by_cases h : x.reference = .nonSubstantial <;>
    cases x.reading <;> simp [c,h,and_assoc]

def request (x : Input) : PrefixVoice.Input :=
  {root := .krid, party := x.party, associate := x.associate, time := x.time,
   event := x.event, left := [left x],
   meaning := if x.reading = .noise then .noise else .other}

theorem classified {x : Input} (h : Setup x) :
    left x = if x.reading = .accompaniment then .karmapravacaniya .anu
      else .upasarga x.word.code := by
  by_cases c : x.reading = .accompaniment
  · have w := h.2.2.1.2 c
    have k : Company x := ⟨w,c⟩
    simp [left,verbal_iff,company_iff,h.2.1,k,c,w,Lexeme.code]
  · have k : ¬Company x := fun z => c z.2
    simp [left,verbal_iff,h.2.1,h.2.2.2.resolve_right k,k,c]

-- connects: Panini.Whole.StackForced | Panini.Whole.PrefixVoice | middle_iff | Association removes the verbal anu despite proximity. The sam noise restriction instead leaves the preverb in place.
theorem middle_iff {x : Input} (h : Setup x) :
    PrefixVoice.RequiresMiddle (request x) ↔ x.reading = .play := by
  have near (u : B009.Preverb) : PrefixVoice.Near (request x) u ↔
      B009.preverb [left x] = some u := (B009.preverb_iff _ _).symm
  have ok := h.2.2.1
  simp only [PrefixVoice.RequiresMiddle,near,classified h]
  cases w : x.word <;> cases r : x.reading <;>
    simp [Coherent,w,r,request,B009.preverb,Lexeme.code] at ok ⊢

def voice (x : Input) : Pada := if x.reading = .play then .atmane else .parasmai

theorem series_iff {x : Input} (h : Setup x) (p : Pada) :
    PrefixVoice.Licensed (request x) p ↔ p = voice x := by
  cases p <;> by_cases r : x.reading = .play <;>
    simp [PrefixVoice.Licensed,middle_iff h,voice,r]

/-! The contact takes the actual onset of the inflected word. TimeEdge's
enumerator works for k, but its dental/labial printer cannot print ṅ. -/

def printNasal : B200.Segment → String
  | .bare .«ṅ» => "ṅ"
  | s => Repetition.nasalText s

theorem printer_limit : Repetition.nasalText (.bare .«ṅ») = "" ∧
    printNasal (.bare .«ṅ») = "ṅ" := ⟨rfl,rfl⟩

-- connects: Panini.Whole.TimeEdge | Panini.Whole.CommandEdge | velar | At the new velar onset the general final nasal test allows precisely anusvāra and ṅ.
theorem velar (s : B200.Segment) : s ∈ Repetition.normalized .k ↔
    s = .anusvara ∨ s = .bare .«ṅ» := by
  rw [Repetition.normalized,List.mem_filter,Oblation.nasal_iff]
  have m : Sibilants.FinalMSpec (Meal.nasal .k) :=
    (Sibilants.exactFinalM.iff_spec _).mp rfl
  have alternatives : B200.parasavarna .anusvara .k true =
      [.anusvara,.bare .«ṅ»] := rfl
  simp [alternatives,m,Consonants.wordNasalSpec,Oblation.nasalSite,Consonants.NasalPartner]

def contacts (u v : String) : List String :=
  if u.data.getLast? = some 'm' ∧ v.data.head? = some 'k' then
    (Repetition.normalized .k).map fun n => u.dropRight 1 ++ printNasal n
  else [u]

def Initial : Lexeme → String → Prop
  | .sam, a => a = "saṃ" ∨ a = "saṅ"
  | .anu, a => a = "anu"

theorem contact_iff (l : Lexeme) (y a : String) :
    a ∈ contacts l.text ("krīḍ" ++ y) ↔ Initial l a := by
  have onset : ("krīḍ" ++ y).data.head? = some 'k' := rfl
  cases l with
  | anu => exact List.mem_singleton
  | sam =>
    change a ∈ contacts "sam" ("krīḍ" ++ y) ↔ _
    rw [contacts,if_pos ⟨rfl,onset⟩,List.mem_map]
    simp only [velar,Initial]
    constructor
    · rintro ⟨n,rfl|rfl,e⟩
      · exact .inl e.symm
      · exact .inr e.symm
    · rintro (rfl|rfl)
      · exact ⟨.anusvara,.inl rfl,rfl⟩
      · exact ⟨.bare .«ṅ»,.inr rfl,rfl⟩

/-! Independent history and spelling tests. -/
def Domain (x : Input) := Setup x ∧ Tense.Present x.time ∧ x.party.count ≠ 0

def Cell (t : PrefixVoice.Trace) : Personal.Agreement := ⟨t.marked.person,t.marked.number⟩

def Finite (x : Input) (t : PrefixVoice.Trace) (y : String) :=
  Tense.Present x.time ∧ t.series = voice x ∧
    Agreement.CertifiedChoice x.party x.associate t.series t.marked ∧
    PrefixVoice.Intermediate (Cell t) t.series t.beforeContact ∧
    y = VerbalStem.expected .lat (Cell t) t.series

theorem finite_iff {x : Input} (h : Setup x) (t : PrefixVoice.Trace) (y : String) :
    (t,y) ∈ PrefixVoice.run (request x) ↔ Finite x t y := by
  rw [PrefixVoice.run_iff]
  simp only [PrefixVoice.Allows,series_iff h,Finite,Cell,PrefixVoice.Domain]
  simp [request]

abbrev Trace := PrefixVoice.Trace × String × String

def Allows (x : Input) (t : Trace) (w : String) :=
  Setup x ∧ Finite x t.1 t.2.1 ∧ Initial x.word t.2.2 ∧
    FinalLoss.Paused (t.2.2 ++ "krīḍ" ++ t.2.1) w

def finish (l : Lexeme) (z : PrefixVoice.Trace × String) : List (Trace × String) :=
  if Bases.word [.material "krīḍ",.affix (.ting z.1.marked.index)] then
    (contacts l.text ("krīḍ" ++ z.2)).map fun a =>
      ((z.1,z.2,a),FinalLoss.pause (a ++ "krīḍ" ++ z.2))
  else []

theorem endWord (t : PrefixVoice.Trace) :
    Bases.word [.material "krīḍ",.affix (.ting t.marked.index)] = true :=
  (Bases.exactWord.iff_spec _).mpr (.inr ⟨[.material "krīḍ"],_,rfl⟩)

def run (x : Input) :=
  if ready x then (PrefixVoice.run (request x)).flatMap (finish x.word) else []

-- connects: Panini.Whole.PrefixVoice | Panini.Whole.FinalLoss | exact | The selected tiṅ supplies the end of the joined krīḍ spelling including final s before pause.
theorem exact (x : Input) (t : Trace) (w : String) : (t,w) ∈ run x ↔ Allows x t w := by
  obtain ⟨u,y,a⟩ := t
  unfold run
  split
  · rename_i hr
    have h := (ready_iff x).mp hr
    simp only [List.mem_flatMap,Prod.exists,finish,endWord,if_true,List.mem_map,
      Prod.mk.injEq,contact_iff,finite_iff h,Allows,h,true_and,FinalLoss.pause_iff]
    constructor
    · rintro ⟨_,_,f,_,i,⟨rfl,rfl,rfl⟩,e⟩
      exact ⟨f,i,e.symm⟩
    · rintro ⟨f,i,rfl⟩
      exact ⟨u,y,f,a,i,⟨rfl,rfl,rfl⟩,rfl⟩
  · rename_i hr
    simp [Allows,mt (ready_iff x).mpr hr]

theorem continues {x : Input} (h : Setup x) {t : PrefixVoice.Trace} {y : String}
    (f : (t,y) ∈ PrefixVoice.run (request x)) :
    ∃ a w, ((t,y,a),w) ∈ run x := by
  have i : ∃ a, Initial x.word a := by
    cases x.word
    · exact ⟨"saṃ",.inl rfl⟩
    · exact ⟨"anu",rfl⟩
  obtain ⟨a,k⟩ := i
  exact ⟨a,_,(exact ..).mpr ⟨h,(finite_iff h ..).mp f,k,(FinalLoss.pause_iff ..).mpr rfl⟩⟩

theorem valid (x : Input) : PrefixVoice.Valid (request x) ↔
    Tense.Present x.time ∧ x.party.count ≠ 0 := by
  simp [PrefixVoice.Valid,PrefixVoice.Domain,request]

theorem progress (x : Input) : Domain x ↔ ∃ t w, Allows x t w := by
  constructor
  · rintro ⟨h,d⟩
    obtain ⟨t,y,k⟩ := (PrefixVoice.progress _).mp ((valid x).mpr d)
    obtain ⟨a,w,m⟩ := continues h ((PrefixVoice.run_iff ..).mpr k)
    exact ⟨_,w,(exact ..).mp m⟩
  · rintro ⟨⟨t,y,a⟩,_,h,f,_⟩
    exact ⟨h,(valid x).mp ((PrefixVoice.progress _).mpr
      ⟨t,y,(PrefixVoice.run_iff ..).mp ((finite_iff h ..).mpr f)⟩)⟩

def grammar : Pass Input Trace String := ⟨Domain,Allows,run,exact,progress⟩

/-- Fixed passes over finite evidence. There is at most one agreement cell
and exactly two tested replacements for final m at a successful sam edge. -/
theorem bound (x : Input) : (run x).length ≤ 2 ∧
    ((run x).length = 2 ↔ Domain x ∧ x.word = .sam) := by
  have n (z : PrefixVoice.Trace × String) :
      (finish x.word z).length = if x.word = .sam then 2 else 1 := by
    cases x.word <;> rfl
  obtain ⟨b,v⟩ := PrefixVoice.length (request x)
  rw [valid] at v
  unfold run
  split
  · rename_i hr
    have h := (ready_iff x).mp hr
    cases q : PrefixVoice.run (request x) with
    | nil =>
      have no := mt v.mpr (by simp [q])
      simp [Domain,h,no]
    | cons z zs =>
      rw [q,List.length_cons] at b
      have e : zs = [] := List.length_eq_zero_iff.mp (by omega)
      subst zs
      have i := v.mp (by simp [q])
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,n,Domain,h,i,true_and]
      cases x.word <;> simp [i.2]
  · rename_i hr
    simp [Domain,mt (ready_iff x).mpr hr]

/-- Read the full surface set directly from participant evidence. At a fixed
cell an alternative nasal is never a license to change the personal ending. -/
def spelling (a : Personal.Agreement) (p : Pada) (b : String) :=
  FinalLoss.pause (b ++ "krīḍ" ++ VerbalStem.expected .lat a p)

theorem words_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Setup x ∧ Tense.Present x.time ∧
      ∃ a, Personal.controller x.party x.associate = some a ∧
        ∃ b, Initial x.word b ∧ w = spelling a (voice x) b := by
  rw [grammar.realizes]
  change (∃ t, Allows x t w) ↔ _
  constructor
  · rintro ⟨⟨t,y,b⟩,h,⟨d,p,c,_,f⟩,i,z⟩
    have e := (Agreement.controls ..).mp c
    refine ⟨h,d,Cell t,e.1,b,i,?_⟩
    change y = VerbalStem.expected .lat (Cell t) t.series at f
    change t.series = voice x at p
    have out : w = FinalLoss.pause (b ++ "krīḍ" ++ y) := (FinalLoss.pause_iff ..).mp z
    rw [out,f,p]
    rfl
  · rintro ⟨h,d,a,c,b,i,rfl⟩
    let p := voice x
    let t : PrefixVoice.Trace :=
      ⟨p,Agreement.make p a.person a.number,(Personal.realize .lat a p).ending⟩
    refine ⟨(t,VerbalStem.expected .lat a p,b),h,⟨d,rfl,?_,?_,rfl⟩,i,?_⟩
    · exact (Agreement.controls ..).mpr ⟨c,rfl⟩
    · exact (PrefixVoice.intermediate_iff ..).mpr rfl
    · exact (FinalLoss.pause_iff ..).mpr rfl

private theorem disjoint (a : Personal.Agreement) (l : Lexeme) {b c : String}
    (h : Initial l b) (k : Initial l c) :
    spelling a .atmane b ≠ spelling a .parasmai c := by
  rcases a with ⟨p,n⟩
  cases l with
  | sam =>
    rcases h with rfl|rfl <;> rcases k with rfl|rfl <;>
      cases p <;> cases n <;> decide
  | anu =>
    change b = "anu" at h
    change c = "anu" at k
    subst b c
    cases p <;> cases n <;> decide

/-- The two readings produce disjoint sets in every cell, even after
allowing the two nasal spellings independently and applying final pause. -/
theorem distinguish {x y : Input} {w : String}
    (l : x.word = y.word) (r : x.reading = .play) (s : y.reading ≠ .play)
    (agree : Personal.controller x.party x.associate =
      Personal.controller y.party y.associate)
    (hw : w ∈ grammar.outputs x) : w ∉ grammar.outputs y := by
  intro k
  obtain ⟨_,_,a,v,b,i,f⟩ := (words_iff ..).mp hw
  obtain ⟨_,_,a',v',c,j,g⟩ := (words_iff ..).mp k
  have eq := Option.some.inj (v.symm.trans (agree.trans v'))
  subst a'
  rw [l] at i
  apply disjoint a y.word i j
  simpa only [voice,r,if_true,if_neg s] using f.symm.trans g

def sample (l : Lexeme) (r : Reading) : Input :=
  {word := l, reading := r, event := 9, related := [9], party := ⟨5,1⟩,
   time := ⟨10,6,4,⟨8,none⟩,[]⟩}

theorem witnessed :
    grammar.outputs (sample .sam .play) = ["saṃkrīḍate","saṅkrīḍate"] ∧
    grammar.outputs (sample .sam .noise) = ["saṃkrīḍati","saṅkrīḍati"] ∧
    grammar.outputs {sample .sam .noise with party := ⟨5,3⟩} =
      ["saṃkrīḍanti","saṅkrīḍanti"] ∧
    grammar.outputs {sample .sam .noise with party := ⟨5,2⟩} =
      ["saṃkrīḍataḥ","saṅkrīḍataḥ"] := ⟨rfl,rfl,rfl,rfl⟩

theorem priority :
    grammar.outputs (sample .anu .play) = ["anukrīḍate"] ∧
    grammar.outputs (sample .anu .accompaniment) = ["anukrīḍati"] ∧
    grammar.outputs {sample .anu .accompaniment with related := []} = ["anukrīḍati"] ∧
    grammar.outputs {sample .anu .play with related := []} = [] := ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    run {sample .sam .play with su := false} = [] ∧
    run {sample .sam .play with related := [8]} = [] ∧
    run {sample .sam .play with reference := .substance} = [] ∧
    run {sample .sam .play with party := ⟨5,0⟩} = [] ∧
    "samkrīḍate" ∉ grammar.outputs (sample .sam .play) ∧
    "saṅkrīḍate" ∉ grammar.outputs (sample .sam .noise) ∧
    "anukrīḍate" ∉ grammar.outputs (sample .anu .accompaniment) := by
  exact ⟨rfl,rfl,rfl,rfl,by decide,by decide,by decide⟩

end Panini.Whole.StrideContact
