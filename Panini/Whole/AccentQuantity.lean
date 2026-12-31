import Panini.Whole.PlutaReading
import Panini.Certified.Quantity
import Panini.Whole.Pass

/-!
# Timed observations to the pitch of a word in the Subrahmaṇyā

The caller gives an ordered passage of SLP1 word bodies and one unsegmented
stream of high/low half-mātrās per word, covering vowels only. These are
observations of the *incoming* accent pattern, including dependent svaritas.
No positions, accent names, vowel boundaries or exceptional tags are supplied.
Read the actual phones, recover the cuts from their quantities, classify
each cut and only then choose the reading of the whole passage.

This is the study setting of Kāśikā on 1.2.36–38. It also allows a projection
onto an excerpt of that reading. The lexical convention for formula excerpts
is that deva and brahman occur in the forms devā and brahmāṇa of the cited
continuous text, without homographs. Other spellings denote other words.
The input gives the text class and word boundaries. It does not need to be
a complete formula. We do not infer text identity, lexical correctness,
vocative accents, prior sandhi, svarita formation, ritual alternatives,
the later contact scan, or phonetic realization of a level reading.
The shared phoneme inventory excludes pluta, anusvāra and visarga.
For short svarita take the low-remainder reading, as in Certified.Quantity.

Kāśikā on register, combination and the initial high half-mātrā
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.29.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.30.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.31.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.32.htm

Free Vedic study, the named exception, and its two word exceptions
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.36.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.37.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.38.htm
-/

namespace Panini.Whole.AccentQuantity

open Batch Grammar.Phonemes
open B006 (Accent Register Nucleus WordTag Reading readings formulaAccent)
open Certified
open Certified.Quantity (Text)

abbrev Tape := List Register
abbrev Line := List Nucleus

def VoiceShape (s : Tape) : Accent → Prop
  | .udatta => s ≠ [] ∧ ∀ r ∈ s, r = .high
  | .anudatta => s ≠ [] ∧ ∀ r ∈ s, r = .low
  | .svarita =>
    (∃ r ∈ s, ∃ r' ∈ s, r ≠ r') ∧ s.head? = some .high ∧ ∀ r ∈ s.tail, r = .low

def Profile (v : B127.V) (s : Tape) (a : Accent) :=
  s.length = 2 * Pluta.duration v ∧ VoiceShape s a

/-- Two registers suffice for the name. Their order and duration still
have to pass the timing rule. -/
def recognize (v : B127.V) (s : Tape) : Option Accent :=
  let site := (ofVowel v).base
  let q := Pluta.quantity v
  (Quantity.identify ⟨[site],s⟩).filter fun a =>
    Quantity.measure ⟨[site],s.length,q⟩ &&
      (a != .svarita || Quantity.schedule ⟨site,q,a,s⟩)

theorem recognize_iff (v : B127.V) (s : Tape) (a : Accent) :
    recognize v s = some a ↔ Profile v s a := by
  have vowel : Quantity.vowel (ofVowel v).base := by
    unfold Quantity.vowel
    cases v <;> decide
  have one : Quantity.single [(ofVowel v).base] := ⟨_,rfl,vowel⟩
  have named (x : Accent) (q : Quantity.Voice) :
      Quantity.identify q = some x ↔ Quantity.names x q = true := by
    simp [Quantity.names]
  simp only [recognize,Option.filter_eq_some,Option.mem_def,named,
    Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,Quantity.exactMeasure.iff_spec,
    Quantity.measured,one,true_and,Quantity.exactTiming.iff_spec,Quantity.timed,vowel]
  cases a <;>
    simp [Quantity.exactHigh.iff_spec,Quantity.exactLow.iff_spec,
      Quantity.exactMixture.iff_spec,Quantity.uniform,Quantity.mixed,one,
      Profile,VoiceShape,Pluta.duration,and_assoc,and_left_comm,and_comm]

/-- Evidence by arbitrary cuts, with all samples accounted for. -/
def Partition : List B127.V → Tape → List Accent → Prop
  | [],s,as => s = [] ∧ as = []
  | v :: vs,s,a :: as => ∃ h t, s = h ++ t ∧ Profile v h a ∧ Partition vs t as
  | _ :: _,_,[] => False

def parse : List B127.V → Tape → Option (List Accent)
  | [],s => if s.isEmpty then some [] else none
  | v :: vs,s =>
    let n := 2 * Pluta.duration v
    (recognize v (s.take n)).bind fun a => (parse vs (s.drop n)).map (a :: ·)

-- connects: Panini.Whole.PlutaWeight | Panini.Certified.Quantity | parse_iff | The spelling's vowel quantities force the unique cuts of a flat tape before designation and svarita timing.
theorem parse_iff (vs : List B127.V) (s : Tape) (as : List Accent) :
    parse vs s = some as ↔ Partition vs s as := by
  induction vs generalizing s as with
  | nil => cases s <;> simp [parse,Partition,eq_comm]
  | cons v vs ih =>
    cases as with
    | nil => simp [parse,Partition,Option.bind_eq_some,Option.map_eq_some']
    | cons a as =>
      simp only [parse,Option.bind_eq_some,Option.map_eq_some',List.cons.injEq,
        recognize_iff,ih,Partition]
      constructor
      · rintro ⟨b,h,bs,t,rfl,rfl⟩
        exact ⟨_,_,(List.take_append_drop _ _).symm,h,t⟩
      · rintro ⟨h,t,rfl,k,r⟩
        rw [List.take_left' k.1,List.drop_left' k.1]
        exact ⟨_,k,_,r,rfl,rfl⟩

structure Word where
  code : String
  samples : Tape

def label (w : Word) : WordTag :=
  if w.code = "devA" then .deva
  else if w.code = "brahmARa" then .brahman else .other

def tag (w : Word) (as : List Accent) : Line := as.map fun a => (label w,a)

def hear (w : Word) : Option Line :=
  (readSLP? w.code).bind fun ps =>
    ((parse ((Pluta.sites ps).map Pluta.Site.nucleus) w.samples).filter
      (fun as => !as.isEmpty)).map (tag w)

/-- The inverse image of the spelling, with a nonempty ordered
assignment to all and only its vowels. -/
def WordEvidence (w : Word) (ns : Line) :=
  ∃ ps as, slp ps = w.code ∧ Partition (ps.filterMap asVowel?) w.samples as ∧
    as ≠ [] ∧ tag w as = ns

theorem nuclei (ps : B163.Stem) :
    (Pluta.sites ps).map Pluta.Site.nucleus = ps.filterMap asVowel? := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases e : asVowel? p <;> simp [Pluta.sites,e,ih]

-- connects: Panini.Grammar.Phonemes | Panini.Whole.PlutaReading | hear_iff | The recovered vowel sites of the decoded SLP1 word determine every permitted word analysis with its lexical tags.
theorem hear_iff (w : Word) (ns : Line) :
    hear w = some ns ↔ WordEvidence w ns := by
  simp only [hear,Option.bind_eq_some,Option.map_eq_some',Option.filter_eq_some,
    Option.mem_def,readSLP_iff,nuclei,parse_iff,Bool.not_eq_true',
    List.isEmpty_eq_false_iff,WordEvidence]
  exact ⟨fun ⟨p,k,a,⟨h,n⟩,e⟩ => ⟨p,a,k,h,n,e⟩,
    fun ⟨p,a,k,h,n,e⟩ => ⟨p,k,a,⟨h,n⟩,e⟩⟩

def collect : List Word → Option Line
  | [] => some []
  | w :: ws => (hear w).bind fun u => (collect ws).map (u ++ ·)

def Collected : List Word → Line → Prop
  | [],ns => [] = ns
  | w :: ws,ns => ∃ u v, WordEvidence w u ∧ Collected ws v ∧ u ++ v = ns

theorem collect_iff (ws : List Word) (ns : Line) :
    collect ws = some ns ↔ Collected ws ns := by
  induction ws generalizing ns with
  | nil => simp [collect,Collected]
  | cons w ws ih =>
    simp only [collect,Option.bind_eq_some,Option.map_eq_some',hear_iff,ih,Collected]
    exact ⟨fun ⟨u,h,v,k,e⟩ => ⟨u,v,h,k,e⟩,fun ⟨u,v,h,k,e⟩ => ⟨u,h,v,k,e⟩⟩

theorem hasWord {ws : List Word} {ns : Line} (h : Collected ws ns) :
    ns ≠ [] ↔ ws ≠ [] := by
  cases ws with
  | nil => simp [Collected] at h; simp [← h]
  | cons w ws =>
    obtain ⟨u,v,⟨_,as,_,_,n,rfl⟩,_,rfl⟩ := h
    simp [tag,n]

def Valid (w : Word) :=
  ∃ ps as, slp ps = w.code ∧ Partition (ps.filterMap asVowel?) w.samples as ∧ as ≠ []

theorem available (ws : List Word) :
    (∃ ns, Collected ws ns) ↔ ∀ w ∈ ws, Valid w := by
  induction ws with
  | nil => simp [Collected]
  | cons w ws ih =>
    rw [List.forall_mem_cons,← ih]
    constructor
    · rintro ⟨_,u,v,⟨ps,as,e,k,n,_⟩,h,_⟩
      exact ⟨⟨ps,as,e,k,n⟩,v,h⟩
    · rintro ⟨⟨ps,as,e,k,n⟩,v,h⟩
      exact ⟨_,_,v,⟨ps,as,e,k,n,rfl⟩,h,rfl⟩

/-! Priority is passage-wide. The Vedic study alternative must be
withdrawn even if none of the incoming positions is a svarita. -/

def deliver (t : Text) (ns : Line) : List Reading :=
  if ns.isEmpty || t == .ordinary then []
  else if t == .subrahmanya then readings .subrahmanya ns else readings .study ns

def Permitted (t : Text) (ns : Line) (o : Reading) : Prop :=
  match ns with
  | [] => False
  | x :: xs =>
    let q : Quantity.Recital := ⟨t,.study,x,xs,o⟩
    Quantity.formulaSpec q ∨ (t ≠ .subrahmanya ∧ Quantity.eitherReading q)

theorem deliver_iff (t : Text) (ns : Line) (o : Reading) :
    o ∈ deliver t ns ↔ Permitted t ns o := by
  cases ns with
  | nil => simp [deliver,Permitted]
  | cons x xs =>
    simp only [Permitted,← Quantity.exactFormula.iff_spec,← Quantity.exactVedic.iff_spec]
    cases t <;> simp [deliver,Quantity.formula,Quantity.vedic,Quantity.Recital.line]

theorem continuation (t : Text) (ns : Line) :
    (∃ o, Permitted t ns o) ↔ t ≠ .ordinary ∧ ns ≠ [] := by
  simp only [← deliver_iff]
  cases ns <;> cases t <;> simp [deliver,readings]

structure Input where
  text : Text
  words : List Word

def Domain (i : Input) := i.text ≠ .ordinary ∧ i.words ≠ [] ∧ ∀ w ∈ i.words, Valid w

def Trace (i : Input) (ns : Line) (o : Reading) :=
  Collected i.words ns ∧ Permitted i.text ns o

def run (i : Input) : List (Line × Reading) :=
  (collect i.words).toList.flatMap fun ns => (deliver i.text ns).map (ns,·)

theorem checked (i : Input) (ns : Line) (o : Reading) :
    (ns,o) ∈ run i ↔ Trace i ns o := by
  simp [run,List.mem_flatMap,Option.mem_def,collect_iff,deliver_iff,Trace]

theorem progress (i : Input) : Domain i ↔ ∃ ns o, Trace i ns o := by
  constructor
  · rintro ⟨t,n,v⟩
    obtain ⟨ns,h⟩ := (available i.words).mpr v
    obtain ⟨o,k⟩ := (continuation i.text ns).mpr ⟨t,(hasWord h).mpr n⟩
    exact ⟨ns,o,h,k⟩
  · rintro ⟨ns,o,h,k⟩
    obtain ⟨t,n⟩ := (continuation i.text ns).mp ⟨o,k⟩
    exact ⟨t,(hasWord h).mp n,(available i.words).mp ⟨ns,h⟩⟩

def grammar : Pass Input Line Reading where
  accepts := Domain
  allows := Trace
  run := run
  checked := checked
  progress := progress

-- connects: Panini.Whole.PlutaReading | Panini.Certified.Quantity | complete | All and only the timed syllable partitions of the actual words feed the unblocked study readings or the lexical overrides in the Subrahmaṇyā.
theorem complete (i : Input) (o : Reading) :
    o ∈ grammar.outputs i ↔ ∃ ns, Collected i.words ns ∧ Permitted i.text ns o :=
  grammar.realizes i o

theorem live (i : Input) : Domain i ↔ ∃ o, o ∈ grammar.outputs i := by
  simp only [complete]
  exact (progress i).trans exists_comm

/-- Parsing recurses on the vowel list, collection on the word list.
There is no search for partitions or Cartesian product of per-word
readings. At most two readings are issued for the entire passage. -/
theorem bound (i : Input) : (grammar.outputs i).length ≤ 2 := by
  change ((run i).map Prod.snd).length ≤ 2
  rw [List.length_map,run]
  cases collect i.words with
  | none => simp
  | some ns =>
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_map]
    unfold deliver
    split
    · decide
    · split <;> simp [readings]

theorem level_iff (i : Input) (ns : Line) (n : Nat) :
    (ns,.level n) ∈ run i ↔ Collected i.words ns ∧ i.text ≠ .ordinary ∧
      ns ≠ [] ∧ i.text ≠ .subrahmanya ∧ n = ns.length := by
  rw [checked,Trace,← deliver_iff]
  cases ns <;> cases e : i.text <;> simp [deliver,readings]

/-- At every position of every successful distinct reading, characterize
a newly low tone, distinguishing it from preservation of an earlier low. -/
theorem new_low {i : Input} {ns : Line} {ys : List Accent} {k : Nat}
    {w : WordTag} {a : Accent} (path : (ns,.distinct ys) ∈ run i)
    (atK : ns[k]? = some (w,a)) :
    (ys[k]? = some .anudatta ∧ a ≠ .anudatta) ↔
    i.text = .subrahmanya ∧ (w = .deva ∨ w = .brahman) ∧ a = .svarita := by
  have h := (deliver_iff ..).mpr ((checked ..).mp path).2
  unfold deliver at h
  split at h
  · contradiction
  · split at h
    · rename_i special
      have e := beq_iff_eq.mp special
      have r : ys = ns.map formulaAccent := by simpa [readings] using h
      rw [r,List.getElem?_map,atK]
      have low := Quantity.exactDeva.iff_spec ⟨i.text,(w,a),.anudatta⟩
      simp only [Quantity.lower,Quantity.lowerSpec,Quantity.exceptional,e,
        Bool.and_eq_true,beq_iff_eq,bne_iff_ne,true_and,eq_self_iff_true,and_true] at low
      simp only [Option.map_some',Option.some.injEq,e,true_and]
      exact ⟨fun p => low.mp ⟨p,p.1.symm⟩,fun p => (low.mpr p).1⟩
    · rename_i general
      have e : i.text ≠ .subrahmanya := fun h => general (beq_iff_eq.mpr h)
      have r : ys = ns.map Prod.snd := by simpa [readings] using h
      simp [r,List.getElem?_map,atK,e]

/-! The first two words of the example at 1.2.38 have a long second
vowel. For indra in the explanation at 1.2.37 take the separate-word
analysis before coalescence. The observations encode the supplied high
and dependent falling patterns of the commentary. -/

private def gods : Word := ⟨"devA",[.high,.high,.high,.high,.high,.low,.low,.low]⟩
private def priests : Word := ⟨"brahmARa",[.high,.high,.high,.low,.low,.low,.low,.low]⟩
private def indra : Word := ⟨"indra",[.high,.high,.high,.low]⟩

theorem invocation :
    grammar.outputs ⟨.subrahmanya,[gods,priests]⟩ =
      [.distinct [.udatta,.anudatta,.udatta,.anudatta,.anudatta]] ∧
    grammar.outputs ⟨.subrahmanya,[indra]⟩ = [.distinct [.udatta,.udatta]] := by decide

theorem study_control :
    grammar.outputs ⟨.brahmana,[gods,priests]⟩ =
      [.distinct [.udatta,.svarita,.udatta,.svarita,.anudatta],.level 5] ∧
    grammar.outputs ⟨.ordinary,[gods,priests]⟩ = [] ∧
    .level 5 ∉ grammar.outputs ⟨.subrahmanya,[gods,priests]⟩ := by decide

/-- Keep the spelling and total duration but move the high half-mātrā,
or keep the tape and shorten the vowel. Both fail before recitation. -/
theorem timing_controls :
    grammar.outputs ⟨.subrahmanya,[⟨"devA",
      [.high,.high,.high,.high,.low,.high,.low,.low]⟩]⟩ = [] ∧
    grammar.outputs ⟨.subrahmanya,[{gods with code := "deva"}]⟩ = [] ∧
    grammar.outputs ⟨.subrahmanya,[gods,{priests with samples := priests.samples.drop 1}]⟩ = [] ∧
    grammar.outputs ⟨.subrahmanya,[{indra with code := "indra?"}]⟩ = [] := by decide

end Panini.Whole.AccentQuantity
