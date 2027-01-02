import Panini.Certified.WordEndings
import Panini.Certified.Opening

/-!
# Which prolonged vowels reach the next word?

Compare the positive proposals of the recitation and discourse clauses
of 8.2 on a common window. Follow the Kāśikā readings and examples
documented in Certified.WordEndings, including both pitches at the end
of a question, the **first** nucleus of brūhi even after anu, and the
loss of the whole old ṭi in the praṇava substitution.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.107.htm
For the dual ending use the regular reading of Certified.Opening 1.1.11.

Input supplies the segmentation, lexical identities, incoming pitches,
analysis of overt particles, discourse evidence and ritual setting.
A word has at least one nucleus. Keep the focal coda in addition to
the nuclear projection. The focus is the named item, the first word
of the two-word directive, or the word at whose end a rule is tried.
In sentence rules the focus must actually be last. Verse boundaries
are annotated on this word. The next stretch beyond the sentence is
supplied in ordinary phones.

Compare one proposal at a time, retaining its occasion through the
split and reconnection tests. No simultaneous applications, general
option to forgo pluta, or arbitration of unrelated grounds. In
particular these are contributions before the specific override for
upari svid āsīt studied in Whole.EndQuestion. Exclude distant calls,
returned greetings and the Vedic vocative supplement. Protection from
grounds other than the dual and śe is supplied after any optional
designation. Stop before further accent and consonant changes.
-/

namespace Panini.Whole.WordEdgeOrder
open Certified WordEndings
open Batch.B126 (Phone)

structure Word where
  key : String
  earlier : Line := []
  tip : Ti
  particle : Option WordEndings.Function := none
  deriving DecidableEq

def Word.line (w : Word) := w.earlier ++ [w.tip.nucleus]

structure Input where
  word : Word
  prior : List Word := []
  later : List Word := []
  setting : Setting := .other
  start : Bool := false
  terminal : Boundary := .other
  yajyakanda : Bool := false
  remaining : List String := []
  priest : String := ""
  command : Bool := false
  vedic : Bool := false
  evidence : Bool := false
  alternatives : List Nat := []
  response : Response := .other
  mode : Mode := .other
  praise : Bool := false
  ending : Pragrhya.Ending := .other
  otherProtection : Bool := false
  connected : Bool := false
  next : List Phone := []

def recital (q : Input) (s : Span) : Recital :=
  ⟨q.setting,q.word.key,q.later.map Word.key,q.start,q.yajyakanda,q.remaining,
   q.priest,q.command,s⟩

def spoken (q : Input) (s : Span) : SpokenWord :=
  ⟨q.mode,q.later.map Word.key,q.praise,s⟩

def scope (q : Input) (s : Span) : Span :=
  ⟨q.prior.flatMap Word.line ++ s.input,q.prior.flatMap Word.line ++ s.out⟩

def inquiry (q : Input) (s : Span) : Deliberation :=
  ⟨q.vedic,q.evidence,q.alternatives,scope q s⟩

def tokens (q : Input) := q.prior ++ [q.word]

def sentence (q : Input) (s : Span) : Sentence :=
  ⟨(tokens q).map Word.key,
   (tokens q).filterMap (fun w => w.particle.map (w.key,·)),scope q s⟩

/-- Retain the split point between the item and the following padas,
even when a directive edits both sides of it. -/
structure Reading where
  occasion : Occasion
  front : Line
  tip : Ti
  rest : Line
  deriving DecidableEq

def Reading.line (r : Reading) := r.front ++ [r.tip.nucleus]

def raw (q : Input) : Reading :=
  ⟨.other,q.word.earlier,q.word.tip,q.later.flatMap Word.line⟩

def lengthen (q : Input) (o : Occasion) (t : Tone) : Reading :=
  {raw q with occasion := o, tip := {q.word.tip with nucleus := prolong t q.word.tip.nucleus}}

def trial (q : Input) (t : Tone) : Span :=
  ⟨q.word.line,(lengthen q .other t).line⟩

theorem ends (q : Input) (t : Tone) : Last (trial q t) t :=
  ⟨q.word.earlier,q.word.tip.nucleus,rfl,rfl⟩

theorem full (q : Input) (t : Tone) : Last (scope q (trial q t)) t := by
  refine ⟨q.prior.flatMap Word.line ++ q.word.earlier,q.word.tip.nucleus,?_,?_⟩
  · exact (List.append_assoc ..).symm
  · exact (List.append_assoc ..).symm

def emit (b : Bool) (r : Reading) : List Reading := if b then [r] else []

private theorem mem_emit (b : Bool) (r s : Reading) :
    s ∈ emit b r ↔ b = true ∧ s = r := by
  cases b <;> simp [emit]

/-! ## Matching a word, a whole sentence, or the first of a series -/

def high (q : Input) :=
  let s := trial q .high
  opening (recital q s) || ye (recital q s) ||
    (q.later.isEmpty && acknowledge ⟨q.response,scope q s⟩)

def High (q : Input) :=
  (q.word.key = "om" ∧ q.start = true) ∨
  (q.setting = .performance ∧ q.word.key = "ye" ∧
    ∃ w ws, q.later = w :: ws ∧ w.key = "yajāmahe") ∨
  (q.later = [] ∧ (q.response = .assent ∨ q.response = .undertaking ∨
    q.response = .attention))

theorem high_iff (q : Input) : high q = true ↔ High q := by
  have nextWord :
      (∃ rest, q.later.map Word.key = "yajāmahe" :: rest) ↔
      ∃ w ws, q.later = w :: ws ∧ w.key = "yajāmahe" := by
    cases q.later <;> simp
  simp only [high,Bool.or_eq_true,Bool.and_eq_true,exactOpening.iff_spec,
    exactYe.iff_spec,exactAcknowledge.iff_spec,OpeningSpec,YeSpec,AcknowledgeSpec,
    recital,ends,full,List.isEmpty_iff,nextWord,and_true,or_assoc,High]

def consider (q : Input) :=
  let d := inquiry q (trial q .high)
  q.later.isEmpty && (examine d || firstExamined d)

def Consider (q : Input) :=
  q.later = [] ∧ q.evidence = true ∧ (q.vedic = true ∨ q.alternatives = [])

theorem consider_iff (q : Input) : consider q = true ↔ Consider q := by
  cases h : q.vedic <;>
    simp [consider,exactExamine.iff_spec,exactFirstExamined.iff_spec,
      ExamineSpec,FirstExaminedSpec,inquiry,h,full,Consider]

def finalRite (q : Input) :=
  q.later.isEmpty && yajyanta (recital q (scope q (trial q .high)))

def Rite (q : Input) :=
  q.later = [] ∧ q.setting = .performance ∧ q.yajyakanda = true ∧ q.remaining = []

theorem rite_iff (q : Input) : finalRite q = true ↔ Rite q := by
  simp [finalRite,exactYajyanta.iff_spec,YajyantaSpec,recital,full,Rite]

def simile (q : Input) :=
  q.later.isEmpty && comparison (sentence q (trial q .low))

def Simile (q : Input) :=
  q.later = [] ∧ ∃ w ∈ q.prior ++ [q.word], w.key = "cid" ∧ w.particle = some .simile

theorem simile_iff (q : Input) : simile q = true ↔ Simile q := by
  have picked (w : Word) :
      w.particle.map (w.key,·) = some ("cid",WordEndings.Function.simile) ↔
      w.key = "cid" ∧ w.particle = some .simile := by
    cases h : w.particle <;> simp [h]
  simp only [simile,Bool.and_eq_true,List.isEmpty_iff,exactComparison.iff_spec,
    ComparisonSpec,sentence,full,and_true,List.mem_filterMap,picked,Simile,tokens]

/-- The svarita on a medial interrogative word lacks the final
occasion. Praise is a separate ground for the low proposal. -/
def fallOccasion (q : Input) : Occasion :=
  if q.mode = .question ∧ q.later = [] then .questionEnd else .other

def lowOccasion (q : Input) : Occasion :=
  if q.mode = .question then .questionEnd else .praise

def accents (q : Input) :=
  emit (high q) (lengthen q .other .high) ++
  emit (consider q) (lengthen q .deliberation .high) ++
  emit (finalRite q) (lengthen q .yajyanta .high) ++
  emit (simile q) (lengthen q .other .low) ++
  emit (lowFinal (spoken q (trial q .low))) (lengthen q (lowOccasion q) .low) ++
  emit (eachWord (spoken q (trial q .svarita))) (lengthen q (fallOccasion q) .svarita)

def EndEdit (q : Input) (r : Reading) (o : Occasion) (t : Tone) :=
  r.occasion = o ∧ r.front = q.word.earlier ∧
  r.tip = ⟨⟨q.word.tip.nucleus.vowel,t,true⟩,q.word.tip.coda⟩ ∧
  r.rest = q.later.flatMap Word.line

def Accented (q : Input) (r : Reading) :=
  (High q ∧ EndEdit q r .other .high) ∨
  (Consider q ∧ EndEdit q r .deliberation .high) ∨
  (Rite q ∧ EndEdit q r .yajyanta .high) ∨
  (Simile q ∧ EndEdit q r .other .low) ∨
  ((q.later = [] ∧ (q.mode = .question ∨ q.praise = true)) ∧
    EndEdit q r (lowOccasion q) .low) ∨
  ((q.mode = .question ∨ q.mode = .narration) ∧ EndEdit q r (fallOccasion q) .svarita)

theorem accents_iff (q : Input) (r : Reading) :
    r ∈ accents q ↔ Accented q r := by
  have edit (o : Occasion) (t : Tone) : r = lengthen q o t ↔ EndEdit q r o t := by
    cases r
    simp [lengthen,EndEdit,raw,prolong,and_assoc]
  simp only [accents,List.mem_append,mem_emit,high_iff,consider_iff,rite_iff,
    simile_iff,exactLowFinal.iff_spec,exactEachWord.iff_spec,LowFinalSpec,
    EachWordSpec,spoken,ends,and_true,List.map_eq_nil_iff,edit,or_assoc,Accented]

/-! ## Initial pluta and the directive across two words -/

def first (q : Input) : Reading :=
  match q.word.earlier with
  | [] => lengthen q .other .high
  | x :: xs => {raw q with front := prolong .high x :: xs}

def five (q : Input) :=
  [raw q,first q].filter fun r => fiveInitial (recital q ⟨q.word.line,r.line⟩)

def Named (q : Input) :=
  q.setting = .performance ∧
  (q.word.key = "brūhi" ∨ q.word.key = "preṣya" ∨ q.word.key = "śrauṣaṭ" ∨
    q.word.key = "vauṣaṭ" ∨ q.word.key = "āvaha")

def Initial (q : Input) (r : Reading) :=
  Named q ∧ r.occasion = .other ∧ r.tip.coda = q.word.tip.coda ∧
    r.rest = q.later.flatMap Word.line ∧
    ∃ x xs, q.word.line = x :: xs ∧
      (r.line = ⟨x.vowel,.high,true⟩ :: xs ∨ r.line = x :: xs)

private theorem recover {r s : Reading}
    (o : r.occasion = s.occasion) (c : r.tip.coda = s.tip.coda)
    (t : r.rest = s.rest) (l : r.line = s.line) : r = s := by
  have h := congrArg List.reverse l
  obtain ⟨_,_,⟨_,_⟩,_⟩ := r
  obtain ⟨_,_,⟨_,_⟩,_⟩ := s
  simp [Reading.line] at h
  simp only at o c t
  obtain ⟨rfl,rfl⟩ := h
  cases o
  cases c
  cases t
  rfl

theorem five_iff (q : Input) (r : Reading) : r ∈ five q ↔ Initial q r := by
  rw [five,List.mem_filter,exactFiveInitial.iff_spec]
  simp only [List.mem_cons,List.not_mem_nil,or_false,FiveInitialSpec,recital,Initial,Named]
  constructor
  · rintro ⟨(rfl|rfl),perf,k,hs⟩
    · exact ⟨⟨perf,k⟩,rfl,rfl,rfl,hs⟩
    · refine ⟨⟨perf,k⟩,?_,?_,?_,hs⟩ <;> unfold first <;> split <;> rfl
  · rintro ⟨⟨perf,k⟩,o,c,t,h⟩
    refine ⟨?_,perf,k,h⟩
    obtain ⟨x,xs,w,(e|e)⟩ := h
    · right
      have a : (first q).line = ⟨x.vowel,.high,true⟩ :: xs := by
        cases j : q.word.earlier <;> simp [Word.line,j] at w <;>
          obtain ⟨rfl,rfl⟩ := w <;> simp [first,j,lengthen,Reading.line,raw,prolong]
      refine recover ?_ ?_ ?_ (e.trans a.symm) <;> unfold first <;> split <;> assumption
    · exact .inl (recover o c t (e.trans w.symm))

/-- Require a single-nucleus cue, and take the second nucleus from
the actual following word. An empty continuation gets no reading. -/
def pair (q : Input) : Reading :=
  {lengthen q .other .high with
    rest := (changeFirst .high (raw q).rest).getD []}

def direct (q : Input) :=
  let r := pair q
  emit (q.word.earlier.isEmpty &&
    dispatch (recital q ⟨q.word.line ++ (raw q).rest,r.line ++ r.rest⟩)) r

def Directive (q : Input) (r : Reading) :=
  q.word.earlier = [] ∧ q.setting = .performance ∧ q.priest = "agnīdh" ∧
  q.command = true ∧ (q.word.key = "ā" ∨ q.word.key = "o") ∧
  q.later.map Word.key = ["śrāvaya"] ∧
  ∃ x xs, q.later.flatMap Word.line = x :: xs ∧
    r = ⟨.other,[],⟨⟨q.word.tip.nucleus.vowel,.high,true⟩,q.word.tip.coda⟩,
      ⟨x.vowel,.high,true⟩ :: xs⟩

theorem direct_iff (q : Input) (r : Reading) : r ∈ direct q ↔ Directive q r := by
  simp only [direct,mem_emit,Bool.and_eq_true,List.isEmpty_iff,
    exactDispatch.iff_spec,DispatchSpec,recital,Directive,and_assoc]
  by_cases h : q.word.earlier = []
  · cases e : q.later.flatMap Word.line <;>
      simp [pair,raw,Word.line,Reading.line,h,e,lengthen,changeFirst,prolong,and_assoc]
  · simp [h]

/-! ## Replace the entire ṭi, including any coda -/

def chant (q : Input) :=
  ([[],[Sound.m]] : List (List Sound)).filterMap fun cs =>
    let ti : Ti := ⟨highThree .o,cs⟩
    if pranava ⟨q.setting,q.terminal,q.word.tip,ti⟩ then some {raw q with tip := ti}
    else none

def Chant (q : Input) (r : Reading) :=
  q.setting = .performance ∧ (q.terminal = .verseFoot ∨ q.terminal = .halfVerse) ∧
  r.occasion = .other ∧ r.front = q.word.earlier ∧
  r.tip.nucleus = ⟨.o,.high,true⟩ ∧ (r.tip.coda = [] ∨ r.tip.coda = [.m]) ∧
  r.rest = q.later.flatMap Word.line

theorem chant_iff (q : Input) (r : Reading) : r ∈ chant q ↔ Chant q r := by
  obtain ⟨_,_,⟨_,_⟩,_⟩ := r
  simp only [chant,List.mem_filterMap,exactPranava.iff_spec,PranavaSpec,Chant,
    List.mem_cons,List.mem_singleton,raw,highThree]
  simp [eq_comm]
  simp only [and_assoc,← and_or_left,← or_and_right]

def readings (q : Input) := accents q ++ five q ++ direct q ++ chant q

def Licensed (q : Input) (r : Reading) :=
  Accented q r ∨ Initial q r ∨ Directive q r ∨ Chant q r

theorem readings_iff (q : Input) (r : Reading) :
    r ∈ readings q ↔ Licensed q r := by
  simp only [readings,List.mem_append,accents_iff,five_iff,direct_iff,chant_iff,
    Licensed,or_assoc]

/-! ## Does the pluta survive as one nucleus?

Project the final vowel at ordinary quantity for the earlier designation.
Neither śe nor the regular dual test inspects the initial material. A
consonant after the nucleus bars the projection as a vowel ending. -/

def ordinary : Vocalic → Pragrhya.Phone
  | .a => .listed .a | .aa => .longA | .i => .listed .i | .ii => .longI
  | .u => .listed .u | .uu => .longU | .r => .listed .«ṛ» | .rr => .longR
  | .l => .listed .«ḷ» | .e => .listed .e | .o => .listed .o
  | .ai => .listed .ai | .au => .listed .au

def marked (q : Input) :=
  let w : Pragrhya.Form := .word [] (ordinary q.word.tip.nucleus.vowel) {ending := q.ending}
  q.otherProtection || (q.word.tip.coda.isEmpty &&
    (Opening.regularDual ⟨w,[],.marked⟩ || Opening.licensed .she ⟨w,.other,.marked⟩))

def Protected (q : Input) :=
  q.otherProtection = true ∨
  (q.word.tip.coda = [] ∧
   (((q.ending = .nominalDual ∨ q.ending = .verbalDual) ∧
     (q.word.tip.nucleus.vowel = .ii ∨ q.word.tip.nucleus.vowel = .uu ∨
      q.word.tip.nucleus.vowel = .e)) ∨
     (q.ending = .she ∧ q.word.tip.nucleus.vowel = .e)))

theorem marked_iff (q : Input) : marked q = true ↔ Protected q := by
  simp only [marked,Bool.and_eq_true,Bool.or_eq_true,List.isEmpty_iff,
    Opening.exactDual.iff_spec,Opening.exactShe.iff_spec,Opening.regularDualSpec,
    Opening.meaning,Pragrhya.Ground,Pragrhya.Form.analysis,Pragrhya.Form.last,Protected]
  cases q.word.tip.nucleus.vowel <;> simp [ordinary]

def origin (q : Input) (r : Reading) (v : Vocalic) : Split :=
  {input := r.tip.nucleus, coda := r.tip.coda, protectedVowel := marked q,
   occasion := r.occasion,
   out := (⟨.a,r.tip.nucleus.tone,true⟩,⟨v,.high,false⟩)}

def Eligible (r : Reading) :=
  r.occasion = .questionEnd ∨ r.occasion = .praise ∨
  r.occasion = .deliberation ∨ r.occasion = .returnedGreeting ∨ r.occasion = .yajyanta

/-- This justifies reading the continuation beyond the sentence even
though the comparison also handled nonterminal padas. -/
theorem at_end (q : Input) (r : Reading) (h : Licensed q r) (a : Eligible r) :
    q.later = [] := by
  have diff : r.occasion ≠ .other := by
    intro e
    simp [Eligible,e] at a
  rcases h with (⟨_,e⟩|⟨d,_⟩|⟨y,_⟩|⟨s,_⟩|⟨l,_⟩|⟨_,f⟩)|i|d|c
  · exact (diff e.1).elim
  · exact d.1
  · exact y.1
  · exact s.1
  · exact l.1
  · by_cases e : q.later = []
    · exact e
    · exact (diff (f.1.trans (by simp [fallOccasion,e]))).elim
  · exact (diff i.2.1).elim
  · obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := d
    exact (diff rfl).elim
  · exact (diff c.2.2.1).elim

def Part (base v : Vocalic) :=
  ((base = .e ∨ base = .ai) ∧ v = .i) ∨ ((base = .o ∨ base = .au) ∧ v = .u)

def Divides (q : Input) (r : Reading) (v : Vocalic) :=
  r.tip.nucleus.pluta = true ∧ r.tip.coda = [] ∧ ¬ Protected q ∧
  Eligible r ∧ Part r.tip.nucleus.vowel v

def divide (q : Input) (r : Reading) :=
  (secondPart r.tip.nucleus.vowel).filter fun v => broken (origin q r v)

private theorem breaks (q : Input) (r : Reading) (v : Vocalic) :
    BrokenSpec (origin q r v) ↔ Divides q r v := by
  simp [BrokenSpec,ContextsSpec,origin,Divides,Eligible,Part,← Bool.not_eq_true,
    marked_iff,or_assoc]

private theorem selected {α : Type} (x : Option α) (p : α → Bool) (y : α) :
    x.filter p = some y ↔ x = some y ∧ p y = true := by
  cases x with
  | none => simp
  | some z =>
    by_cases h : z = y
    · subst z
      cases e : p y <;> simp [Option.filter,e]
    · cases e : p z <;> simp [Option.filter,e,h]

-- connects: Panini.Certified.Opening | Panini.Certified.WordEndings | divide_iff | A dual or śe analysis of the original final e vetoes the split even after a pluta assignment.
theorem divide_iff (q : Input) (r : Reading) (v : Vocalic) :
    divide q r = some v ↔ Divides q r v := by
  have part (base : Vocalic) : secondPart base = some v ↔ Part base v := by
    cases base <;> simp [secondPart,aiOrAu,Part,eq_comm]
  rw [divide,selected,part,exactSplit.iff_spec,breaks]
  exact and_iff_right_of_imp (fun h => h.2.2.2.2)

/-! ## Only a component produced by the split can give the glide. -/

def join (q : Input) (r : Reading) (v : Vocalic) :=
  (glideOf v).filter fun sym =>
    let p := origin q r v
    reconnect ⟨p,q.connected,q.next.head?,p.out.1,sym⟩

def Contact (q : Input) :=
  q.connected = true ∧ ∃ x xs, q.next = x :: xs ∧ Vowel x

def Sliding (v : Vocalic) (sym : Sound) :=
  (v = .i ∧ sym = .y) ∨ (v = .u ∧ sym = .v)

theorem join_iff (q : Input) (r : Reading) (v : Vocalic) (sym : Sound) :
    join q r v = some sym ↔ Divides q r v ∧ Contact q ∧ Sliding v sym := by
  have head : (∃ x, q.next.head? = some x ∧ Vowel x) ↔
      ∃ x xs, q.next = x :: xs ∧ Vowel x := by
    cases q.next <;> simp
  have glide : glideOf v = some sym ↔ Sliding v sym := by
    cases v <;> simp [glideOf,Sliding,eq_comm]
  rw [join,selected,glide,exactReconnect.iff_spec]
  simp only [ReconnectSpec,breaks,head]
  change Sliding v sym ∧ Divides q r v ∧ q.connected = true ∧ _ ∧
    ((v = .i ∧ (_,sym) = (_,Sound.y)) ∨ (v = .u ∧ (_,sym) = (_,Sound.v))) ↔ _
  simp [Sliding,Contact,and_assoc]

structure Output where
  nuclei : Line
  coda : List Sound
  later : Line
  deriving DecidableEq

def pronounce (q : Input) (r : Reading) : Output :=
  let a : Nucleus := ⟨.a,r.tip.nucleus.tone,true⟩
  match divide q r with
  | none => ⟨r.line,r.tip.coda,r.rest⟩
  | some v =>
    match join q r v with
    | none => ⟨r.front ++ [a,⟨v,.high,false⟩],[],r.rest⟩
    | some sym => ⟨r.front ++ [a],[sym],r.rest⟩

def Heard (q : Input) (r : Reading) (s : Output) :=
  ((¬ ∃ v, Divides q r v) ∧
    s = ⟨r.front ++ [r.tip.nucleus],r.tip.coda,r.rest⟩) ∨
  ∃ v, Divides q r v ∧
    ((¬ Contact q ∧ s = ⟨r.front ++ [⟨.a,r.tip.nucleus.tone,true⟩,⟨v,.high,false⟩],[],r.rest⟩) ∨
      (Contact q ∧ ∃ sym, Sliding v sym ∧
        s = ⟨r.front ++ [⟨.a,r.tip.nucleus.tone,true⟩],[sym],r.rest⟩))

theorem pronounced (q : Input) (r : Reading) (s : Output) :
    pronounce q r = s ↔ Heard q r s := by
  cases d : divide q r with
  | none => simp [Heard,← divide_iff,d,pronounce,Reading.line,eq_comm]
  | some v =>
    have a := (divide_iff ..).mp d
    have live (sym : Sound) (h : Contact q) :
        Sliding v sym ↔ join q r v = some sym := by simp [join_iff,h,a]
    cases j : join q r v with
    | some sym =>
      have h := ((join_iff ..).mp j).2.1
      have equiv (x : Sound) : Sliding v x ↔ sym = x := by rw [live x h,j,Option.some.injEq]
      simp [Heard,← divide_iff,d,pronounce,j,h,equiv,eq_comm]
    | none =>
      have h : ¬ Contact q := by
        intro hc
        obtain ⟨sym,hc'⟩ : ∃ sym, Sliding v sym := by
          rcases a.2.2.2.2 with ⟨_,rfl⟩|⟨_,rfl⟩
          · exact ⟨.y,.inl ⟨rfl,rfl⟩⟩
          · exact ⟨.v,.inr ⟨rfl,rfl⟩⟩
        have bad := (live sym hc).mp hc'
        simp [j] at bad
      simp [Heard,← divide_iff,d,pronounce,j,h,eq_comm]

def run (q : Input) := (readings q).map (pronounce q)

-- connects: Panini.Certified.Opening | Panini.Certified.WordEndings | complete | Distinguish a protected vowel from an unprotected one after selecting pitch, then test continuity at the actual split.
theorem complete (q : Input) (s : Output) :
    s ∈ run q ↔ ∃ r, Licensed q r ∧ Heard q r s := by
  simp only [run,List.mem_map,readings_iff,pronounced]

/-! ## Controls

The short analyses follow the local examples in Certified.WordEndings.
The incoming tones are illustrative. Changes of the continuation,
ending analysis or discourse role are contrast tests, without any
claim that all the resulting contexts occur in the texts. -/

private def omStart : Input :=
  {word := {key := "om",tip := ⟨low .o,[.m]⟩},start := true}

private def riteYe : Input :=
  {word := {key := "ye",tip := ⟨low .e,[]⟩},setting := .performance,
   later := [{key := "yajāmahe",earlier := [low .a,low .aa,low .a],tip := ⟨low .e,[]⟩}]}

theorem startAndReply :
    run omStart = [⟨[highThree .o],[.m],[]⟩] ∧
    run {omStart with start := false} = [] ∧
    run {omStart with start := false,response := .assent} = [⟨[highThree .o],[.m],[]⟩] ∧
    run riteYe = [⟨[highThree .e],[],[low .a,low .aa,low .a,low .e]⟩] ∧
    run {riteYe with setting := .study} = [] ∧
    run {riteYe with later := []} = [] := by decide

private def praiseVerse : Input :=
  {word := {key := "agnim",earlier := [low .a],tip := ⟨low .i,[.m]⟩},
   setting := .performance,terminal := .verseFoot}

theorem wholeTi :
    run praiseVerse =
      [⟨[low .a,highThree .o],[],[]⟩,⟨[low .a,highThree .o],[.m],[]⟩] ∧
    run {praiseVerse with word := {praiseVerse.word with tip := ⟨low .i,[.s,.t]⟩}} =
      run praiseVerse ∧
    run {praiseVerse with setting := .study} = [] := by decide

private def say : Input :=
  {word := {key := "brūhi",earlier := [low .uu],tip := ⟨low .i,[]⟩},
   prior := [{key := "anu",earlier := [low .a],tip := ⟨low .u,[]⟩}],
   setting := .performance}

private def order : Input :=
  {word := {key := "ā",tip := ⟨low .aa,[]⟩},setting := .performance,
   later := [{key := "śrāvaya",earlier := [low .aa,low .a],tip := ⟨low .a,[]⟩}],
   priest := "agnīdh",command := true}

theorem twoStarts :
    run say = [⟨[low .uu,low .i],[],[]⟩,⟨[highThree .uu,low .i],[],[]⟩] ∧
    run order = [⟨[highThree .aa],[],[highThree .aa,low .a,low .a]⟩] ∧
    run {order with priest := "hotṛ"} = [] ∧
    run {order with later := []} = [] := by decide

private def finalE : Input :=
  {word := {key := "agnaye",earlier := [low .a,low .a],tip := ⟨low .e,[]⟩},
   setting := .performance,yajyakanda := true,next := [.aa]}

theorem endOfMantra :
    run finalE = [⟨[low .a,low .a,highThree .a,⟨.i,.high,false⟩],[],[]⟩] ∧
    run {finalE with connected := true} = [⟨[low .a,low .a,highThree .a],[.y],[]⟩] ∧
    run {finalE with remaining := ["next"]} = [] ∧
    run {finalE with later := [omStart.word]} = [] := by decide

private def paTo : Input :=
  {word := {key := "paṭo",earlier := [low .a],tip := ⟨low .o,[]⟩},
   mode := .question,connected := true,next := [.aa]}

theorem question :
    run paTo =
      [⟨[low .a,⟨.a,.low,true⟩],[.v],[]⟩,⟨[low .a,⟨.a,.svarita,true⟩],[.v],[]⟩] ∧
    run {paTo with later := [omStart.word]} =
      [⟨[low .a,⟨.o,.svarita,true⟩],[],[low .o]⟩] ∧
    run {paTo with mode := .other,praise := true,next := [.p .r]} =
      [⟨[low .a,⟨.a,.low,true⟩,⟨.u,.high,false⟩],[],[]⟩] := by decide

private def fruit : Input :=
  {word := {key := "phale",earlier := [low .a],tip := ⟨low .e,[]⟩},
   evidence := true,connected := true,next := [.p .i]}

theorem firstInquiry :
    run fruit = [⟨[low .a,highThree .a],[.y],[]⟩] ∧
    run {fruit with alternatives := [3]} = [] ∧
    run {fruit with alternatives := [3],vedic := true} = run fruit ∧
    run {fruit with ending := .nominalDual} = [⟨[low .a,highThree .e],[],[]⟩] ∧
    run {fruit with ending := .she} = [⟨[low .a,highThree .e],[],[]⟩] ∧
    run {fruit with word := {fruit.word with tip := ⟨low .e,[.s]⟩}} =
      [⟨[low .a,highThree .e],[.s],[]⟩] := by decide

private def likeFire (f : WordEndings.Function) : Input :=
  {word := {key := "bhāyāt",earlier := [low .aa],tip := ⟨low .aa,[.t]⟩},
   prior := [{key := "agni",earlier := [low .a],tip := ⟨low .i,[]⟩},
     {key := "cid",tip := ⟨low .i,[.d]⟩,particle := some f}]}

theorem overtParticle :
    run (likeFire .simile) = [⟨[low .aa,⟨.aa,.low,true⟩],[.t],[]⟩] ∧
    run (likeFire .other) = [] ∧
    run {likeFire .simile with prior := []} = [] := by decide

end Panini.Whole.WordEdgeOrder
