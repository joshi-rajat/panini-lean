import Panini.Whole.DualVowel
import Panini.Whole.Nominal
import Panini.Whole.VowelEdge

/-!
# Which dual finals survive before the next vowel?

On the regular high-vowel classes of DualVowel, the earlier case contact
can produce ī or ū, or instead leave the vowel au after a glide. Follow
the actual branch, with the register of the following word. Only the
first two outcomes receive the ordinary dual designation. For neuter
short-a stems use Nominal to compare a direct dual with a locative
singular in e, including the pūrvarūpa environment. The locative here
has locative force. Under Pragrhya.Ground that matters only on ī and ū.

The body is given as phones, spelled in IAST for inflection. These are
analyzed stems and assigned cases. No recognition of lexical status,
special declensions, pluta, accent or later consonant edits. This uses
the ordinary contact assumptions of VowelEdge even in the optional
6.1.106 branch. See DualVowel for the Kāśikā examples and restrictions,
Pragrhya and Certified.Opening for 1.1.11 and 1.1.19, and PlainEc for
6.1.78 and 6.1.109.
-/
namespace Panini.Whole.VowelDual
open Batch
open WordContact (Next Phrase oral phone join)
open Pragrhya (Phone Form)
open ShortGrant (Conditions)
open B063 (Count Case)

abbrev Body := List Phone

def text (xs : Body) :=
  Integration.Nasal.spell (xs.map (Grammar.Phonemes.from126 ∘ phone))

def tag (n : Count) : Pragrhya.Ending := if n = .du then .nominalDual else .other

def held (xs : Body) (p : Phone) (n : Next) :=
  join (.word xs p {}) n [oral (phone p),oral n.onset]

theorem keep (xs : Body) (p : Phone) (n : Next) (c : Conditions)
    (ok : p = .longI ∨ p = .longU ∨ p = .listed .e) :
    VowelEdge.run ⟨.word xs p {ending := .nominalDual},n,c⟩ =
      [(.normal .marked (.hold (oral (phone p))),held xs p n)] := by
  let w : Form := .word xs p {ending := .nominalDual}
  have v : ∃ x, IkChain.vowel? (phone w.last) = some x := by
    rcases ok with rfl | rfl | rfl
    · exact ⟨.«ī»,rfl⟩
    · exact ⟨.«ū»,rfl⟩
    · exact ⟨.e,rfl⟩
  have m : Pragrhya.outcomes w n.context = [.marked] := by
    rw [Pragrhya.outcomes_shape,if_neg (by simp [w]),if_neg (by simp [w,Form.analysis])]
    have g : Pragrhya.Ground w n.context .dual := ⟨.inl rfl,ok⟩
    exact if_neg (fun h => Pragrhya.triggers_empty_iff.mp h ⟨.dual,g⟩)
  have a : WordContact.Entitled w n .marked :=
    (WordContact.outcome_iff ..).mp (by rw [m]; exact List.mem_cons_self)
  have s := (WordContact.step_iff w n (.hold (oral (phone p))) .marked a).mpr rfl
  obtain ⟨x,h⟩ := v
  change VowelEdge.run ⟨w,n,c⟩ = _
  simp only [VowelEdge.run,h,ShortGrant.reasons,WordContact.run,m,List.map_cons,
    List.map_nil,s]
  rfl

private theorem free (w : Form) (n : Next) (c : Conditions)
    (x : Initial.Vowel) (h : phone w.last = TimedIk.actual x)
    (ec : x = .e ∨ x = .au) (a : Pragrhya.outcomes w n.context = [.plain])
    (ordinary : ¬ WordContact.VedicAng w n) :
    VowelEdge.run ⟨w,n,c⟩ =
      [(.normal .plain .pending,join w n ((PlainEc.run x n.head).map oral))] := by
  have disabled : ShortGrant.reasons w n c = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro r m
    have t := ((VowelShort.reasons_iff _ _ _ _ h r).mp m).2.2
    cases r <;> rcases ec with rfl | rfl <;> exact (by decide : ¬ _) t.1
  have pending : WordContact.regular w n = .pending := by
    rw [WordContact.regular,h]
    rcases ec with rfl | rfl <;> rfl
  have s : WordContact.step w n .plain = .pending :=
    (WordContact.step_iff w n _ .plain ((WordContact.outcome_iff ..).mp
      (by rw [a]; exact List.mem_cons_self))).mpr
      (.inr ⟨ordinary,(WordContact.regular_iff ..).mp pending⟩)
  have ne : ¬ (x = .a ∨ x = .«ā») := by rcases ec with rfl | rfl <;> decide
  simp only [VowelEdge.run,(IkChain.vowel_iff ..).mpr h,disabled,WordContact.run,a,
    List.map_cons,List.map_nil,s,VowelEdge.finish,VowelEdge.expand,if_neg ne]
  rfl

/-! ## High vowels

A checked inflection retains its technical index and marker evidence.
Pass on the number of its attached ending. The spelling of the new
word analysis must agree with the word produced at the first junction.
The consonant-final accusatives do not feed this vowel pass. -/

open DualVowel (Series Class Move)

structure Stem where
  body : Body
  series : Series
  cls : Class

def request (s : Stem) (d : Case) (k : Nat) (n : Next) : DualVowel.Request :=
  ⟨⟨text s.body,s.series,s.cls⟩,d,k,n.vedic⟩

def high : Series → Phone
  | .i => .longI
  | .u => .longU

def glide : Series → Phone
  | .i => .listed .y
  | .u => .listed .v

def expose (s : Stem) (h : DualVowel.History) : Option Form :=
  let a : Pragrhya.Analysis := {ending := tag h.2.1.ending.num}
  match h.2.2 with
  | .joint => some (.word s.body (high s.series) a)
  | .yan => some (.word (s.body ++ [glide s.series]) (.listed .au) a)
  | _ => none

theorem fidelity (s : Stem) (d : Case) (k : Nat) (n : Next) (h : DualVowel.History)
    (w : String) (f : Form) (a : (h,w) ∈ DualVowel.grammar.run (request s d k n))
    (e : expose s h = some f) :
    k = 2 ∧ f.analysis.ending = .nominalDual ∧ text f.sounds = w := by
  rcases h with ⟨r,⟨b,u⟩,t⟩
  obtain ⟨⟨⟨_,num,_⟩,eq,_⟩,spell⟩ := (DualVowel.sound_complete ..).mp a
  change b = _ at eq
  subst b
  cases u with
  | dual l v =>
    rcases spell with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    all_goals
      simp only [expose,Option.some.injEq] at e
      subst f
      refine ⟨num,rfl,?_⟩
      rcases s with ⟨xs,family,b⟩
      cases family <;>
        simp only [Form.sounds,Form.initial,Form.last,List.append_assoc,
          List.cons_append,List.nil_append] <;>
        simp only [text,Integration.Nasal.spell,List.map_append,String.join,List.foldl_append,List.map_cons,List.map_nil,
          List.foldl_cons,List.foldl_nil,String.append_assoc,request,DualVowel.Stem.withTail] <;>
        rfl
  | am =>
    obtain ⟨rfl,_⟩ := spell
    contradiction
  | shas =>
    rcases spell with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> contradiction

def expanded (s : Stem) (n : Next) : Phrase :=
  (s.body.map (oral ∘ phone) ++
    [oral (phone (glide s.series)),oral .aa,oral (.p .v),oral n.onset]) ++ n.tail.map oral

private theorem after_glide (s : Stem) (n : Next) (c : Conditions) :
    VowelEdge.run ⟨.word (s.body ++ [glide s.series]) (.listed .au)
      {ending := .nominalDual},n,c⟩ =
      [(.normal .plain .pending,expanded s n)] := by
  have u : PlainEc.run .au n.head = [.aa,.p .v,n.onset] :=
    (PlainEc.run_iff _ _ (by decide) _).mpr (.inr ⟨by simp [PlainEc.Merges],
      .inr (.inr (.inr ⟨rfl,rfl⟩))⟩)
  rw [free _ n c .au rfl (.inr rfl) (by rfl) (by simp [WordContact.VedicAng]),u]
  simp [join,Form.initial,expanded]

def continueAt (s : Stem) (n : Next) (c : Conditions) (h : DualVowel.History) :=
  (expose s h).toList.flatMap (fun f => VowelEdge.run ⟨f,n,c⟩)

def Contact (s : Stem) (n : Next) (m : Move) (t : VowelEdge.History) (ys : Phrase) :=
  (m = .joint ∧ t = .normal .marked (.hold (oral (phone (high s.series)))) ∧
    ys = held s.body (high s.series) n) ∨
  (m = .yan ∧ t = .normal .plain .pending ∧ ys = expanded s n)

private theorem contact_iff (s : Stem) (d : Case) (k : Nat) (n : Next) (c : Conditions)
    (h : DualVowel.History) (w : String) (t : VowelEdge.History) (ys : Phrase)
    (a : DualVowel.License (request s d k n) h w) :
    (t,ys) ∈ continueAt s n c h ↔ k = 2 ∧ Contact s n h.2.2 t ys := by
  have hv : high s.series = .longI ∨ high s.series = .longU ∨ high s.series = .listed .e :=
    by cases s.series <;> simp [high]
  rcases h with ⟨r,⟨b,u⟩,m⟩
  obtain ⟨⟨⟨_,num,_⟩,_,_⟩,spell⟩ := a
  cases u with
  | dual l v =>
    change k = 2 at num
    have tagdu : tag (DualVowel.Ending.dual l v).num = .nominalDual := rfl
    rcases spell with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;>
      simp [continueAt,expose,Contact,num,tagdu,keep _ _ _ _ hv,after_glide]
  | am =>
    obtain ⟨rfl,_⟩ := spell
    simp [continueAt,expose,Contact]
  | shas =>
    rcases spell with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> simp [continueAt,expose,Contact]

def run (s : Stem) (d : Case) (k : Nat) (n : Next) (c : Conditions) :=
  (DualVowel.grammar.run (request s d k n)).flatMap fun p =>
    (continueAt s n c p.1).map fun q => (p.1,p.2,q.1,q.2)

-- connects: Panini.Whole.DualVowel | Panini.Whole.VowelEdge | run_iff | The realized final and the attached ending determine the second contact, with both Vedic histories retained.
theorem run_iff (s : Stem) (d : Case) (k : Nat) (n : Next) (c : Conditions)
    (h : DualVowel.History) (w : String) (t : VowelEdge.History) (ys : Phrase) :
    (h,w,t,ys) ∈ run s d k n c ↔
      DualVowel.License (request s d k n) h w ∧ k = 2 ∧ Contact s n h.2.2 t ys := by
  simp only [run,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨⟨u,v⟩,ok,⟨a,z⟩,m,e⟩
    cases e
    have l := (DualVowel.sound_complete ..).mp ok
    exact ⟨l,(contact_iff _ _ _ _ _ _ _ _ _ l).mp m⟩
  · rintro ⟨a,b⟩
    exact ⟨(h,w),(DualVowel.sound_complete ..).mpr a,(t,ys),
      (contact_iff _ _ _ _ _ _ _ _ _ a).mpr b,rfl⟩

/-- Recover the exact word presented to the second pass from any
joined history. Both branches are dual. Only the earlier joint
substitute licenses the designation, even before another vowel
of the very same family. -/
-- connects: Panini.Certified.Opening | Panini.Whole.VowelEdge | boundary | The derivation supplies the word, its inflectional analysis and the earlier move which licenses protection.
theorem boundary {s : Stem} {d : Case} {k : Nat} {n : Next} {c : Conditions}
    {h : DualVowel.History} {w : String} {t : VowelEdge.History} {ys : Phrase}
    (m : (h,w,t,ys) ∈ run s d k n c) :
    ∃ f, expose s h = some f ∧ text f.sounds = w ∧ f.analysis.ending = .nominalDual ∧
      (∀ following, Certified.Opening.regularDual ⟨f,following,.marked⟩ = true ↔
        h.2.2 = .joint) ∧ VowelEdge.Allows ⟨f,n,c⟩ t ys := by
  obtain ⟨a,r⟩ := (run_iff ..).mp m
  have j := (contact_iff s d k n c h w t ys a).mpr r
  rw [continueAt,List.mem_flatMap] at j
  obtain ⟨f,e,ok⟩ := j
  have p : expose s h = some f := Option.mem_toList.mp e
  obtain ⟨_,tagged,spell⟩ := fidelity s d k n h w f ((DualVowel.sound_complete ..).mpr a) p
  refine ⟨f,p,spell,tagged,?_,(VowelEdge.exact ..).mp ok⟩
  intro following
  rw [Certified.Opening.exactDual.iff_spec]
  simp only [Certified.Opening.regularDualSpec,tagged,true_or,true_and,and_true]
  rcases r.2 with ⟨j,_⟩ | ⟨j,_⟩ <;>
    simp only [expose,j,Option.some.injEq] at p <;> subst f <;>
    cases s.series <;> simp [j,high,Form.last]

/-! ## One citation, two different outcomes

Search the whole neuter paradigm for the form in e. The count and
the assigned case are unrestricted. The attachment recorded in the
history supplies both the ending tag and the locative interpretation. -/

def neuter (xs : Body) (d : Case) (k : Nat) : Nominal.Request :=
  ⟨text xs ++ "a",.neuter,d,k⟩

def Valid (xs : Body) := Nominal.BaseOf (text xs ++ "a") (text xs)

def Direct (d : Case) := d = .nom ∨ d = .acc

theorem citations (xs : Body) (d : Case) (k : Nat) :
    (∃ h, Nominal.Licenses (neuter xs d k) h (text xs ++ "e")) ↔
      Valid xs ∧ ((Direct d ∧ k = 2) ∨ (d = .loc ∧ k = 1)) := by
  have base : (∃ h, Nominal.Licenses (neuter xs d k) h (text xs ++ "e")) → Valid xs := by
    rintro ⟨_,⟨b,_,a,_⟩,_⟩
    change Nominal.BaseOf (text xs ++ "a") b at a
    have eq : text xs = b := by
      have t := a.1
      rw [String.data_append] at t
      exact String.ext (List.append_cancel_right t)
    subst b
    exact a
  by_cases hb : Valid xs
  · have e : text xs ++ "e" ∈ Grammar.Paradigm.forms (text xs) .neuter .nom .du := by
      unfold Grammar.Paradigm.forms
      cases (Integration.Retroflex.nasalAfter (text xs) == 'R') <;> exact List.mem_cons_self
    have found := Grammar.Paradigm.analyze_exact ((Nominal.parse_iff _ _).mpr hb) e
    rw [Nominal.inverse,and_iff_right hb]
    simp only [neuter,found,Grammar.Paradigm.readings,List.mem_cons,Prod.mk.injEq,
      List.not_mem_nil,or_false]
    constructor
    · rintro ⟨_,a,⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩⟩
      · exact .inl ⟨.inl h,a⟩
      · exact .inl ⟨.inr h,a⟩
      · exact .inr ⟨h,a⟩
    · rintro (⟨h|h,a⟩ | ⟨h,a⟩)
      · exact ⟨.du,a,.inl ⟨h,rfl⟩⟩
      · exact ⟨.du,a,.inr (.inl ⟨h,rfl⟩)⟩
      · exact ⟨.sg,a,.inr (.inr ⟨h,rfl⟩)⟩
  · exact iff_of_false (mt base hb) (fun e => hb e.1)

def annotation (xs : Body) (a : Nominal.Affixed) : Form :=
  .word xs (.listed .e) {ending := tag a.num,locativeSense := a.cas == .loc}

def analyses (xs : Body) (d : Case) (k : Nat) :=
  ((Nominal.grammar false).run (neuter xs d k)).filterMap fun p =>
    if p.2 = text xs ++ "e" then some (annotation xs p.1.2.1) else none

def dualE (xs : Body) : Form := .word xs (.listed .e) {ending := .nominalDual}
def locE (xs : Body) : Form := .word xs (.listed .e) {locativeSense := true}

private theorem annotated (xs : Body) (d : Case) (k : Nat) (h : Nominal.History)
    (a : Nominal.Licenses (neuter xs d k) h (text xs ++ "e")) :
    (Direct d ∧ k = 2 ∧ annotation xs h.2.1 = dualE xs) ∨
    (d = .loc ∧ k = 1 ∧ annotation xs h.2.1 = locE xs) := by
  obtain ⟨_,cases⟩ := (citations xs d k).mp ⟨h,a⟩
  obtain ⟨b,q,_,r,_,p⟩ := a.1
  rw [p]
  change Nominal.Numbered k q at r
  rcases cases with ⟨d',rfl⟩ | ⟨rfl,rfl⟩
  · have hq : q = .du :=
      Option.some.inj (((Nominal.column ..).mpr r).symm.trans (by rfl))
    subst q
    exact .inl ⟨d',rfl,by rcases d' with rfl|rfl <;> rfl⟩
  · have hq : q = .sg :=
      Option.some.inj (((Nominal.column ..).mpr r).symm.trans (by rfl))
    subst q
    exact .inr ⟨rfl,rfl,rfl⟩

theorem analyses_iff (xs : Body) (d : Case) (k : Nat) (f : Form) :
    f ∈ analyses xs d k ↔ Valid xs ∧
      ((Direct d ∧ k = 2 ∧ f = dualE xs) ∨ (d = .loc ∧ k = 1 ∧ f = locE xs)) := by
  rw [analyses,List.mem_filterMap]
  constructor
  · rintro ⟨⟨h,w⟩,a,p⟩
    simp only [Option.ite_none_right_eq_some,Option.some.injEq] at p
    obtain ⟨rfl,rfl⟩ := p
    have l := (Nominal.sound_complete ..).mp a
    exact ⟨((citations xs d k).mp ⟨_,l⟩).1,annotated xs d k h l⟩
  · rintro ⟨v,p⟩
    have found : (Direct d ∧ k = 2) ∨ (d = .loc ∧ k = 1) :=
      p.imp (fun a => ⟨a.1,a.2.1⟩) (fun a => ⟨a.1,a.2.1⟩)
    obtain ⟨h,l⟩ := (citations xs d k).mpr ⟨v,found⟩
    refine ⟨(h,text xs ++ "e"),(Nominal.sound_complete ..).mpr l,?_⟩
    simp only [if_true,Option.some.injEq]
    rcases annotated xs d k h l with ⟨_,eq,a⟩ | ⟨_,eq,a⟩ <;>
      rcases p with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ <;> first | exact a | contradiction

def altered (xs : Body) (n : Next) : Phrase :=
  join (locE xs) n (if n.head = .a then [oral (.p .e)]
    else [oral (.p .a),oral (.p .y),oral n.onset])

private theorem locative (xs : Body) (n : Next) (c : Conditions) :
    VowelEdge.run ⟨locE xs,n,c⟩ = [(.normal .plain .pending,altered xs n)] := by
  rw [free _ n c .e rfl (.inl rfl) (by rfl) (by simp [WordContact.VedicAng,locE])]
  have a : PlainEc.run .e n.head = if n.head = .a then [.p .e]
      else [.p .a,.p .y,n.onset] := by
    rw [PlainEc.run_iff _ _ (by decide)]
    by_cases h : n.head = .a
    · rw [if_pos h]
      exact .inl ⟨⟨.inl rfl,h⟩,rfl⟩
    · rw [if_neg h]
      exact .inr ⟨fun t => h t.2,.inl ⟨rfl,rfl⟩⟩
  rw [a,altered]
  split <;> rfl

def runE (xs : Body) (d : Case) (k : Nat) (n : Next) (c : Conditions) :=
  (analyses xs d k).flatMap fun f => VowelEdge.pass.outputs ⟨f,n,c⟩

-- connects: Panini.Whole.Nominal | Panini.Whole.VowelEdge | runE_iff | Only direct dual e survives in hiatus. The same locative singular e undergoes pūrvarūpa or expansion.
theorem runE_iff (xs : Body) (d : Case) (k : Nat) (n : Next) (c : Conditions) (ys : Phrase) :
    ys ∈ runE xs d k n c ↔ Valid xs ∧
      ((Direct d ∧ k = 2 ∧ ys = held xs (.listed .e) n) ∨
       (d = .loc ∧ k = 1 ∧ ys = altered xs n)) := by
  have dual : VowelEdge.pass.outputs ⟨dualE xs,n,c⟩ = [held xs (.listed .e) n] := by
    change (VowelEdge.run ⟨dualE xs,n,c⟩).map Prod.snd = _
    rw [dualE,keep _ _ _ _ (.inr (.inr rfl))]
    rfl
  have loc : VowelEdge.pass.outputs ⟨locE xs,n,c⟩ = [altered xs n] := by
    change (VowelEdge.run ⟨locE xs,n,c⟩).map Prod.snd = _
    rw [locative]
    rfl
  simp only [runE,List.mem_flatMap,analyses_iff]
  constructor
  · rintro ⟨f,⟨v,⟨a,b,rfl⟩|⟨a,b,rfl⟩⟩,h⟩
    · exact ⟨v,.inl ⟨a,b,by simpa [dual] using h⟩⟩
    · exact ⟨v,.inr ⟨a,b,by simpa [loc] using h⟩⟩
  · rintro ⟨v,⟨a,b,rfl⟩|⟨a,b,rfl⟩⟩
    · exact ⟨_,⟨v,.inl ⟨a,b,rfl⟩⟩,by simp [dual]⟩
    · exact ⟨_,⟨v,.inr ⟨a,b,rfl⟩⟩,by simp [loc]⟩

theorem distinct (xs : Body) (n : Next) : held xs (.listed .e) n ≠ altered xs n := by
  intro k
  have l := congrArg List.length k
  unfold held altered at l
  split at l <;> simp [join,locE,Form.initial] at l

/-- Only the body and the following word are known here. The filter
confirms all phones, including the suffix of the next word. -/
def read (xs : Body) (n : Next) (ys : Phrase) : Option Nat :=
  if Integration.Retroflex.base? (text xs ++ "a") = some (text xs) then
    if ys = held xs (.listed .e) n then some 2
    else if ys = altered xs n then some 1 else none
  else none

theorem reader (xs : Body) (n : Next) (ys : Phrase) (c : Conditions) (k : Nat) :
    read xs n ys = some k ↔ ∃ d, ys ∈ runE xs d k n c := by
  have reduced : (∃ d, ys ∈ runE xs d k n c) ↔
      Valid xs ∧ ((k = 2 ∧ ys = held xs (.listed .e) n) ∨ (k = 1 ∧ ys = altered xs n)) := by
    simp only [runE_iff]
    constructor
    · rintro ⟨_,v,⟨_,a⟩|⟨_,a⟩⟩
      · exact ⟨v,.inl a⟩
      · exact ⟨v,.inr a⟩
    · rintro ⟨v,a|a⟩
      · exact ⟨.nom,v,.inl ⟨.inl rfl,a⟩⟩
      · exact ⟨.loc,v,.inr ⟨rfl,a⟩⟩
  rw [reduced,read,Option.ite_none_right_eq_some,Nominal.parse_iff]
  apply and_congr Iff.rfl
  by_cases h : ys = held xs (.listed .e) n
  · subst ys
    simp [distinct,(distinct xs n).symm,eq_comm]
  · simp [h,eq_comm,and_comm]


/-- In particular a computation given every phone of the first word
and a fixed second word still cannot give the right output for both
analyses. The direct cases themselves remain indistinguishable. -/
theorem no_spelling_rule (xs : Body) (v : Valid xs) (n : Next) (c : Conditions) :
    ¬ ∃ predict : Body → List Phrase, ∀ d k f, f ∈ analyses xs d k →
      predict f.sounds = runE xs d k n c := by
  rintro ⟨predict,p⟩
  have a := p .nom 2 (dualE xs) ((analyses_iff ..).mpr ⟨v,.inl ⟨.inl rfl,rfl,rfl⟩⟩)
  have b := p .loc 1 (locE xs) ((analyses_iff ..).mpr ⟨v,.inr ⟨rfl,rfl,rfl⟩⟩)
  have same : runE xs .nom 2 n c = runE xs .loc 1 n c := a.symm.trans b
  have m : held xs (.listed .e) n ∈ runE xs .nom 2 n c :=
    (runE_iff ..).mpr ⟨v,.inl ⟨.inl rfl,rfl,rfl⟩⟩
  have e := (reader xs n _ c 2).mpr ⟨.nom,m⟩
  rw [same] at m
  have f := (reader xs n _ c 1).mpr ⟨.loc,m⟩
  exact (by decide : some 2 ≠ some 1) (e.symm.trans f)

/-! ## Examples and exclusions -/

def agni : Stem := ⟨[.listed .a,.listed .g,.listed .n],.i,.shortM⟩
def vayu : Stem := ⟨[.listed .v,.longA,.listed .y],.u,.shortM⟩
def varahi : Stem := ⟨[.listed .v,.longA,.listed .r,.longA,.listed .h],.i,.longF⟩

def paired (s : Stem) (d : Case) (k : Nat) (n : Next) :=
  (run s d k n {}).map fun z => (z.2.1,z.2.2.2)

theorem samples :
    paired agni .acc 2 (.iti false) =
      [("agnī",[.p .a,.p .g,.p .n,.ii,.p .i,.p .t,.p .i].map oral)] ∧
    paired vayu .nom 2 (.iti false) =
      [("vāyū",[.p .v,.aa,.p .y,.uu,.p .i,.p .t,.p .i].map oral)] ∧
    paired varahi .nom 2 (.iti true) =
      [("vārāhī",[.p .v,.aa,.p .r,.aa,.p .h,.ii,.p .i,.p .t,.p .i].map oral),
       ("vārāhyau",[.p .v,.aa,.p .r,.aa,.p .h,.p .y,.aa,.p .v,.p .i,.p .t,.p .i].map oral)] ∧
    paired agni .acc 1 (.iti false) = [] ∧
    paired agni .acc 4 (.iti false) = [] := by decide +kernel

def phal : Body := [.listed .ph,.listed .a,.listed .l]
def atra : Next := .other .a [.p .t,.p .r,.p .a] false

theorem phale :
    (analyses phal .nom 2).map (fun f => text f.sounds) = ["phale"] ∧
    (analyses phal .loc 1).map (fun f => text f.sounds) = ["phale"] ∧
    runE phal .acc 2 atra {} = [[.p .ph,.p .a,.p .l,.p .e,.p .a,.p .t,.p .r,.p .a].map oral] ∧
    runE phal .loc 1 atra {} = [[.p .ph,.p .a,.p .l,.p .e,.p .t,.p .r,.p .a].map oral] ∧
    read phal (.iti false) ([.p .ph,.p .a,.p .l,.p .a,.p .y,.p .i,.p .t,.p .i].map oral) = some 1 ∧
    read phal (.iti false) ([.p .ph,.p .a,.p .l,.p .e,.p .i,.p .t,.p .i].map oral) = some 2 ∧
    read phal atra ([.p .ph,.p .a,.p .l,.p .a,.p .y,.p .a,.p .t,.p .r,.p .a].map oral) = none ∧
    runE phal .loc 2 atra {} = [] := by decide +kernel

end Panini.Whole.VowelDual
