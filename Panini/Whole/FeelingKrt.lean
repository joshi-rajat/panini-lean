import Panini.Whole.PrefixStack
import Panini.Whole.YucName
import Panini.Whole.StriyaSurface
import Panini.Whole.HabitWitness
import Panini.Derivation.PastAgents
import Panini.Derivation.DispositionVerbs
import Panini.Certified.Habitual

/-!
# Which action does pra modify? From ju to feminine agreement

For the sūtra root ju in motion the Kāśikā gives javanaḥ at 3.2.150
and prajavī, prajavinau at 3.2.156. The Nyāsa on 156 identifies the
already available yuc and explains that the final i protects n from
it status. We take ini to displace that yuc in the specified pra
construction, as in DispositionVerbs.ju_forms. This is a local choice,
with no general ban on co-occurrence of characteristic suffixes.

DispositionVerbs and VariableAgents deal with the masculine and take
the preverb analysis as input. Here a candidate pra belongs to a larger
analysis. Its own denotation and the actions to which it is related
determine whether it enters this derivative. Absence is represented
by no links. Independently, a disposition, practice or excellence must
belong to this agent and this action. The input identifies the agent,
the referent, current actions and the requested feminine agreement cell.
Only the word for this node is returned.

We predict ordinary feminine forms at pause. The two suffixes are
free ārdhadhātukas with their conventional citations. The output of
7.1.1 or the in residue determines the right vowel after jo. The
computed nominal then goes through the short-a or n-final gateway.
Neither suffix is ugit. The two stems are outside exceptional feminine
classes. No other preverb, other kṛt competition, karmakartṛ, Vedic
variant, accent, address or external junction. We use the unaccented
dental n spelling of these bases, also seen in the cited masculine
examples. The contact here is internal. The feminine and oblique
forms are predictions, distinct from those source examples.

* Kāśikā 1.4.58–60, especially kriyāyoga in 59
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/04/
* Kāśikā 3.2.134, 150 and 156, with Nyāsa at 156
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/nyAsaH/03/
* Kāśikā 4.1.4–5, short a and the n-final class
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.5.htm
* Kāśikā 7.1.1, 7.3.84, 105 and 6.1.68, 77–78, 101
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
-/
namespace Panini.Whole.FeelingKrt

open Batch Certified
open Striya (Slot Ground)

inductive Affix where
  | yuc | ini
  deriving DecidableEq, Repr

abbrev Fact := (Nat × Nat) × Habitual.Reading

structure Request where
  node : Nat
  agent : Nat
  referent : Nat
  present : List Nat
  facts : List Fact
  reference : Certified.Particles.Reference := .nonSubstantial
  related : List Nat := []
  slot : Slot := .subject

def Linked (x : Request) := x.reference = .nonSubstantial ∧ x.node ∈ x.related

def Domain (x : Request) :=
  x.node ∈ x.present ∧ x.referent = x.agent ∧
  (((x.node,x.agent),Habitual.Reading.disposition) ∈ x.facts ∨
   ((x.node,x.agent),Habitual.Reading.custom) ∈ x.facts ∨
   ((x.node,x.agent),Habitual.Reading.excellence) ∈ x.facts)

def boundPra (x : Request) :=
  Stack.marked ⟨x.node,.other "ju",true⟩
    {word := "pra",reference := x.reference,related := x.related}

theorem boundPra_iff (x : Request) : boundPra x = true ↔ Linked x := by
  have p : "pra" ∈ B015.pradi := by decide
  simp only [boundPra,Stack.marked_iff,Stack.Member,p,true_and,Linked]

def readings (x : Request) :=
  (x.facts.filter fun f => f.1 == (x.node,x.agent)).map Prod.snd

theorem readings_iff (x : Request) (r : Habitual.Reading) :
    r ∈ readings x ↔ ((x.node,x.agent),r) ∈ x.facts := by
  simp only [readings,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨_,_⟩,⟨h,rfl⟩,rfl⟩
    exact h
  · exact fun h => ⟨_,⟨h,rfl⟩,rfl⟩

def label : Affix → String
  | .yuc => "yuc"
  | .ini => "ini"

def trial (x : Request) (a : Affix) : Habitual.Query :=
  let front := if boundPra x then [Habitual.Prior.upa "pra"] else []
  {stem := .root "ju", front := front, present := x.present.contains x.node,
   role := if x.referent = x.agent then .agent else .other,
   readings := readings x,
   result := .give ((front.map Habitual.Part.prior).reverse ++
      [.base (.root "ju"),.krt (label a)])}

def general (x : Request) :=
  Habitual.enumerated ⟨trial x .yuc,[.consonant "j",.vowel "u"],[],false⟩

def special (x : Request) := Habitual.swift (trial x .ini)

theorem licensed_iff (x : Request) (a : Affix) :
    Habitual.Licensed (trial x a) (label a) ↔ Domain x := by
  have ht : Habitual.Takes (trial x a) (label a) := (Habitual.takes_iff ..).mp rfl
  rw [Habitual.Licensed,and_iff_left ht]
  by_cases e : x.referent = x.agent <;>
    simp [Habitual.Relevant,Habitual.Typical,trial,Domain,e,readings_iff]

theorem general_iff (x : Request) : general x = true ↔ Domain x := by
  rw [general,Habitual.exactTen.iff_spec,Habitual.TenSpec,and_iff_right (.inl rfl)]
  exact licensed_iff x .yuc

-- connects: Panini.Whole.PrefixStack | Panini.Certified.Habitual | special_iff | The attachment of this occurrence supplies the preverb needed for ini on this very agent's ju.
theorem special_iff (x : Request) : special x = true ↔ Domain x ∧ Linked x := by
  have front : (trial x .ini).front = [.upa "pra"] ↔ Linked x := by
    rw [← boundPra_iff]
    unfold trial
    cases boundPra x <;> simp
  rw [special,Habitual.exactSwift.iff_spec,front,
    and_iff_right (show (trial x .ini).stem = .root "ju" from rfl),and_comm]
  exact and_congr_left fun _ => licensed_iff x .ini

def choose (x : Request) : Option Affix :=
  if special x then some .ini else if general x then some .yuc else none

def Wins (x : Request) (a : Affix) := Domain x ∧ (a = .ini ↔ Linked x)

theorem priority (x : Request) (a : Affix) : choose x = some a ↔ Wins x a := by
  by_cases d : Domain x <;> by_cases l : Linked x <;> cases a <;>
    simp [choose,special_iff,general_iff,Wins,d,l]

/-! Both branches reach a real vowel contact. Use the prior parses
of the nasal glide of yuc and the final nasalized recitation i of ini. -/

def exponent : Affix → List Char
  | .yuc => YucName.expose .yuc
  | .ini => Derivation.PastAgents.residue .ini

def ending : Affix → List Char
  | .yuc => ['a','n','a']
  | .ini => ['i','n']

theorem exponent_eq (a : Affix) : exponent a = ending a := by
  cases a with
  | yuc =>
    apply ((YucName.expose_iff .yuc _).mp _).symm
    exact .inl ⟨.inl rfl,by decide,.inl ⟨(YucName.markers .yuc).2.2.2,rfl⟩⟩
  | ini =>
    rw [exponent,Derivation.PastAgents.two_in.1]
    rfl

def gradeSite (a : Affix) : VerbAlternation.Site :=
  {left := ['j'],trial := 'u',right := [],a := {cls := .ardha,text := exponent a},
   out := ['j'] ++ B175.guna 'u'}

def grade (a : Affix) :=
  if VerbAlternation.regularRun (gradeSite a) then (gradeSite a).out else ['j','u']

theorem grade_eq (a : Affix) : grade a = ['j','o'] := by
  have h : VerbAlternation.regularRun (gradeSite a) = true := by
    rw [VerbAlternation.exactRegular.iff_spec]
    exact ⟨⟨.inr rfl,by simp [gradeSite]⟩,rfl,['o'],.inr (.inl ⟨.inl rfl,rfl⟩),rfl⟩
  rw [grade,if_pos h]
  rfl

def join (g b : List Char) :=
  if Sandhi.ac (YuVuStem.read b.head?) then
    (YuVuStem.pieces g).map fun z => g.dropLast ++ YuVuStem.write z ++ b
  else none

theorem join_iff (g b w : List Char) : join g b = some w ↔ YuVuStem.Contact g b w := by
  simp only [YuVuStem.contact_iff,YuVuStem.Onset,join,Option.ite_none_right_eq_some,
    Option.map_eq_some',eq_comm (b := w)]

-- connects: Panini.Whole.YucName | Panini.Whole.YuVuStem | junction | The expanded yu and the intact in each let the o of jo expand to av, while untreated yu cannot.
theorem junction (a : Affix) :
    join (grade a) (exponent a) = some (['j','a','v'] ++ ending a) := by
  rw [join_iff,grade_eq,exponent_eq]
  refine ⟨[Sandhi.basic .a,Sandhi.basic .v],?_,rfl⟩
  rw [← Sandhi.exactExpansion.iff_spec]
  cases a <;> rfl

theorem raw_blocked (w : List Char) :
    ¬ YuVuStem.Contact (grade .yuc) (YucName.residue .yuc) w := by
  intro h
  have v := ((YuVuStem.contact_iff ..).mp h).1
  rw [(YucName.markers .yuc).2.2.2] at v
  exact Bool.false_ne_true v

abbrev Middle := String × Slot

def headWord : Affix → String
  | .yuc => "javana"
  | .ini => "prajavin"

def form (x : Request) (a : Affix) : Option Middle :=
  (join (grade a) (exponent a)).map fun p =>
    ((if boundPra x then "pra" else "") ++ String.mk p,x.slot)

theorem formed {x : Request} {a : Affix} (h : Wins x a) :
    form x a = some (headWord a,x.slot) := by
  have link : boundPra x = true ↔ a = .ini := (boundPra_iff x).trans h.2.symm
  rw [form,junction]
  cases a <;> simp only [Option.map_some,link,reduceCtorEq,if_true,if_false] <;> rfl

def generate (x : Request) :=
  ((choose x).bind fun a => (form x a).map (a,·)).toList

def StemReading (x : Request) (a : Affix) (m : Middle) :=
  Wins x a ∧ m = (headWord a,x.slot)

-- connects: Panini.Certified.Habitual | Panini.Whole.YuVuStem | generated_iff | Resolve pra-ju against the available yuc and realize the retained exponent at the graded vowel.
theorem generated_iff (x : Request) (a : Affix) (m : Middle) :
    (a,m) ∈ generate x ↔ StemReading x a m := by
  simp only [generate,Option.mem_toList,Option.mem_def,Option.bind_eq_some,Option.map_eq_some',priority,
    Prod.mk.injEq,StemReading]
  constructor
  · rintro ⟨b,h,z,e,rfl,rfl⟩
    exact ⟨h,Option.some.inj (e.symm.trans (formed h))⟩
  · rintro ⟨h,rfl⟩
    exact ⟨a,h,_,formed h,rfl,rfl⟩

def first : Pass Request Affix Middle where
  accepts := Domain
  allows := StemReading
  run := generate
  checked := generated_iff
  progress := by
    intro x
    constructor
    · intro d
      by_cases l : Linked x
      · exact ⟨.ini,_,⟨d,iff_of_true rfl l⟩,rfl⟩
      · exact ⟨.yuc,_,⟨d,iff_of_false (by decide) l⟩,rfl⟩
    · rintro ⟨_,_,⟨d,_⟩,_⟩
      exact d

/-! The next pass has no kṛt label. The short a or the n still on
the nominal is its sole diagnostic for the two ordinary grounds.
Use Striya's ṭāp branch. For ṅīp the corresponding oblique contact
is ī + ā or ī + o, with no āp-conditioned e. -/

def permit (m : Middle) (g : Ground) :=
  (Striya.candidates {word := m.1} m.2.caseOf m.2.number).contains
    (g,⟨m.1,g.basis⟩,m.2.tag)

def Last (w : String) (c : Char) := w.toList.getLast? = some c

theorem permits (m : Middle) :
    (permit m .aOrList = true ↔ Last m.1 'a') ∧
    (permit m .ending = true ↔ Last m.1 'ṛ' ∨ Last m.1 'n') := by
  simp [permit,List.contains_iff_mem,Striya.exact,Striya.Grounded,Feminines.Feminine,
    Feminines.Ends,Last,List.getLast?_eq_some_iff,Striya.Slot.tag]

def glide (dual : Bool) : Sandhi.Window :=
  let v := if dual then Sandhi.basic .o else Sandhi.aa
  ⟨Sandhi.ii,v,true,[Sandhi.basic .y,v]⟩

theorem glide_ok (dual : Bool) : Sandhi.beforeVowel Sandhi.yan (glide dual) = true := by
  rw [Sandhi.exactGlide.iff_spec]
  refine ⟨rfl,?_,.i,[Sandhi.basic .y],rfl,by decide,rfl⟩
  cases dual
  · exact .inr (.inl (by decide))
  · exact .inr (.inl (by decide))

def afterN (b : List Char) (u : String) : Option String :=
  if AgeStem.audible .ngip == [B008.oral .ii] then
    match u with
    | "su" =>
      if EkaCopy.residue .nominative == [.c .s] && LexicalChanges.loss68 HabitWitness.suSite
      then some (String.mk (b ++ ['ī'])) else none
    | "ṭā" =>
      if EkaCopy.residue .instrumental == [B008.oral .aa] &&
        Sandhi.beforeVowel Sandhi.yan (glide false)
      then some (String.mk (b ++ ['y','ā'])) else none
    | "os" =>
      if Sandhi.beforeVowel Sandhi.yan (glide true)
      then Conflict.Transfer.Trace.finish (b ++ ['y','o']) else none
    | _ => none
  else none

def iTail : Slot → List Char
  | .subject => ['ī']
  | .instrument => ['y','ā']
  | .genitive | .locative => ['y','o','ḥ']

-- connects: Panini.Certified.Sandhi | Panini.PluralTrace | n_contact | The ī of ṅīp yields y before os and the remaining terminal s reaches pause.
theorem n_contact (b : List Char) (k : Slot) :
    afterN b k.tag = some (String.mk (b ++ iTail k)) := by
  have h : LexicalChanges.loss68 HabitWitness.suSite = true := by
    rw [LexicalChanges.exactEnding.iff_spec]
    exact ⟨.inl ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩,rfl,rfl,rfl⟩
  have i : (AgeStem.audible .ngip == [B008.oral .ii]) = true := rfl
  unfold afterN
  rw [if_pos i]
  cases k with
  | subject =>
    change (if (_ && LexicalChanges.loss68 HabitWitness.suSite) = true then _ else _) = _
    rw [h]
    rfl
  | instrument =>
    change (if (_ && Sandhi.beforeVowel Sandhi.yan (glide false)) = true then _ else _) = _
    rw [glide_ok]
    rfl
  | genitive | locative =>
    change (if Sandhi.beforeVowel Sandhi.yan (glide true) then
      Conflict.Transfer.Trace.finish (b ++ ['y','o']) else none) = _
    rw [glide_ok,if_pos rfl,Conflict.Transfer.Trace.final_s]
    simp [iTail]

def takeN (m : Middle) := permit m .ending && !B063.endsIn m.1 'ṛ'

theorem takeN_iff (m : Middle) : takeN m = true ↔ Last m.1 'n' := by
  have r : B063.endsIn m.1 'ṛ' = true ↔ Last m.1 'ṛ' := by simp [B063.endsIn,Last]
  rw [takeN,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,r,(permits m).2]
  constructor
  · exact fun h => h.1.resolve_left h.2
  · intro n
    exact ⟨.inr n,fun e => by rw [Last,n] at e; contradiction⟩

def close (m : Middle) : Option (Ground × String) :=
  if permit m .aOrList then
    (Striya.realize m.1.toList.dropLast m.2.tag).map (Ground.aOrList,·)
  else if takeN m then (afterN m.1.toList m.2.tag).map (Ground.ending,·)
  else none

def AForm (m : Middle) := String.mk (m.1.toList.dropLast ++ m.2.tail)
def NForm (m : Middle) := String.mk (m.1.toList ++ iTail m.2)

def Inflected (m : Middle) (g : Ground) (w : String) :=
  (Last m.1 'a' ∧ g = .aOrList ∧ w = AForm m) ∨
  (Last m.1 'n' ∧ g = .ending ∧ w = NForm m)

-- connects: Panini.Whole.StriyaSlot | Panini.Whole.StriyaSurface | close_iff | Only the short-a proposal puts the word on the āp path to ay before the oblique endings.
theorem close_iff (m : Middle) (g : Ground) (w : String) :
    (g,w) ∈ (close m).toList ↔ Inflected m g w := by
  unfold close
  rw [Striya.realized,n_contact]
  by_cases a : Last m.1 'a'
  · have n : ¬Last m.1 'n' := by unfold Last at *; rw [a]; decide
    simp [(permits m).1,a,Inflected,n,AForm,eq_comm]
  · rw [if_neg (mt (permits m).1.mp a),Inflected,or_iff_right (fun t => a t.1)]
    by_cases n : Last m.1 'n'
    · rw [if_pos ((takeN_iff m).mpr n),and_iff_right n]
      change (g,w) ∈ [(Ground.ending,NForm m)] ↔ _
      rw [List.mem_singleton,Prod.mk.injEq]
    · rw [if_neg (mt (takeN_iff m).mp n)]
      exact iff_of_false (List.not_mem_nil) (fun t => n t.1)

def second : Pass Middle Ground String where
  accepts m := Last m.1 'a' ∨ Last m.1 'n'
  allows := Inflected
  run m := (close m).toList
  checked := close_iff
  progress := by
    intro m
    constructor
    · rintro (h|h)
      · exact ⟨_,_,.inl ⟨h,rfl,rfl⟩⟩
      · exact ⟨_,_,.inr ⟨h,rfl,rfl⟩⟩
    · rintro ⟨_,_,⟨h,_⟩|⟨h,_⟩⟩
      · exact .inl h
      · exact .inr h

theorem feeds : first.Feeds second := by
  rintro x a m ⟨_,rfl⟩
  cases a
  · exact .inl rfl
  · exact .inr rfl

def grammar := first.chain second feeds

theorem progress (x : Request) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem continues {x : Request} {a : Affix} {m : Middle} (h : (a,m) ∈ first.run x) :
    ∃ g w, ((a,m,g),w) ∈ grammar.run x := first.continues second feeds h

/-- Scans only the supplied finite event lists, two local proposals,
fixed citations and a finite suP recital. Both passes return at most
one result. No fuel bound is imposed on the input evidence. -/
theorem bounded (x : Request) : (grammar.outputs x).length ≤ 1 := by
  rw [grammar,Pass.outputs_chain]
  change (((((choose x).bind fun a => (form x a).map (a,·)).toList).map
    (Prod.snd : Affix × Middle → Middle)).flatMap second.outputs).length ≤ 1
  cases (choose x).bind fun a => (form x a).map (a,·) with
  | none => decide
  | some r =>
    change ((second.outputs r.2) ++ []).length ≤ 1
    rw [List.append_nil]
    change (((close r.2).toList).map Prod.snd).length ≤ 1
    cases close r.2 <;> simp

def ground : Affix → Ground
  | .yuc => .aOrList
  | .ini => .ending

def target (a : Affix) (k : Slot) :=
  match a with
  | .yuc => String.mk ("javan".toList ++ k.tail)
  | .ini => String.mk ("prajavin".toList ++ iTail k)

private theorem terminal (a : Affix) (k : Slot) (g : Ground) (w : String) :
    Inflected (headWord a,k) g w ↔ g = ground a ∧ w = target a k := by
  cases a
  · have yes : Last "javana" 'a' := rfl
    have no : ¬ Last "javana" 'n' := by unfold Last; decide
    simp only [Inflected,headWord,yes,no,true_and,false_and,or_false]
    rfl
  · have yes : Last "prajavin" 'n' := rfl
    have no : ¬ Last "prajavin" 'a' := by unfold Last; decide
    simp only [Inflected,headWord,yes,no,true_and,false_and,false_or]
    rfl

theorem path_iff (x : Request) (a : Affix) (m : Middle) (g : Ground) (w : String) :
    ((a,m,g),w) ∈ grammar.run x ↔
      Wins x a ∧ m = (headWord a,x.slot) ∧ g = ground a ∧ w = target a x.slot := by
  rw [grammar.checked]
  change (StemReading x a m ∧ Inflected m g w) ↔ _
  constructor
  · rintro ⟨⟨h,rfl⟩,i⟩
    exact ⟨h,rfl,(terminal ..).mp i⟩
  · rintro ⟨h,rfl,i⟩
    exact ⟨⟨h,rfl⟩,(terminal ..).mpr i⟩

-- connects: Panini.Certified.Habitual | Panini.Whole.StriyaSlot | sound_complete | Resolve the overlapping suffixes from event evidence before passing the resulting final sound to the nominal gateway.
-- connects: Panini.Whole.PrefixStack | Panini.Whole.StriyaSurface | sound_complete | An unrelated pra leaves the ordinary ā stem and its ay contact, while a linked one gives an in stem and the ī glide.
theorem sound_complete (x : Request) (w : String) :
    w ∈ grammar.outputs x ↔ Domain x ∧
      ((Linked x ∧ w = target .ini x.slot) ∨ (¬ Linked x ∧ w = target .yuc x.slot)) := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨⟨a,m,g⟩,h⟩
    obtain ⟨⟨d,e⟩,_,_,t⟩ := (path_iff ..).mp ((grammar.checked ..).mpr h)
    cases a
    · exact ⟨d,.inr ⟨mt e.mpr (by decide),t⟩⟩
    · exact ⟨d,.inl ⟨e.mp rfl,t⟩⟩
  · rintro ⟨d,⟨h,t⟩|⟨h,t⟩⟩
    · exact ⟨(.ini,_,_), (grammar.checked ..).mp ((path_iff ..).mpr
        ⟨⟨d,iff_of_true rfl h⟩,rfl,rfl,t⟩)⟩
    · exact ⟨(.yuc,_,_), (grammar.checked ..).mp ((path_iff ..).mpr
        ⟨⟨d,iff_of_false (by decide) h⟩,rfl,rfl,t⟩)⟩

theorem surface_eq (a b : Affix) (k j : Slot) :
    target a k = target b j ↔ a = b ∧ k.tag = j.tag := by
  cases a <;> cases b <;> cases k <;> cases j <;> decide

/-- The actual cell may be ambiguous, but a shared spelling recovers
the same attachment decision even in two different event records. -/
theorem recovers {x y : Request} {w : String}
    (p : w ∈ grammar.outputs x) (q : w ∈ grammar.outputs y) :
    (Linked x ↔ Linked y) ∧ x.slot.tag = y.slot.tag := by
  obtain ⟨⟨a,m,g⟩,ha⟩ := (grammar.realizes ..).mp p
  obtain ⟨⟨b,n,f⟩,hb⟩ := (grammar.realizes ..).mp q
  obtain ⟨⟨_,ea⟩,_,_,u⟩ := (path_iff ..).mp ((grammar.checked ..).mpr ha)
  obtain ⟨⟨_,eb⟩,_,_,v⟩ := (path_iff ..).mp ((grammar.checked ..).mpr hb)
  obtain ⟨rfl,e⟩ := (surface_eq ..).mp (u.symm.trans v)
  exact ⟨ea.symm.trans eb,e⟩

/-- Compare the independent masculine calculation under its ordinary
characteristic reading. Only the dual, in which n is retained, gives
the stem shared with the feminine. -/
-- connects: Panini.Derivation.DispositionVerbs | Panini.Whole.StriyaSlot | retained | The surviving n seen before masculine au also supports ṅīp for the same preverb analysis.
theorem retained (x : Request) (obj : Bool) :
    "prajavinī" ∈ grammar.outputs {x with slot := .subject} ↔
    Domain x ∧ "prajavinau" ∈ (Derivation.DispositionVerbs.juForms
      Derivation.DispositionVerbs.usual (boundPra x) obj).2 := by
  rw [sound_complete,Derivation.DispositionVerbs.ju_forms]
  change (Domain x ∧ ((Linked x ∧ "prajavinī" = "prajavinī") ∨
     (¬ Linked x ∧ "prajavinī" = "javanā"))) ↔ _
  by_cases h : Linked x <;> simp [boundPra_iff,h]

def sample : Request :=
  {node := 7,agent := 3,referent := 3,present := [5,7],
   facts := [((5,3),.excellence),((7,3),.custom)],related := [5]}

def swift : Request := {sample with related := [5,7]}

def forms (x : Request) := Striya.Slot.subject :: [.instrument,.genitive,.locative]
  |>.map fun k => grammar.outputs {x with slot := k}

theorem contrasts :
    forms sample = [["javanā"],["javanayā"],["javanayoḥ"],["javanayoḥ"]] ∧
    forms swift = [["prajavinī"],["prajavinyā"],["prajavinyoḥ"],["prajavinyoḥ"]] ∧
    general swift = true ∧ special swift = true ∧ choose swift = some .ini := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {swift with facts := [((5,3),.excellence),((7,4),.custom)]} = [] ∧
    grammar.outputs {swift with present := [5]} = [] ∧
    grammar.outputs {swift with referent := 4} = [] ∧
    grammar.outputs {swift with facts := [((7,3),.ability)]} = [] ∧
    grammar.outputs {swift with reference := .substance} = ["javanā"] ∧
    "prajavanā" ∉ grammar.outputs swift ∧
    "prajavī" ∉ grammar.outputs swift ∧
    "prajavinayā" ∉ grammar.outputs {swift with slot := .instrument} := by
  have h : grammar.outputs swift = ["prajavinī"] := rfl
  have o : grammar.outputs {swift with slot := .instrument} = ["prajavinyā"] := rfl
  rw [h,o]
  exact ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩

end Panini.Whole.FeelingKrt
