import Panini.Certified.Adverbs
import Panini.Certified.PronounChanges
import Panini.Certified.Sandhi
import Panini.Whole.Pass

/-!
# From pronominal use to a word at pause

The request gives a principal uncompounded pronominal stem, a register and
an analysis. Spatial ablatives express source and spatial locatives place.
Time has its own case and day test. The modal reading does not inherit either
of these tests. Dvi is an excluded member of the same lexical inventory.

The local tests can return complete words. Here these words witness *offers*
only. The first pass forgets their spelling, resolves competition, and
identifies coextensive grants of one suffix. The second pass has to build
the word again from the base and effective affix, including its designation
and the distinction between t and th. Histories retain the chosen affix
and intermediate stem. In particular the two dā forms of sarva belong
to a single choice of affix.

Kāśikā on 5.3.1–4, 6–7, 10–13, 15–21 and 23–26. Adopt the reading retaining
tral in 12, the stipulated a of adhunā, and the additive reading in 20–21.
The designation in 1 is expressly used by the tyad series. For the internal
a + a contact see also the Bālamanoramā on 7.2.104 and the Nyāsa on 7.2.105.
* https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/तृतीयः_पादः
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.3.21.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.104.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.105.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.97.htm

Only the derived option is represented. No incoming tasi, particles,
honorific companion, fixed calendar expression, etad extension, or other
lexemes. Inputs supply the intended reading including any relevant deixis.
Predictions under those conditions do not imply independent attestation.
The visible suffixes and pause ḥ are given as in B109. No accent,
general marker calculus, external sandhi or analysis of the analytic phrase.
-/

namespace Panini.Whole.TimeWord
open Panini.Batch Panini.Certified
open B084 (Case)
open B109 (Register)
open B110 (DayRelation Reading)
open Adverbs (test gate mem_gate)

inductive Base where
  | idam | kim | sarva | tad | yad | dvi
  deriving DecidableEq, Repr

def Base.host : Base → Adverbs.Host
  | .idam => .named .idam
  | .kim => .named .kim
  | .sarva => .named .sarva
  | .tad => .named .tad
  | .yad => .named .yad
  | .dvi => .named .dvi

inductive Use where
  | space (c : Case)
  | time (c : Case) (d : DayRelation)
  | modal (m : Reading)
  deriving DecidableEq, Repr

structure Request where
  base : Base
  register : Register
  use : Use
  deriving DecidableEq, Repr

inductive Ending where
  | tasil | tral | atSuffix | ha | da | rhil | dhuna | danim | thaal | thamu | thaa
  deriving DecidableEq, Repr

def Ending.tail : Ending → Adverbs.Tail
  | .tasil => .known .tasil
  | .tral => .known .tral
  | .atSuffix => .known .atSuffix
  | .ha => .known .ha
  | .da => .known .da
  | .rhil => .known .rhil
  | .dhuna => .known .dhuna
  | .danim => .known .danim
  | .thaal => .thaal
  | .thamu => .known .thamu
  | .thaa => .thaa

private theorem in_scope (e : Ending) : Adverbs.inSection e.tail :=
  (Adverbs.scope_iff _).mp (by cases e <;> rfl)

private theorem inventory (p : Base) : Adverbs.inherited p.host ↔ p ≠ .dvi := by
  rw [← Adverbs.allowed_iff]
  cases p <;> decide

private theorem domain (p : Base) (e : Ending) :
    Adverbs.inheritedGate (p.host,e.tail) = true ↔ p ≠ .dvi := by
  rw [Adverbs.exactBaseScope.iff_spec]
  exact (and_iff_right (in_scope e)).trans (inventory p)

/- Independent criteria on the final choice. They are indexed by the
   affix the two passes propose, never by the number of a rule. -/
def Spatial (p : Base) (r : Register) (c : Case) : Ending → Prop
  | .tasil => c = .abl
  | .tral => c = .loc ∧ p ≠ .idam
  | .atSuffix => c = .loc ∧ p = .kim
  | .ha => c = .loc ∧ (p = .idam ∨ (p = .kim ∧ r = .vedic))
  | _ => False

def Temporal (p : Base) (r : Register) (c : Case) (d : DayRelation) : Ending → Prop
  | .da => c = .loc ∧ (p ≠ .idam ∨ r = .vedic)
  | .rhil => c = .loc ∧
      (p = .idam ∨ (p = .tad ∧ r = .vedic) ∨ d = .outsideToday)
  | .dhuna => c = .loc ∧ p = .idam
  | .danim => c = .loc ∧ (p = .idam ∨ p = .tad)
  | _ => False

def Modal (p : Base) (r : Register) (m : Reading) : Ending → Prop
  | .thaal => m = .manner ∧ p ≠ .idam ∧ p ≠ .kim
  | .thamu => m = .manner ∧ (p = .idam ∨ p = .kim)
  | .thaa => p = .kim ∧ r = .vedic ∧ (m = .cause ∨ m = .manner)
  | _ => False

def License (i : Request) (e : Ending) : Prop :=
  i.base ≠ .dvi ∧ match i.use with
    | .space c => Spatial i.base i.register c e
    | .time c d => Temporal i.base i.register c d e
    | .modal m => Modal i.base i.register m e

def Admissible (i : Request) : Prop :=
  i.base ≠ .dvi ∧ match i.use with
    | .space c => c = .abl ∨ c = .loc
    | .time c _ => c = .loc
    | .modal m => m = .manner ∨ (m = .cause ∧ i.base = .kim ∧ i.register = .vedic)

def spatial (p : Base) (r : Register) (c : Case) (e : Ending) : Bool :=
  let s : Adverbs.Source := ⟨p.host,c,r,.nonTemporal⟩
  let proximal := test (Adverbs.locWords .idam .ordinary) ⟨s,"iha"⟩
  match e with
  | .tasil => test Adverbs.fromAblative ⟨(p.host,c),.tasil⟩
  | .tral => test Adverbs.fromLocative ⟨(p.host,c),.tral⟩ && !proximal
  | .atSuffix => test (Adverbs.locWords .kim .ordinary) ⟨s,"kva"⟩
  | .ha => proximal || test (Adverbs.locWords .kim .vedic) ⟨s,"kuha"⟩
  | _ => false

private theorem spatial_iff (p : Base) (r : Register) (c : Case) (e : Ending)
    (hp : p ≠ .dvi) : spatial p r c e = true ↔ Spatial p r c e := by
  cases e <;> simp [spatial, Spatial, Adverbs.exactAblative.iff_spec,
    Adverbs.exactLocative.iff_spec, Adverbs.exactIdamHa.iff_spec,
    Adverbs.exactKimAt.iff_spec, Adverbs.exactVedicHa.iff_spec,
    Adverbs.ablativeLicense, Adverbs.locativeLicense, Adverbs.proximal,
    Adverbs.question, Adverbs.vedicQuestion, inventory, hp, ← Bool.not_eq_true]
  all_goals cases p <;> simp [Base.host, and_comm]

def span : DayRelation → Adverbs.Span
  | .today => .otherTime
  | .outsideToday => .outsideToday

def hasDa (s : Adverbs.Source) : Bool := !(Adverbs.initialDa s).isEmpty

private theorem da_iff (p : Base) (r : Register) (c : Case) (d : DayRelation)
    (hp : p ≠ .dvi) :
    hasDa ⟨p.host,c,r,span d⟩ = true ↔ c = .loc ∧ p ≠ .idam := by
  let s : Adverbs.Source := ⟨p.host,c,r,span d⟩
  have forms (w : String) : w ∈ Adverbs.initialDa s ↔
        Adverbs.timeLocative s ∧ Adverbs.daReading p.host w :=
    (Adverbs.test_iff _ ⟨s,w⟩).symm.trans (Adverbs.exactTemporalDa.iff_spec _)
  have occurs : hasDa s = true ↔ ∃ w, w ∈ Adverbs.initialDa s := by
    unfold hasDa
    cases Adverbs.initialDa s <;> simp
  rw [occurs]
  simp only [forms, ← exists_and_left]
  have ht : Adverbs.timeLocative s ↔ c = .loc := by
    cases d <;> simp [s, span, Adverbs.timeLocative]
  rw [ht]
  cases p <;> simp_all [Base.host, Adverbs.daReading, exists_or]

def temporal (p : Base) (r : Register) (c : Case) (d : DayRelation) (e : Ending) : Bool :=
  let s : Adverbs.Source := ⟨p.host,c,r,span d⟩
  match e with
  | .da => hasDa s || test Adverbs.vedicTime ⟨s,.da,"idā"⟩
  | .rhil => test (Adverbs.proximalChannel .rhil) ⟨s,.rhil,"etarhi"⟩ ||
      test Adverbs.vedicTime ⟨s,.rhil,"tarhi"⟩ ||
      test Adverbs.nonToday ⟨s,some .rhil⟩
  | .dhuna => test (Adverbs.proximalChannel .dhuna) ⟨s,.dhuna,"adhunā"⟩
  | .danim => test (Adverbs.proximalChannel .danim) ⟨s,.danim,"idānīm"⟩ ||
      test Adverbs.distalTime ⟨s,.danim,"tadānīm"⟩
  | _ => false

private theorem temporal_iff (p : Base) (r : Register) (c : Case) (d : DayRelation)
    (e : Ending) (hp : p ≠ .dvi) :
    temporal p r c d e = true ↔ Temporal p r c d e := by
  have ht : Adverbs.timeLocative ⟨p.host,c,r,span d⟩ ↔ c = .loc := by
    cases d <;> simp [span, Adverbs.timeLocative]
  have hd : span d = .outsideToday ↔ d = .outsideToday := by cases d <;> decide
  cases e <;> simp [temporal, Temporal, da_iff p r c d hp,
    Adverbs.exactVedicTime.iff_spec, Adverbs.exactIdamRhil.iff_spec,
    Adverbs.exactAdhuna.iff_spec, Adverbs.exactIdamDanim.iff_spec,
    Adverbs.exactTadTime.iff_spec, Adverbs.exactNonToday.iff_spec,
    Adverbs.vedicAlternatives, Adverbs.thisTime, Adverbs.thenReading,
    Adverbs.outsideReading, ht, hd, inventory, hp]
  all_goals cases p <;> simp [Base.host, ← and_or_left, and_assoc]
  exact fun h _ => h

def layer : Register → B110.Register
  | .ordinary => .ordinary
  | .vedic => .vedic

def modal (p : Base) (r : Register) (m : Reading) (e : Ending) : Bool :=
  let s : Adverbs.Mode := ⟨p.host,m,layer r⟩
  let special := test (Adverbs.modeForms .idam .thamu) ⟨s,.thamu,"ittham"⟩ ||
    test (Adverbs.modeForms .kim .thamu) ⟨s,.thamu,"katham"⟩
  match e with
  | .thaal => test Adverbs.manner ⟨s,.thaal⟩ && !special
  | .thamu => special
  | .thaa => test (Adverbs.modeForms .kim .thaa) ⟨s,.thaa,"kathā"⟩
  | _ => false

private theorem modal_iff (p : Base) (r : Register) (m : Reading) (e : Ending)
    (hp : p ≠ .dvi) : modal p r m e = true ↔ Modal p r m e := by
  have hr : layer r = .vedic ↔ r = .vedic := by cases r <;> decide
  cases e <;> simp [modal, Modal, Adverbs.exactManner.iff_spec,
    Adverbs.exactIttham.iff_spec, Adverbs.exactKatham.iff_spec,
    Adverbs.exactVedicKatha.iff_spec, Adverbs.pureManner,
    Adverbs.mannerException, Adverbs.vedicMode, inventory, hp, hr, ← Bool.not_eq_true]
  all_goals cases p <;> simp [Base.host]

def offer (i : Request) (e : Ending) : Bool :=
  Adverbs.inheritedGate (i.base.host,e.tail) && match i.use with
    | .space c => spatial i.base i.register c e
    | .time c d => temporal i.base i.register c d e
    | .modal m => modal i.base i.register m e

theorem offer_iff (i : Request) (e : Ending) : offer i e = true ↔ License i e := by
  rw [offer, Bool.and_eq_true, domain, License]
  refine and_congr_right fun h => ?_
  cases i.use with
  | space c => exact spatial_iff _ _ _ _ h
  | time c d => exact temporal_iff _ _ _ _ _ h
  | modal m => exact modal_iff _ _ _ _ h

/-! The suffix pass. Each inventory has distinct members. In particular
    a second license for rhil cannot create a second copy of rhil. -/

def menu (i : Request) : List Ending :=
  match i.use with
  | .space _ => [.tasil,.atSuffix,.tral,.ha]
  | .time .. => if i.base = .sarva then [.da,.rhil] else [.rhil,.dhuna,.danim,.da]
  | .modal _ => [.thaal,.thamu,.thaa]

def choices (i : Request) : List Ending := (menu i).filter (offer i)

theorem distinct (i : Request) : (choices i).Nodup := by
  apply List.Nodup.sublist List.filter_sublist
  unfold menu
  cases i.use with
  | space _ | modal _ => simp
  | time _ _ => by_cases h : i.base = .sarva <;> simp [h]

private theorem listed (i : Request) (e : Ending) (h : License i e) : e ∈ menu i := by
  rcases i with ⟨p,r,u⟩
  cases u with
  | space c => cases e <;> simp [License, Spatial, menu] at *
  | modal m => cases e <;> simp [License, Modal, menu] at *
  | time c d =>
    by_cases hp : p = .sarva
    · subst p
      cases e <;> simp [License, Temporal, menu] at *
    · cases e <;> simp [License, Temporal, menu, hp] at *

theorem selection (i : Request) (e : Ending) : e ∈ choices i ↔ License i e := by
  rw [choices, List.mem_filter, offer_iff]
  exact ⟨And.right, fun h => ⟨listed i e h,h⟩⟩

theorem eligibility (i : Request) : Admissible i ↔ ∃ e, License i e := by
  rcases i with ⟨p,r,u⟩
  cases u with
  | space c =>
    constructor
    · rintro ⟨hp,h|h⟩
      · exact ⟨.tasil,hp,h⟩
      · by_cases hi : p = .idam
        · exact ⟨.ha,hp,h,Or.inl hi⟩
        · exact ⟨.tral,hp,h,hi⟩
    · rintro ⟨e,hp,h⟩
      refine ⟨hp,?_⟩
      cases e <;> simp [Spatial] at h
      · exact Or.inl h
      all_goals exact Or.inr h.1
  | time c d =>
    constructor
    · rintro ⟨hp,h⟩
      by_cases hi : p = .idam
      · exact ⟨.rhil,hp,h,Or.inl hi⟩
      · exact ⟨.da,hp,h,Or.inl hi⟩
    · rintro ⟨e,hp,h⟩
      refine ⟨hp,?_⟩
      cases e <;> simp [Temporal] at h <;> exact h.1
  | modal m =>
    constructor
    · rintro ⟨hp,h|⟨hc,hk,hr⟩⟩
      · by_cases hi : p = .idam ∨ p = .kim
        · exact ⟨.thamu,hp,h,hi⟩
        · exact ⟨.thaal,hp,h,not_or.mp hi⟩
      · exact ⟨.thaa,hp,hk,hr,Or.inl hc⟩
    · rintro ⟨e,hp,h⟩
      refine ⟨hp,?_⟩
      cases e <;> simp [Modal] at h
      · exact Or.inl h.1
      · exact Or.inl h.1
      · rcases h with ⟨hk,hr,hc|hm⟩
        · exact Or.inr ⟨hc,hk,hr⟩
        · exact Or.inl hm

abbrev Slot := Base × Ending

def selectPass : Pass Request Unit Slot where
  accepts := Admissible
  allows i _ x := x.1 = i.base ∧ License i x.2
  run i := (choices i).map fun e => ((),i.base,e)
  checked := by
    rintro i ⟨⟩ ⟨p,e⟩
    simp only [List.mem_map, Prod.mk.injEq, selection]
    constructor
    · rintro ⟨_,h,_,hp,rfl⟩
      exact ⟨hp.symm,h⟩
    · rintro ⟨rfl,h⟩
      exact ⟨e,h,trivial,rfl,rfl⟩
  progress := by
    intro i
    rw [eligibility]
    exact ⟨fun ⟨e,h⟩ => ⟨(),(i.base,e),rfl,h⟩, fun ⟨_,x,_,h⟩ => ⟨x.2,h⟩⟩

/-! Stem competition. An available special instruction replaces the
    ordinary one. The dhunā formation is fixed and has highest priority. -/

def prefer (specific regular : List String) : List String :=
  if specific.isEmpty then regular else specific

private theorem prefer_iff (a b : List String) (s : String) :
    s ∈ prefer a b ↔ s ∈ a ∨ (¬(∃ t, t ∈ a) ∧ s ∈ b) := by
  cases a <;> simp [prefer]

def proximalStems (e : Ending) : List String :=
  let x := (Base.idam.host,e.tail)
  if e = .dhuna then ["a"] else
    prefer (Adverbs.specialStem x) (Adverbs.defaultStem .idam "i" x)

def Idam : Ending → String
  | .dhuna => "a"
  | .rhil => "eta"
  | .thamu | .thaal | .thaa => "it"
  | _ => "i"

theorem idam_iff (e : Ending) (s : String) : s ∈ proximalStems e ↔ s = Idam e := by
  let x := (Base.idam.host,e.tail)
  have deflt : s ∈ Adverbs.defaultStem .idam "i" x ↔ s = "i" := by
    rw [← Adverbs.test_iff _ ⟨x,s⟩, Adverbs.exactIdamDefault.iff_spec]
    simp [x, Base.host, in_scope]
  have excl (t : String) : t ∈ Adverbs.specialStem x ↔ Adverbs.specialReading ⟨x,t⟩ :=
    (Adverbs.test_iff _ ⟨x,t⟩).symm.trans (Adverbs.exactIdamSpecial.iff_spec _)
  change s ∈ (if e = .dhuna then ["a"] else
    prefer (Adverbs.specialStem x) (Adverbs.defaultStem .idam "i" x)) ↔ _
  split
  · subst e
    simp [Idam]
  · rw [prefer_iff, deflt]
    simp only [excl, Adverbs.specialReading]
    unfold x
    cases e <;> first | contradiction | simp [Base.host, Ending.tail, Idam]

def universalStems (e : Ending) : List String :=
  prefer (Adverbs.sarvaOptions (Base.sarva.host,e.tail)) ["sarva"]

def Sarva (e : Ending) (s : String) : Prop :=
  s = "sarva" ∨ ((e = .da ∨ e = .danim) ∧ s = "sa")

theorem sarva_iff (e : Ending) (s : String) : s ∈ universalStems e ↔ Sarva e s := by
  let x := (Base.sarva.host,e.tail)
  have option (t : String) : t ∈ Adverbs.sarvaOptions x ↔ Adverbs.sarvaReading ⟨x,t⟩ :=
    (Adverbs.test_iff _ ⟨x,t⟩).symm.trans (Adverbs.exactSarvaOption.iff_spec _)
  change s ∈ prefer (Adverbs.sarvaOptions x) ["sarva"] ↔ _
  simp only [prefer_iff, option, Adverbs.sarvaReading]
  unfold x
  cases e <;> simp [Base.host, Ending.tail, Sarva]

/-! The following boundary needs only the first phoneme and technical
    identity. No input can declare a chosen affix to be a vibhakti. -/

def Ending.onset : Ending → Sound
  | .tasil | .tral => .t
  | .ha => .h
  | .atSuffix => .a
  | .da | .danim => .d
  | .dhuna => .dh
  | .rhil => .r
  | .thaal | .thamu | .thaa => .th

open PronounChanges (Boundary MemberQuery)

def right (e : Ending) : Boundary :=
  { kind := if test Adverbs.designate ⟨e.tail,.vibhakti⟩ then
      (if e = .atSuffix then .atAffix else .otherVibhakti) else .suffix
    sounds := [e.onset] }

theorem designated (e : Ending) : (right e).kind =
    if e = .atSuffix then .atAffix else .otherVibhakti := by
  have h := (Adverbs.exactVibhakti.iff_spec ⟨e.tail,.vibhakti⟩).mpr ⟨in_scope e,rfl⟩
  simp [right,h]

def question (e : Ending) (s : String) : MemberQuery :=
  ⟨[],⟨"kim",.principal,['k','i'],'m'⟩,right e,s.toList⟩

def questions (e : Ending) : List String :=
  gate (PronounChanges.kimRule "ka" (question e "ka")) ["ka"] ++
  gate (PronounChanges.kimRule "ku" (question e "ku")) ["ku"] ++
  gate (PronounChanges.kimRule "kva" (question e "kva")) ["kva"]

def Kim : Ending → String
  | .atSuffix => "kva"
  | .tasil | .tral | .ha => "ku"
  | _ => "ka"

-- connects: Panini.Certified.Adverbs | Panini.Certified.PronounChanges | kim_iff | The actual 5.3.1 designation, technical at and pronounced onset determine which of the whole-member substitutions survives.
theorem kim_iff (e : Ending) (s : String) : s ∈ questions e ↔ s = Kim e := by
  have onset : (right e).sounds = [e.onset] := rfl
  simp only [questions, List.mem_append, mem_gate, List.mem_singleton,
    PronounChanges.exactKa.iff_spec, PronounChanges.exactKu.iff_spec,
    PronounChanges.exactKva.iff_spec, PronounChanges.kaSpec, PronounChanges.kuSpec,
    PronounChanges.kvaSpec, PronounChanges.Kim, PronounChanges.Result,
    PronounChanges.StartsTH, question, designated, onset]
  cases e <;> simp [Ending.onset, PronounChanges.Vibhakti, Kim]

/-! Final d becomes a in the two short members. The old and the
    new a meet inside the word, where 6.1.97 retains one short a. -/

def contact : Sandhi.Context :=
  { w := ⟨Sandhi.basic .a,Sandhi.basic .a,true,[Sandhi.basic .a]⟩ }

def merge (w : List Char) : String :=
  match w.reverse with
  | 'a' :: 'a' :: xs =>
    if Sandhi.internal contact then String.mk (xs.reverse ++ ['a']) else String.mk w
  | _ => String.mk w

theorem merged (xs : List Char) : merge (xs ++ ['a','a']) = String.mk (xs ++ ['a']) := by
  have h := (Sandhi.exactInternal.iff_spec contact).mpr ⟨rfl,rfl,rfl,Or.inl rfl,rfl⟩
  simp [merge, h]

def dental (x : Char) (e : Ending) : MemberQuery :=
  ⟨[],⟨String.mk [x,'a','d'],.principal,[x,'a'],'d'⟩,right e,[x,'a','a']⟩

def relatives (x : Char) (e : Ending) : List String :=
  let q := dental x e
  gate (PronounChanges.generalA q) [merge q.result]

-- connects: Panini.Certified.PronounChanges | Panini.Certified.Sandhi | dental_iff | The effective vibhakti changes the final segment of tad and yad and the resulting two internal short vowels contract.
theorem dental_iff (x : Char) (hx : x = 't' ∨ x = 'y') (e : Ending) (s : String) :
    s ∈ relatives x e ↔ s = String.mk [x,'a'] := by
  have hv : PronounChanges.Vibhakti (right e).kind := by
    rw [designated]
    split <;> simp [PronounChanges.Vibhakti]
  have series : PronounChanges.InSeries (dental x e).member.lexeme := by
    rcases hx with rfl|rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  have ht := (PronounChanges.exactGeneralA.iff_spec (dental x e)).mpr ⟨hv,rfl,series,rfl⟩
  have hj : merge (dental x e).result = String.mk [x,'a'] := merged [x]
  simp [relatives, mem_gate, ht, hj]

def stems : Base → Ending → List String
  | .idam,e => proximalStems e
  | .kim,e => questions e
  | .sarva,e => universalStems e
  | .tad,e => relatives 't' e
  | .yad,e => relatives 'y' e
  | .dvi,_ => []

def Allomorph : Base → Ending → String → Prop
  | .idam,e,s => s = Idam e
  | .kim,e,s => s = Kim e
  | .sarva,e,s => Sarva e s
  | .tad,_,s => s = "ta"
  | .yad,_,s => s = "ya"
  | .dvi,_,_ => False

theorem stems_iff (p : Base) (e : Ending) (s : String) :
    s ∈ stems p e ↔ Allomorph p e s := by
  cases p with
  | idam => exact idam_iff e s
  | kim => exact kim_iff e s
  | sarva => exact sarva_iff e s
  | tad => exact dental_iff 't' (Or.inl rfl) e s
  | yad => exact dental_iff 'y' (Or.inr rfl) e s
  | dvi => simp [stems, Allomorph]

def Ending.visible (e : Ending) : String :=
  match e.tail with
  | .known a => String.join a.sounds
  | .thaal | .thaa => "thā"
  | _ => ""

def join (e : Ending) (s : String) : String :=
  if e = .atSuffix then merge (s.toList ++ e.visible.toList) else s ++ e.visible

def finishPass : Pass Slot String String where
  accepts x := x.1 ≠ .dvi
  allows x s w := Allomorph x.1 x.2 s ∧ w = join x.2 s
  run x := (stems x.1 x.2).map fun s => (s,join x.2 s)
  checked := by
    rintro ⟨p,e⟩ s w
    simp only [List.mem_map, Prod.mk.injEq, stems_iff]
    constructor
    · rintro ⟨_,h,rfl,rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨s,h,rfl,rfl⟩
  progress := by
    rintro ⟨p,e⟩
    cases p <;> simp [Allomorph, Sarva]

theorem feeds : selectPass.Feeds finishPass := by
  rintro i _ ⟨p,e⟩ ⟨hp,h⟩
  change p ≠ .dvi
  change p = i.base at hp
  exact hp ▸ h.1

def grammar := selectPass.chain finishPass feeds

/-! Independent spellings. In the at branch the final a of kva and the
    visible a of at have one exponent. No other branch loses a letter. -/

def spelling : Ending → String → String
  | .tasil,s => s ++ "taḥ"
  | .tral,s => s ++ "tra"
  | .atSuffix,_ => "kva"
  | .ha,s => s ++ "ha"
  | .da,s => s ++ "dā"
  | .rhil,s => s ++ "rhi"
  | .dhuna,s => s ++ "dhunā"
  | .danim,s => s ++ "dānīm"
  | .thaal,s | .thaa,s => s ++ "thā"
  | .thamu,s => s ++ "tham"

private theorem at_question (i : Request) (h : License i .atSuffix) : i.base = .kim := by
  rcases i with ⟨p,r,u⟩
  cases u <;> simp [License, Spatial, Temporal, Modal] at h
  exact h.2.2

theorem surface (i : Request) (e : Ending) (s : String)
    (h : License i e) (k : Allomorph i.base e s) :
    join e s = spelling e s := by
  cases e <;> try rfl
  rw [at_question i h] at k
  change s = "kva" at k
  subst s
  exact merged ['k','v']

def Derives (i : Request) (e : Ending) (s w : String) : Prop :=
  License i e ∧ Allomorph i.base e s ∧ w = spelling e s

-- connects: Panini.Certified.Adverbs | Panini.Certified.PronounChanges | trace_iff | Resolve place, time and manner on a common inventory and check the allomorph and isolated word for every retained affix.
theorem trace_iff (i : Request) (p : Base) (e : Ending) (s w : String) :
    (((),(p,e),s),w) ∈ grammar.run i ↔ p = i.base ∧ Derives i e s w := by
  rw [grammar.checked]
  change ((p = i.base ∧ License i e) ∧ Allomorph p e s ∧ w = join e s) ↔ _
  constructor
  · rintro ⟨⟨rfl,h⟩,k,rfl⟩
    exact ⟨rfl,h,k,surface i e s h k⟩
  · rintro ⟨rfl,h,k,rfl⟩
    exact ⟨⟨rfl,h⟩,k,(surface i e s h k).symm⟩

-- connects: Panini.Certified.Adverbs | Panini.Certified.Sandhi | complete | The licensed suffix and its stem suffice to recover the exact word, including internal contraction on the tad, yad and kva paths.
theorem complete (i : Request) (w : String) :
    w ∈ grammar.outputs i ↔ ∃ e s, Derives i e s w := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨⟨⟩,⟨p,e⟩,s⟩,h⟩
    exact ⟨e,s,((trace_iff i p e s w).mp ((grammar.checked _ _ _).mpr h)).2⟩
  · rintro ⟨e,s,h⟩
    exact ⟨((),(i.base,e),s),(grammar.checked _ _ _).mp
      ((trace_iff i i.base e s w).mpr ⟨rfl,h⟩)⟩

theorem continues (i : Request) (e : Ending) (h : License i e) :
    ∃ s w, (((),(i.base,e),s),w) ∈ grammar.run i :=
  Pass.continues selectPass finishPass feeds
    ((selectPass.checked i () (i.base,e)).mpr ⟨rfl,h⟩)

theorem progress (i : Request) : grammar.outputs i ≠ [] ↔ Admissible i := by
  rw [Pass.outputs, ne_eq, List.map_eq_nil_iff]
  exact (grammar.productive i).symm

/- Two total passes with no recursive feedback. Filtering cannot increase
   the sum of the numbers of realizations of the candidate suffixes. -/
private theorem filter_bound {α β : Type} (f : α → List β) (b : α → Bool)
    (xs : List α) : ((xs.filter b).flatMap f).length ≤ (xs.flatMap f).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    cases h : b a <;> simp [h] at ih ⊢ <;> omega

def realized (p : Base) (e : Ending) := finishPass.outputs (p,e)

theorem bound (i : Request) : (grammar.outputs i).length ≤ 4 := by
  rw [grammar, Pass.outputs_chain]
  have projection : selectPass.outputs i = (choices i).map (fun e => (i.base,e)) := by
    simp [selectPass, Pass.outputs, Function.comp_def]
  rw [projection, List.flatMap_map]
  refine Nat.le_trans (filter_bound (realized i.base) (offer i) (menu i)) ?_
  rcases i with ⟨p,r,u⟩
  cases p <;> cases u <;> simp [menu] <;> decide

theorem sharp : (grammar.outputs ⟨.idam,.vedic,.time .loc .today⟩).length = 4 := by
  decide

/- The two rhil grants on Vedic tad outside today coalesce. On ordinary
   tad only the non-today grant can add this alternative. -/
theorem overlap (d : DayRelation) :
    grammar.outputs ⟨.tad,.vedic,.time .loc d⟩ = ["tarhi","tadānīm","tadā"] := by
  cases d <;> decide

example : grammar.outputs ⟨.tad,.ordinary,.time .loc .today⟩ = ["tadānīm","tadā"] ∧
    grammar.outputs ⟨.tad,.ordinary,.time .loc .outsideToday⟩ =
      ["tarhi","tadānīm","tadā"] := by decide

example : grammar.outputs ⟨.idam,.ordinary,.space .loc⟩ = ["iha"] ∧
    grammar.outputs ⟨.idam,.ordinary,.time .loc .today⟩ = ["etarhi","adhunā","idānīm"] ∧
    grammar.outputs ⟨.idam,.ordinary,.modal .manner⟩ = ["ittham"] := by decide

example : grammar.outputs ⟨.kim,.ordinary,.space .abl⟩ = ["kutaḥ"] ∧
    grammar.outputs ⟨.kim,.ordinary,.space .loc⟩ = ["kva","kutra"] ∧
    grammar.outputs ⟨.kim,.vedic,.space .loc⟩ = ["kva","kutra","kuha"] ∧
    grammar.outputs ⟨.kim,.ordinary,.time .loc .outsideToday⟩ = ["karhi","kadā"] := by
  decide

example : grammar.outputs ⟨.kim,.vedic,.modal .manner⟩ = ["katham","kathā"] ∧
    grammar.outputs ⟨.kim,.vedic,.modal .cause⟩ = ["kathā"] ∧
    grammar.outputs ⟨.kim,.ordinary,.modal .cause⟩ = [] ∧
    grammar.outputs ⟨.idam,.vedic,.modal .cause⟩ = [] := by decide

example : grammar.outputs ⟨.sarva,.ordinary,.time .loc .today⟩ = ["sarvadā","sadā"] ∧
    grammar.outputs ⟨.sarva,.ordinary,.space .loc⟩ = ["sarvatra"] ∧
    grammar.outputs ⟨.yad,.ordinary,.modal .manner⟩ = ["yathā"] := by decide

example : grammar.outputs ⟨.kim,.vedic,.time .abl .outsideToday⟩ = [] ∧
    grammar.outputs ⟨.dvi,.vedic,.time .loc .outsideToday⟩ = [] ∧
    grammar.outputs ⟨.dvi,.ordinary,.space .abl⟩ = [] := by decide

end Panini.Whole.TimeWord
