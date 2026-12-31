import Panini.Whole.GerundStem
import Panini.Certified.Sibilants
import Panini.Certified.Consonants
import Panini.Certified.ConsonantChoice

/-!
# Final n at a vowel or sibilant onset

An analysed external junction, V n | (s or ś or nothing) V. The caller
delivers two current padas at 8.3.30, with their adjacent vowels isolated.
The front and tail are opaque and are copied exactly. The vowels retain
quantity. This model fixes the reading of 8.3.32 requiring a pada on the
right. The right-hand dhuṭ is internal to that word. Left-hand tuk, in
contrast, gives a new word-final stop eligible to license ch. Only after
that change can a savarṇa pair license loss of c. Neither augment feeds
back to an earlier ru or jaś instruction.

We take the four forms of the Bālamanoramā at 8.3.31. No optional
doubling, extra aspiration under cayo dvitīyāḥ, ṇatva, independent lexical
overrides, accents, pluta, or editing at other sites. A rejected input
lies outside this interface. No general claim of grammaticality is made.

Kāśikā and Bālamanoramā on the three augments and their attachment
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.30.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.31.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.32.htm
Kāśikā on place, devoicing and savarṇa loss, Nyāsa on word-final jhay
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.40.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.63.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.65.htm
-/

namespace Panini.Whole.JoinNasal

open Batch.B126 (Phone Form)
open Certified
open Sibilants (lit Ac Short)

structure Site where
  front : Form
  before : Phone
  last : Sound
  onset : Option Sound
  vowel : Phone
  tail : Form
  close : Bool := true
  endPada : Bool := true
  startPada : Bool := true

def Frame (s : Site) :=
  s.close = true ∧ s.endPada = true ∧ s.startPada = true ∧ s.last = .n ∧
  Ac (.plain s.before) ∧ Ac (.plain s.vowel)

def Domain (s : Site) :=
  Frame s ∧ (s.onset = none ∨ s.onset = some .s ∨ s.onset = some .«ś»)

def gate (s : Site) :=
  s.close && s.endPada && s.startPada && s.last == .n &&
  Sibilants.ac (.plain s.before) && Sibilants.ac (.plain s.vowel)

theorem gate_iff (s : Site) : gate s = true ↔ Frame s := by
  simp [gate,Frame,Sibilants.ac_iff,and_assoc]

/-- Six possible splits between the two nuclei, before assimilation. -/
inductive Joint where
  | n | nn | ns | ndhs | nSh | ntSh
  deriving DecidableEq

def Joint.split : Joint → List Sound × List Sound
  | .n => ([.n],[])
  | .nn => ([.n],[.n])
  | .ns => ([.n],[.s])
  | .ndhs => ([.n],[.dh,.s])
  | .nSh => ([.n],[.«ś»])
  | .ntSh => ([.n,.t],[.«ś»])

def query (s : Site) (j : Joint) : Sibilants.Contact :=
  { x := lit s.last
    y := (s.onset.map lit).getD (.plain s.vowel)
    before := s.front.map Sibilants.Letter.plain ++ [.plain s.before]
    after := if s.onset.isSome then some (.plain s.vowel) else s.tail.head?.map .plain
    connected := s.close
    endPada := s.endPada
    startPada := s.startPada
    out := ⟨j.split.1.map lit, j.split.2.map lit ++
      (if s.onset.isSome then [] else [.plain s.vowel])⟩ }

def offer (s : Site) : List Joint :=
  if gate s then
    if s.onset = some .s then
      [Joint.ns,.ndhs].filter fun j => Sibilants.dhut .n (query s j)
    else if s.onset = some .«ś» then
      [Joint.nSh,.ntSh].filter fun j => Sibilants.tuk (query s j)
    else if s.onset = none then
      if Sibilants.nasalCopy (query s .nn) then [.nn] else [.n]
    else []
  else []

def Licensed (s : Site) (j : Joint) :=
  Frame s ∧
    ((s.onset = some .s ∧ (j = .ns ∨ j = .ndhs)) ∨
     (s.onset = some .«ś» ∧ (j = .nSh ∨ j = .ntSh)) ∨
     (s.onset = none ∧ ((Short (.plain s.before) ∧ j = .nn) ∨
                       (¬ Short (.plain s.before) ∧ j = .n))))

private theorem dental (s : Site) (a : Frame s) (b : s.onset = some .s) :
    Sibilants.dhut .n (query s .ns) = true ∧
    Sibilants.dhut .n (query s .ndhs) = true := by
  obtain ⟨p,q,r,x,_⟩ := a
  simp [Sibilants.exactN.iff_spec,Sibilants.NSpec,Sibilants.InitialS,
    Sibilants.Same,Sibilants.Output,Sibilants.OnRight,query,Joint.split,p,q,r,x,b]

private theorem palatal (s : Site) (a : Frame s) (b : s.onset = some .«ś») :
    Sibilants.tuk (query s .nSh) = true ∧
    Sibilants.tuk (query s .ntSh) = true := by
  obtain ⟨p,q,_,x,_⟩ := a
  simp [Sibilants.exactT.iff_spec,Sibilants.TukSpec,
    Sibilants.Same,Sibilants.Output,Sibilants.OnLeft,query,Joint.split,p,q,x,b]

private theorem copy_iff (s : Site) (a : Frame s) (b : s.onset = none) :
    Sibilants.nasalCopy (query s .nn) = true ↔ Short (.plain s.before) := by
  obtain ⟨p,q,r,x,_,v⟩ := a
  simp [Sibilants.exactCopy.iff_spec,Sibilants.CopySpec,Sibilants.ShortBefore,
    Sibilants.OnRight,query,Joint.split,p,q,r,x,b,v]

theorem offer_iff (s : Site) (j : Joint) : j ∈ offer s ↔ Licensed s j := by
  by_cases a : Frame s
  · by_cases d : s.onset = some .s
    · obtain ⟨m,n⟩ := dental s a d
      simp [offer,gate_iff,a,d,m,n,Licensed]
    by_cases h : s.onset = some .«ś»
    · obtain ⟨m,n⟩ := palatal s a h
      simp [offer,gate_iff,a,h,m,n,Licensed]
    by_cases v : s.onset = none
    · by_cases l : Short (.plain s.before) <;>
        simp [offer,gate_iff,a,v,copy_iff s a v,l,Licensed]
    · simp [offer,gate_iff,a,d,h,v,Licensed]
  · simp [offer,gate_iff,a,Licensed]

structure Mid where
  left : Form
  cluster : Joint
  vowel : Phone
  tail : Form

def stage (s : Site) (j : Joint) : Mid :=
  ⟨s.front ++ [s.before],j,s.vowel,s.tail⟩

def augment : Pass Site Joint Mid where
  accepts := Domain
  allows s j m := Licensed s j ∧ m = stage s j
  run s := (offer s).map fun j => (j,stage s j)
  checked := by
    intro s j m
    simp only [List.mem_map,Prod.mk.injEq,offer_iff]
    constructor
    · rintro ⟨_,h,rfl,rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨_,h,rfl,rfl⟩
  progress := by
    intro s
    constructor
    · rintro ⟨a,v|d|h⟩
      · by_cases b : Short (.plain s.before)
        · exact ⟨.nn,_,⟨a,.inr (.inr ⟨v,.inl ⟨b,rfl⟩⟩)⟩,rfl⟩
        · exact ⟨.n,_,⟨a,.inr (.inr ⟨v,.inr ⟨b,rfl⟩⟩)⟩,rfl⟩
      · exact ⟨.ns,_,⟨a,.inl ⟨d,.inl rfl⟩⟩,rfl⟩
      · exact ⟨.nSh,_,⟨a,.inr (.inl ⟨h,.inl rfl⟩)⟩,rfl⟩
    · rintro ⟨_,_,⟨a,h⟩,_⟩
      refine ⟨a,?_⟩
      rcases h with ⟨d,_⟩|⟨p,_⟩|⟨v,_⟩
      · exact .inr (.inl d)
      · exact .inr (.inr p)
      · exact .inl v

/-! The second pass sees the actual two sides of the consonant interval.
The candidate for the dental stop depends on its place operation. The
nasal is then immediately to the left of the resulting consonant. -/

def pal (joint : Consonants.Join) (x next alt : Sound) :=
  if Consonants.runPal ⟨x,next,false,joint,false,alt⟩ then alt else x

def hard (last : Bool) (x next alt : Sound) :=
  if ConsonantChoice.hardContact {x,right := [next],padaEnd := last,out := alt}
  then alt else x

def release (nasal insert next : Sound) : List (List Sound) :=
  if Consonants.loss Consonants.jharPair ⟨nasal,insert,next,true,[nasal,next]⟩
  then [[nasal,insert,next],[nasal,next]] else [[nasal,insert,next]]

def ch (v : Phone) (insert next z : Sound) :=
  Consonants.chRun ⟨insert,next,true,true,some v.radical,false,z⟩

def clusters (v : Phone) (j : Joint) : List (List Sound) :=
  match j.split with
  | ([x],[insert,next]) => [[x,hard false insert next .t,next]]
  | ([x,insert],[next]) =>
    let place := pal (.pada .other) insert next .c
    let nasal := pal .internal x place .«ñ»
    let stop := hard true place next .c
    ([next,Sound.ch].filter (ch v stop next)).flatMap (release nasal stop)
  | ([x],[next]) => [[pal (.pada .other) x next .«ñ»,next]]
  | (l,r) => [l ++ r]

private theorem ch_iff (v : Phone) (a : Ac (.plain v)) (z : Sound) :
    ch v .c .«ś» z = true ↔ z = .«ś» ∨ z = .ch := by
  have hv : Consonants.Vowel (some v.radical) := by
    simpa [Consonants.Vowel,Sibilants.Ac,Sibilants.Among,Sibilants.base,
      Sibilants.vowels] using a
  have hc : ∃ z, Consonants.Fourth .c z := ⟨.jh,by simp [Consonants.Fourth]⟩
  simp [ch,Consonants.exactCha.iff_spec,Consonants.chSpec,
    Consonants.ShaEnvironment,hc,hv]

private theorem loss_forms :
    release .«ñ» .c .«ś» = [[.«ñ»,.c,.«ś»]] ∧
    release .«ñ» .c .ch = [[.«ñ»,.c,.ch],[.«ñ»,.ch]] := by
  simp [release,Consonants.exactJhar.iff_spec,Consonants.LossSpec,
    Consonants.JharPair,Consonants.Jhar,Consonants.Fourth,
    Consonants.Consonant,Consonants.Vowel]

/-- An independent target inventory for each intermediate, retaining
a distinction between no augment and a later loss of its reflex. -/
def Heard : Joint → List Sound → Prop
  | .n, z => z = [.n]
  | .nn, z => z = [.n,.n]
  | .ns, z => z = [.n,.s]
  | .ndhs, z => z = [.n,.t,.s]
  | .nSh, z => z = [.«ñ»,.«ś»]
  | .ntSh, z => z = [.«ñ»,.c,.«ś»] ∨ z = [.«ñ»,.c,.ch] ∨ z = [.«ñ»,.ch]

private theorem changes :
    pal (.pada .other) .n .n .«ñ» = .n ∧
    pal (.pada .other) .n .s .«ñ» = .n ∧
    pal (.pada .other) .n .«ś» .«ñ» = .«ñ» ∧
    pal (.pada .other) .t .«ś» .c = .c ∧
    pal .internal .n .c .«ñ» = .«ñ» ∧
    hard false .dh .s .t = .t ∧ hard true .c .«ś» .c = .c := by
  simp [pal,hard,Consonants.exactPalatal.iff_spec,Consonants.palSpec,
    Consonants.matchesRow,Consonants.veto44,List.zip,ConsonantChoice.exactHard.iff_spec,
    ConsonantChoice.HardContactSpec,ConsonantChoice.Car]

-- connects: Panini.Certified.ConsonantChoice | Panini.Certified.Consonants | cluster_iff | Read split augments, harden dh or the new c, then offer ch and c loss on the changed contacts.
theorem cluster_iff (v : Phone) (a : Ac (.plain v)) (j : Joint) (z : List Sound) :
    z ∈ clusters v j ↔ Heard j z := by
  obtain ⟨p,q,r,t,u,d,e⟩ := changes
  obtain ⟨g,h⟩ := loss_forms
  have choices : [Sound.«ś»,.ch].filter (ch v .c .«ś») = [.«ś»,.ch] := by
    simp [ch_iff v a]
  cases j <;> simp [clusters,Joint.split,p,q,r,t,u,d,e,choices,g,h,Heard]

def write (m : Mid) (z : List Sound) : Form :=
  m.left ++ z.map Phone.p ++ m.vowel :: m.tail

def finish : Pass Mid (List Sound) Form where
  accepts m := Ac (.plain m.vowel)
  allows m z o := Ac (.plain m.vowel) ∧ Heard m.cluster z ∧ o = write m z
  run m := if Sibilants.ac (.plain m.vowel) then
      (clusters m.vowel m.cluster).map fun z => (z,write m z)
    else []
  checked := by
    intro m z o
    by_cases a : Ac (.plain m.vowel)
    · simp only [Sibilants.ac_iff,a,if_true,true_and,List.mem_map,Prod.mk.injEq,cluster_iff _ a]
      constructor
      · rintro ⟨_,h,rfl,rfl⟩
        exact ⟨h,rfl⟩
      · rintro ⟨h,rfl⟩
        exact ⟨_,h,rfl,rfl⟩
    · simp [Sibilants.ac_iff,a]
  progress := by
    intro m
    constructor
    · intro a
      have e : ∃ z, Heard m.cluster z := by
        cases m.cluster <;> simp [Heard]
      obtain ⟨z,h⟩ := e
      exact ⟨z,_,a,h,rfl⟩
    · rintro ⟨_,_,a,_⟩
      exact a

theorem feeds : augment.Feeds finish := by
  rintro s j _ ⟨h,rfl⟩
  exact h.1.2.2.2.2.2

def joined := augment.chain finish feeds

theorem continues (s : Site) (j : Joint) (h : Licensed s j) :
    ∃ z o, ((j,stage s j,z),o) ∈ joined.run s :=
  augment.continues finish feeds ((augment.checked ..).mpr ⟨h,rfl⟩)

def span (s : Site) (z : List Sound) : Form :=
  s.front ++ [s.before] ++ z.map Phone.p ++ s.vowel :: s.tail

theorem trace_iff (s : Site) (j : Joint) (m : Mid) (z : List Sound) (o : Form) :
    ((j,m,z),o) ∈ joined.run s ↔
    Licensed s j ∧ m = stage s j ∧ Heard j z ∧ o = span s z := by
  rw [joined.checked]
  change (Licensed s j ∧ m = stage s j) ∧
    (Ac (.plain m.vowel) ∧ Heard m.cluster z ∧ o = write m z) ↔ _
  constructor
  · rintro ⟨⟨h,rfl⟩,_,k,e⟩
    exact ⟨h,rfl,k,e⟩
  · rintro ⟨h,rfl,k,e⟩
    exact ⟨⟨h,rfl⟩,h.1.2.2.2.2.2,k,e⟩

/-- Output test stated directly on the input vowels, onset and complete
phone list. It needs no knowledge of the trace or of the rule tests. -/
def Surface (s : Site) (o : Form) :=
  Frame s ∧
   ((s.onset = some .s ∧ (o = span s [.n,.s] ∨ o = span s [.n,.t,.s])) ∨
    (s.onset = some .«ś» ∧
      (o = span s [.«ñ»,.«ś»] ∨ o = span s [.«ñ»,.c,.«ś»] ∨
       o = span s [.«ñ»,.c,.ch] ∨ o = span s [.«ñ»,.ch])) ∨
    (s.onset = none ∧
      ((Short (.plain s.before) ∧ o = span s [.n,.n]) ∨
       (¬ Short (.plain s.before) ∧ o = span s [.n]))))

-- connects: Panini.Certified.Sibilants | Panini.Certified.Consonants | complete | Attachment of tuk on the left feeds two place changes, ch and savarṇa loss. Right-hand nasal copying has no such continuation.
-- connects: Panini.Certified.Sibilants | Panini.Certified.ConsonantChoice | complete | Right-hand dhuṭ creates dh before s and only its hardened t survives beside the plain alternative.
theorem complete (s : Site) (o : Form) :
    o ∈ joined.outputs s ↔ Surface s o := by
  have trace (j : Joint) (z : List Sound) (l : Licensed s j)
      (h : Heard j z) (e : o = span s z) : o ∈ joined.outputs s :=
    List.mem_map.mpr ⟨((j,stage s j,z),o),(trace_iff ..).mpr ⟨l,rfl,h,e⟩,rfl⟩
  constructor
  · intro h
    obtain ⟨⟨⟨j,m,z⟩,o⟩,t,rfl⟩ := List.mem_map.mp h
    obtain ⟨⟨a,b⟩,_,k,rfl⟩ := (trace_iff ..).mp t
    refine ⟨a,?_⟩
    rcases b with ⟨d,rfl|rfl⟩|⟨p,rfl|rfl⟩|⟨v,⟨q,rfl⟩|⟨q,rfl⟩⟩
    · exact .inl ⟨d,.inl (congrArg (span s) k)⟩
    · exact .inl ⟨d,.inr (congrArg (span s) k)⟩
    · exact .inr (.inl ⟨p,.inl (congrArg (span s) k)⟩)
    · refine .inr (.inl ⟨p,.inr ?_⟩)
      rcases k with h|h|h
      · exact .inl (congrArg (span s) h)
      · exact .inr (.inl (congrArg (span s) h))
      · exact .inr (.inr (congrArg (span s) h))
    · exact .inr (.inr ⟨v,.inl ⟨q,congrArg (span s) k⟩⟩)
    · exact .inr (.inr ⟨v,.inr ⟨q,congrArg (span s) k⟩⟩)
  · rintro ⟨a,⟨d,h|h⟩|⟨p,h|h|h|h⟩|⟨v,⟨q,h⟩|⟨q,h⟩⟩⟩
    · exact trace .ns _ ⟨a,.inl ⟨d,.inl rfl⟩⟩ rfl h
    · exact trace .ndhs _ ⟨a,.inl ⟨d,.inr rfl⟩⟩ rfl h
    · exact trace .nSh _ ⟨a,.inr (.inl ⟨p,.inl rfl⟩)⟩ rfl h
    · exact trace .ntSh _ ⟨a,.inr (.inl ⟨p,.inr rfl⟩)⟩ (.inl rfl) h
    · exact trace .ntSh _ ⟨a,.inr (.inl ⟨p,.inr rfl⟩)⟩ (.inr (.inl rfl)) h
    · exact trace .ntSh _ ⟨a,.inr (.inl ⟨p,.inr rfl⟩)⟩ (.inr (.inr rfl)) h
    · exact trace .nn _ ⟨a,.inr (.inr ⟨v,.inl ⟨q,rfl⟩⟩)⟩ rfl h
    · exact trace .n _ ⟨a,.inr (.inr ⟨v,.inr ⟨q,rfl⟩⟩)⟩ rfl h

def witness (s : Site) :=
  if s.onset = some .s then span s [.n,.t,.s]
  else if s.onset = some .«ś» then span s [.«ñ»,.ch]
  else if Sibilants.short (.plain s.before) then span s [.n,.n] else span s [.n]

theorem progress (s : Site) (a : Domain s) : witness s ∈ joined.outputs s := by
  rw [complete,Surface]
  obtain ⟨h,v|d|p⟩ := a
  · by_cases k : Short (.plain s.before) <;> simp [witness,h,v,Sibilants.short_iff,k]
  · simp [witness,h,d]
  · simp [witness,h,p]

/-- Two finite passes. The first offers at most two splits. Only n+t | ś
can give three second-pass continuations, paired with one plain n | ś. -/
theorem bounded (s : Site) : (joined.run s).length ≤ 4 := by
  suffices (joined.outputs s).length ≤ 4 by simpa [Pass.outputs] using this
  rw [joined,Pass.outputs_chain]
  have fst : augment.outputs s = (offer s).map (stage s) := by
    simp [Pass.outputs,augment,List.map_map,Function.comp_def]
  rw [fst,List.flatMap_map]
  by_cases a : Frame s
  · have v := a.2.2.2.2.2
    have len (j : Joint) : (finish.outputs (stage s j)).length =
        (clusters s.vowel j).length := by
      simp [Pass.outputs,finish,stage,Sibilants.ac_iff,v]
    by_cases d : s.onset = some .s
    · obtain ⟨m,n⟩ := dental s a d
      have b : offer s = [.ns,.ndhs] := by simp [offer,gate_iff,a,d,m,n]
      simp [b,Function.comp_def,len,clusters,Joint.split]
    by_cases h : s.onset = some .«ś»
    · obtain ⟨m,n⟩ := palatal s a h
      have b : offer s = [.nSh,.ntSh] := by simp [offer,gate_iff,a,h,m,n]
      obtain ⟨_,_,_,t,u,_,e⟩ := changes
      have choices : [Sound.«ś»,.ch].filter (ch s.vowel .c .«ś») = [.«ś»,.ch] := by
        simp [ch_iff _ v]
      simp [b,Function.comp_def,len,clusters,Joint.split,t,u,e,choices,
        loss_forms.1,loss_forms.2]
    by_cases w : s.onset = none
    · by_cases l : Short (.plain s.before) <;>
        simp [offer,gate_iff,a,w,copy_iff s a w,l,Function.comp_def,len,clusters,Joint.split]
    · simp [offer,gate_iff,a,d,h,w]
  · simp [offer,gate_iff,a]

def words (s : Site) := (joined.outputs s).map GerundStem.write

/-- A short ñch span still requires the longer augmented intermediate.
No bare ś preceded by ñ can come from loss on that same route. -/
theorem deletion_history (s : Site) (j : Joint) (m : Mid) (o : Form) :
    (((j,m,[Sound.«ñ»,.ch]),o) ∈ joined.run s ↔
      Frame s ∧ s.onset = some .«ś» ∧ j = .ntSh ∧
        m = stage s .ntSh ∧ o = span s [.«ñ»,.ch]) ∧
    ((Joint.ntSh,m,[Sound.«ñ»,.«ś»]),o) ∉ joined.run s := by
  cases j <;> simp [trace_iff,Heard,Licensed,and_assoc]

def saye : Site :=
  { front := [.p .bh,.p .a,.p .v], before := .aa, last := .n, onset := some .s,
    vowel := .aa, tail := [.p .y,.p .e] }

def shete : Site :=
  { saye with onset := some .«ś», vowel := .p .e, tail := [.p .t,.p .e] }

def aste : Site :=
  { saye with onset := none, tail := [.p .s,.p .t,.p .e] }

def kurvan : Site :=
  { aste with front := [.p .k,.p .u,.p .r,.p .v], before := .p .a }

theorem examples :
    words saye = ["bhavānsāye","bhavāntsāye"] ∧
    words shete = ["bhavāñśete","bhavāñcśete","bhavāñcchete","bhavāñchete"] ∧
    words kurvan = ["kurvannāste"] ∧ words aste = ["bhavānāste"] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    words {saye with startPada := false} = [] ∧
    words {shete with endPada := false} = [] ∧
    words {shete with close := false} = [] ∧
    words {kurvan with last := .m} = [] ∧
    words {kurvan with startPada := false} = [] ∧
    words {saye with onset := some .«ṣ»} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.JoinNasal
