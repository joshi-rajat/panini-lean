import Panini.Certified.Bases
import Panini.Certified.Designations
import Panini.Certified.ConsonantChoice
import Panini.Certified.VowelStrength
import Panini.Certified.Sandhi

/-!
# Which designation reaches the next operation?

Compare B013 on ūrṇā + yus, yañ, matup, vini and masculine pati,
Certified.Designations on bhavadīya, and B014 on the two Vedic stems.
At one left boundary take a non-sarvanāmasthāna svādi affix, with
its operative initial and independently identified markers. We study
the sit exception to yaci where there is no separate competing matvartha
grant on that marked affix. Unmarked yaci and matvartha can overlap.
The independent partition below is for this domain alone. We leave
vārttikas and later overrides outside the ordinary designation. Test
the immediate jaś instruction on dental t before later changes. As in
B014, the two Vedic comparisons use a prepared tail and a compressed
account of voicing and -as. The special reading authorizes a form,
without assigning two names together at one site.

At a different locus, follow the Kāśikā and Nyāsa readings recorded in
Certified.Bases and Certified.VowelStrength for pati. Compare the
instrumental singular of the simple masculine with a final member of
a compound. Read off the final member only, before any effects across
the compound boundary, retroflexion or accent. Connections between
words are supplied syntactic analyses.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.20.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.109.htm
-/

namespace Panini.Whole.DesignationOrder
open Certified Batch
open Designations (Proposal Naming Active StrictException OneLaw)
open B014 (Status)

inductive Cell where
  | ordinary | marked | initial | possessive | both
  deriving DecidableEq

def label : Status → List String
  | .pada => ["pada"]
  | .bha => ["bha"]

private def locus : Designations.Site := ⟨0,0,0⟩
def marked : Proposal := ⟨14016,locus,[1],label .pada⟩
def general : Proposal := ⟨14017,locus,[0,1,2,3,4],label .pada⟩
def initial : Proposal := ⟨14018,locus,[1,2,4],label .bha⟩
def possessive : Proposal := ⟨14019,locus,[3,4],label .bha⟩

def query (c : Cell) (t : Status) : Naming :=
  ⟨locus,c.toCtorIdx,[marked,general,initial,possessive],label t⟩

private def preferred : Cell → Proposal
  | .ordinary => general
  | .marked => marked
  | .initial | .both => initial
  | .possessive => possessive

private def result : Cell → Status
  | .ordinary | .marked => .pada
  | _ => .bha

/-- Establish the proper exceptions directly, including the priority
of 16 over 18 despite its earlier number. No comparison is required
between 18 and 19, whose effects agree. -/
private theorem priority (c : Cell) :
    OneLaw (query c (result c)) := by
  have mi : StrictException marked initial := by
    rw [StrictException, ← Designations.contained_iff, ← Designations.room_iff]
    decide
  have ig : StrictException initial general := by
    rw [StrictException, ← Designations.contained_iff, ← Designations.room_iff]
    decide
  have pg : StrictException possessive general := by
    rw [StrictException, ← Designations.contained_iff, ← Designations.room_iff]
    decide
  refine ⟨preferred c, ?_, ?_, ?_⟩
  · rw [← Designations.pool_iff]
    cases c <;> decide
  · cases c <;> rfl
  · intro r h ne
    left
    rw [← Designations.pool_iff] at h
    cases c
    · change r ∈ [general] at h
      simp only [List.mem_singleton] at h
      exact (ne (by rw [h]; rfl)).elim
    · change r ∈ [marked,general,initial] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · exact (ne rfl).elim
      · exact (ne rfl).elim
      · exact mi
    · change r ∈ [general,initial] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact ig
      · exact (ne rfl).elim
    · change r ∈ [general,possessive] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact pg
      · exact (ne rfl).elim
    · change r ∈ [general,initial,possessive] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · exact ig
      · exact (ne rfl).elim
      · exact (ne rfl).elim

private theorem resolved (c : Cell) (t : Status) :
    Designations.single (query c t) = true ↔ t = result c := by
  have win := (Designations.exactSingle.iff_spec _).mpr (priority c)
  constructor
  · intro h
    rw [Designations.single, List.contains_iff_mem] at h win
    have eq := Designations.uniqueName (query c t) (label t) (label (result c)) h win
    cases t <;> cases e : result c <;> simp [e,label] at eq ⊢
  · rintro rfl
    exact win

def Onset (a : Bases.Suffix) := a.onset = .y ∨ a.onset ∉ decode .h 14

def Mat (xs : List Sound) (a : Bases.Suffix) :=
  (a.sense = .has ∨ a.sense = .locatedIn) ∧
  ((∃ ys, xs = ys ++ [.t]) ∨ (∃ ys, xs = ys ++ [.s]))

def Domain (xs : List Sound) (a : Bases.Suffix) :=
  Bases.normal a ∧ (.s ∈ a.markers → Onset a ∧ ¬ Mat xs a)

/-- The local test for 18 already screens out sit. Restore its underlying
onset domain at that overlap so the comparison actually sees the rival. -/
def partition (xs : List Sound) (a : Bases.Suffix) : Option Cell :=
  if !Bases.classify Bases.svadi ⟨xs,some a,.pada⟩ then none
  else if Bases.classify Bases.sit ⟨xs,some a,.pada⟩ then some .marked
  else
    let m := Bases.classify Bases.mat ⟨xs,some a,.bha⟩
    if Bases.classify Bases.bha ⟨xs,some a,.bha⟩ then
      some (if m then .both else .initial)
    else some (if m then .possessive else .ordinary)

def Profile (xs : List Sound) (a : Bases.Suffix) (c : Cell) :=
  (c.toCtorIdx ∈ marked.cells ↔ .s ∈ a.markers) ∧
  (c.toCtorIdx ∈ general.cells ↔ Bases.normal a) ∧
  (c.toCtorIdx ∈ initial.cells ↔ Onset a) ∧
  (c.toCtorIdx ∈ possessive.cells ↔ Mat xs a)

theorem profile_iff (xs : List Sound) (a : Bases.Suffix) (c : Cell) (h : Domain xs a) :
    partition xs a = some c ↔ Profile xs a c := by
  have norm := h.1
  have sv : Bases.classify Bases.svadi ⟨xs,some a,.pada⟩ = true := by
    rw [Bases.exactSvadi.iff_spec]
    exact ⟨a,rfl,norm,rfl⟩
  have s : Bases.classify Bases.sit ⟨xs,some a,.pada⟩ = true ↔ .s ∈ a.markers := by
    rw [Bases.exactSit.iff_spec]
    simp [Bases.sitSpec]
  have y : Bases.classify Bases.bha ⟨xs,some a,.bha⟩ = true ↔
      .s ∉ a.markers ∧ Onset a := by
    rw [Bases.exactBha.iff_spec]
    simp [Bases.bhaSpec,norm,Onset]
  have m : Bases.classify Bases.mat ⟨xs,some a,.bha⟩ = true ↔ Mat xs a := by
    rw [Bases.exactMat.iff_spec]
    simp [Bases.matSpec,Mat]
  simp only [partition,sv,Bool.not_true,Bool.false_eq_true,if_false,s,y,m]
  by_cases hs : Sound.s ∈ a.markers
  · obtain ⟨hy,hm⟩ := h.2 hs
    cases c <;> simp [Profile,marked,general,initial,possessive,norm,y,m,hs,hy,hm,Cell.toCtorIdx]
  · by_cases hy : Onset a <;> by_cases hm : Mat xs a <;> cases c <;>
      simp [Profile,marked,general,initial,possessive,norm,y,m,hs,hy,hm,Cell.toCtorIdx]

def choose (xs : List Sound) (a : Bases.Suffix) (t : Status) : Bool :=
  (partition xs a).any fun c => Designations.single (query c t)

def IsBha (xs : List Sound) (a : Bases.Suffix) :=
  .s ∉ a.markers ∧ (Onset a ∨ Mat xs a)

-- connects: Panini.Certified.Bases | Panini.Certified.Designations | choice_iff | Reconstruct all four competing domains and prove the unique name for every covered boundary.
theorem choice_iff (xs : List Sound) (a : Bases.Suffix) (t : Status) (h : Domain xs a) :
    choose xs a t = true ↔ (t = .bha ↔ IsBha xs a) := by
  have someCell : ∃ c, partition xs a = some c := by
    have sv := (Bases.exactSvadi.iff_spec ⟨xs,some a,.pada⟩).mpr ⟨a,rfl,h.1,rfl⟩
    simp [partition,sv]
    split <;> try simp
    split <;> try simp
  obtain ⟨c,hc⟩ := someCell
  have hp := (profile_iff xs a c h).mp hc
  simp only [choose,hc,Option.any_some,resolved,IsBha,← hp.1,← hp.2.2.1,← hp.2.2.2]
  cases c <;> cases t <;> decide

/-- The current t is retained exactly where the internal boundary
lacks pada status in this fragment. -/
def dental (front : List Sound) (a : Bases.Suffix) (out : Sound) : Bool :=
  let xs := front ++ [.t]
  ConsonantChoice.finalVoiced
    {x := .t, right := [a.onset], padaEnd := choose xs a .pada, out} ||
  (choose xs a .bha && out == .t)

-- connects: Panini.Certified.Designations | Panini.Certified.ConsonantChoice | dental_iff | The winning name controls the jaś proposal on final dental t.
theorem dental_iff (front : List Sound) (a : Bases.Suffix) (out : Sound)
    (h : Domain (front ++ [.t]) a) :
    dental front a out = true ↔
      let stays := .s ∉ a.markers ∧ (Onset a ∨ a.sense = .has ∨ a.sense = .locatedIn)
      (¬stays ∧ out = .d) ∨ (stays ∧ out = .t) := by
  simp [dental,ConsonantChoice.exactFinalVoiced.iff_spec,ConsonantChoice.FinalVoicedSpec,
    ConsonantChoice.Voice,choice_iff _ _ _ h,IsBha,Mat]

private def chas : Bases.Suffix :=
  {family := .afterSupThroughKap "chas", onset := .i, markers := [.s]}

private def matup : Bases.Suffix :=
  {family := .afterSupThroughKap "matup", onset := .m, markers := [.p], sense := .has}

private def yan : Bases.Suffix :=
  {family := .afterSupThroughKap "yañ", onset := .y, markers := [.«ñ»]}

/-- Bhavat and vidyut contrast on the same final. Compare the two
y-initial suffixes at the ūrṇā boundary in B013. -/
example :
    dental [.bh,.a,.v,.a] chas .d = true ∧
    dental [.bh,.a,.v,.a] chas .t = false ∧
    dental [.v,.i,.d,.y,.u] matup .t = true ∧
    dental [.v,.i,.d,.y,.u] matup .d = false ∧
    choose [.u,.r,.«ṇ»,.a]
      {family := .afterSupThroughKap "yus", onset := .y, markers := [.s], sense := .has}
      .pada = true ∧
    choose [.u,.r,.«ṇ»,.a] yan .bha = true := by decide

/-! ## Can the two checkpoints use one ordinary name? -/

def host : B014.Sample → List Sound
  | .ayasMaya => [.a,.y,.a,.s]
  | .rcVat => [.«ṛ»,.c]

def following : B014.Sample → Bases.Suffix
  | .ayasMaya =>
    {family := .afterSupThroughKap "mayaṭ", onset := .m, markers := [.«ṭ»]}
  | .rcVat => matup

def origin : B014.Sample → Designations.Analysis
  | .ayasMaya => .ayasMayat
  | .rcVat => .rcMatup

/-- At the first checkpoint only c can change. Keeping the ordinary
name there makes no difference for -as. Test the *result* of the
second checkpoint for exceptional authority if the name changes. -/
def reading (s : B014.Sample) (vedic : Bool) (early late : Status) (stem : String) : Bool :=
  choose (host s) (following s) early && stem == B014.spell s early late &&
    (early == late || Designations.sanction ⟨vedic,origin s,stem,[]⟩)

def Ordinary : B014.Sample → String
  | .ayasMaya => "ayomaya"
  | .rcVat => "ṛgvat"

def Cited : B014.Sample → String
  | .ayasMaya => "ayasmaya"
  | .rcVat => "ṛkvat"

/-- The ordinary comparison remains available when checking for
additional authorization in chandas. This does not predict which
reading occurs in a given text. -/
-- connects: Panini.Certified.Bases | Panini.Certified.Designations | reading_iff | Compute the regular left boundary, then test whether a changed late effect is sanctioned for that formation.
theorem reading_iff (s : B014.Sample) (vedic : Bool) (early late : Status) (stem : String) :
    reading s vedic early late stem = true ↔
    early = .pada ∧ ((late = .pada ∧ stem = Ordinary s) ∨
      (late = .bha ∧ vedic = true ∧ stem = Cited s)) := by
  have h : Domain (host s) (following s) := by
    cases s <;> simp [Domain,host,following,Bases.normal,matup]
  have neg : ¬IsBha (host s) (following s) := by
    cases s <;> simp [IsBha,host,following,Onset,Mat,matup,← List.getLast?_eq_some_iff] <;>
      decide
  simp only [reading,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,choice_iff _ _ _ h,
    Designations.exactSanction.iff_spec,neg,iff_false]
  cases s <;> cases early <;> cases late <;>
    simp [Designations.Sanctioned,origin,Ordinary,Cited,B014.spell,B014.palatalStep,
      B014.voicedContext,B014.FinalPart.spelling,and_comm]

example :
    reading .rcVat true .pada .bha "ṛkvat" = true ∧
    reading .rcVat true .bha .bha "ṛkvat" = false ∧
    reading .rcVat false .pada .bha "ṛkvat" = false ∧
    reading .ayasMaya true .pada .bha "ayasmaya" = true ∧
    reading .ayasMaya false .pada .pada "ayomaya" = true := by decide

/-! ## From a connected genitive to the sound of the instrumental -/

structure Link where
  head : Nat
  dependent : Nat
  slot : B018.Sup

structure Pati where
  token : Nat
  prior : List String := []
  vedic : Bool := false
  links : List Link := []

def linked (p : Pati) : List B018.Sup :=
  (p.links.filter fun l => l.head == p.token && l.dependent != p.token).map Link.slot

def Genitive (p : Pati) :=
  ∃ l ∈ p.links, l.head = p.token ∧ l.dependent ≠ p.token ∧
    ∃ n, l.slot = B018.selectSup 5 n

private theorem linked_iff (p : Pati) :
    (∃ n, B018.selectSup 5 n ∈ linked p) ↔ Genitive p := by
  simp only [linked,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  constructor
  · rintro ⟨n,l,⟨hl,hh,hd⟩,hs⟩
    exact ⟨l,hl,hh,hd,n,hs⟩
  · rintro ⟨l,hl,hh,hd,n,hs⟩
    exact ⟨n,l,⟨hl,hh,hd⟩,hs⟩

def stem (p : Pati) (s : Bases.Step) : Bases.Stem :=
  {key := "pati", prior := p.prior, next := .sup (B018.selectSup 2 .eka),
   vedic := p.vedic, dependents := linked p, propose := s}

def vedicChoice (p : Pati) (g : Bool) : Bool :=
  Bases.submit Bases.vedicPati [.grantGhi,.leaveGhi]
    (stem p (if g then .grantGhi else .leaveGhi))

/-- A simple form with an active option must follow one of its
licensed branches. Without that option, the bar itself stands. -/
def ghi (p : Pati) (g : Bool) : Bool :=
  if Bases.patiRestriction (stem p .grantGhi) then g
  else if Bases.patiRestriction (stem p .barGhi) then
    if vedicChoice p true then vedicChoice p g else !g
  else false

def MayGrant (p : Pati) :=
  p.prior ≠ [] ∨ (p.vedic = true ∧ Genitive p)

theorem ghi_iff (p : Pati) (g : Bool) :
    ghi p g = true ↔ if g then MayGrant p else p.prior = [] := by
  have residual (s : Bases.Step) : Bases.residual (stem p s) := by
    simp [Bases.residual,stem,← (Bases.endings "pati").2]
    decide
  have option (b : Bool) :
      vedicChoice p b = true ↔ p.prior = [] ∧ p.vedic = true ∧ Genitive p := by
    rw [vedicChoice,Bases.exactVedicPati.iff_spec,Bases.vedicSpec]
    simp only [residual,true_and]
    cases b <;> simp [stem,linked_iff]
  have grant : Bases.patiRestriction (stem p .grantGhi) = true ↔ p.prior ≠ [] := by
    rw [Bases.exactPati.iff_spec,Bases.patiSpec]
    simp only [residual,true_and]
    simp [stem]
  have bar : Bases.patiRestriction (stem p .barGhi) = true ↔ p.prior = [] := by
    rw [Bases.exactPati.iff_spec,Bases.patiSpec]
    simp only [residual,true_and]
    simp [stem]
  by_cases h : p.prior = [] <;> cases g <;>
    simp [ghi,grant,bar,h,option,MayGrant,← Bool.not_eq_true]
  by_cases hg : Genitive p <;> cases hv : p.vedic <;> simp [hg,hv]

def substitution (p : Pati) (g takeNa : Bool) : Bool :=
  VowelStrength.instrumental
    {last := .i, ending := .sg .ta, right := [.a], vedic := p.vedic,
     classOfStem := if g then .ghi else .neither,
     proposed := if takeNa then VowelStrength.replace .naLong else VowelStrength.pass} ||
    (!g && !takeNa)

private theorem substitution_iff (p : Pati) (g takeNa : Bool) :
    substitution p g takeNa = true ↔
      if takeNa then g = true else g = false ∨ p.vedic = true := by
  cases g <;> cases takeNa <;>
    simp [substitution,VowelStrength.exactInstrumental.iff_spec,VowelStrength.instrumentalSpec,
      VowelStrength.Ghi,VowelStrength.ShortIU,VowelStrength.Optionally,
      VowelStrength.replace,VowelStrength.pass]

open Sandhi (Letter basic aa)

def joined (takeNa : Bool) (tail : List Letter) : Bool :=
  if takeNa then tail == [basic .i,basic .n,aa]
  else Sandhi.beforeVowel Sandhi.yan ⟨basic .i,aa,true,tail⟩

private theorem joined_iff (takeNa : Bool) (tail : List Letter) :
    joined takeNa tail = true ↔
      tail = if takeNa then [basic .i,basic .n,aa] else [basic .y,aa] := by
  cases takeNa
  · have vowel : Sandhi.Ac aa := Or.inr (Or.inl (by simp [Sandhi.Long]))
    simp [joined,Sandhi.exactGlide.iff_spec,Sandhi.BeforeVowel,vowel,
      Sandhi.MapsTo,Sandhi.yanRows,Letter.base,basic,B126.Phone.radical]
  · simp [joined]

/-- Keep both intermediate decisions available for inversion. -/
def path (p : Pati) (g takeNa : Bool) (tail : List Letter) : Bool :=
  ghi p g && substitution p g takeNa && joined takeNa tail

def onset := [basic .p,basic .a,basic .t]

def instrumental (p : Pati) (word : List Letter) : Bool :=
  word.take 3 == onset && [true,false].any fun g =>
    [true,false].any fun b => path p g b (word.drop 3)

def patina := onset ++ [basic .i,basic .n,aa]
def patya := onset ++ [basic .y,aa]

/-- The two independent Vedic options collapse to just two spellings.
Only a compound or Vedic genitive link can account for the nasal.
The glide in a Vedic compound reflects omission of nā after obligatory ghi. -/
-- connects: Panini.Certified.Bases | Panini.Certified.VowelStrength | instrumental_iff | Compute the simple or compound pati restriction and connected genitive option before the masculine ghi substitution.
-- connects: Panini.Certified.VowelStrength | Panini.Certified.Sandhi | instrumental_iff | Retaining ṭā exposes the vowel junction for yaṇ and replacing it preserves i before n.
theorem instrumental_iff (p : Pati) (word : List Letter) :
    instrumental p word = true ↔
      (word = patina ∧ MayGrant p) ∨ (word = patya ∧ (p.prior = [] ∨ p.vedic = true)) := by
  have parts (xs : List Letter) : word = onset ++ xs ↔
      word.take 3 = onset ∧ word.drop 3 = xs := by
    constructor
    · rintro rfl
      exact ⟨rfl,rfl⟩
    · rintro ⟨h,t⟩
      rw [← h,← t,List.take_append_drop]
  simp [instrumental,path,ghi_iff,substitution_iff,joined_iff,patina,patya,parts,MayGrant]
  by_cases hp : p.prior = [] <;> cases hv : p.vedic <;> by_cases hg : Genitive p <;>
    simp [hp,hv,hg,and_or_left]

/-- Both analyses of the *same* glide exist exactly for a simple
Vedic pati connected to a genitive. -/
theorem glide_ambiguity (p : Pati) :
    (path p true false [basic .y,aa] = true ∧
     path p false false [basic .y,aa] = true) ↔
      p.prior = [] ∧ p.vedic = true ∧ Genitive p := by
  by_cases h : p.prior = [] <;>
    simp [path,ghi_iff,substitution_iff,joined_iff,MayGrant,h,and_assoc,and_left_comm]
  exact fun hv _ => hv

private def linkedPati : Pati :=
  {token := 1, vedic := true, links := [⟨1,2,B018.selectSup 5 .bahu⟩]}

example :
    instrumental {token := 1} patya = true ∧
    instrumental {token := 1} patina = false ∧
    instrumental {token := 1, prior := ["gaṇa"]} patina = true ∧
    instrumental {token := 1, prior := ["gaṇa"]} patya = false ∧
    instrumental linkedPati patina = true ∧
    instrumental linkedPati patya = true ∧
    instrumental {linkedPati with vedic := false} patina = false ∧
    instrumental {linkedPati with token := 3} patina = false ∧
    instrumental {linkedPati with links := [⟨1,1,B018.selectSup 5 .eka⟩]} patina = false ∧
    instrumental {linkedPati with links := [⟨1,2,B018.selectSup 2 .eka⟩]} patina = false ∧
    instrumental linkedPati (onset ++ [basic .i,aa]) = false := by decide

end Panini.Whole.DesignationOrder
