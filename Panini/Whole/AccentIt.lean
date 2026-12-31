import Panini.Certified.PastStems
import Panini.Certified.AugmentChoices
import Panini.Certified.AugmentBans
import Panini.Integration.Nasal
import Panini.Batch.B165
import Panini.Whole.Pass

/-!
# From cli to the grade of an active sigmatic aorist

This window follows the ordinary sic branch at an occupied cli slot.
The input gives the following ending (including person and number), the
unprefixed root as a sequence of consonants around its sole short a,
its teaching accent and any e marker. The coda must be nonempty.
Citation and current host still have the same segments. For kṣaṇ and
śvas only the hurt and breathe entries respectively are intended.

The caller establishes the lexical analysis, the agent use, the
availability and survival of the ordinary sic branch, and absence of
other iṭ overrides. No dictionary validation, competing replacements of
cli, vowel-final hosts, kṛt suffixes, later guṇa, aṭ, īṭ, lopa, sandhi
or surface inflection. The returned pieces are the graded host, the
marker-free augmented or bare sic, and the unchanged ending identity.

Kāśikā on the replacement and the pronunciation-only i in sic,
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.44.htm
The general proposal and the lexical anudātta veto,
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.10.htm
The liquid and vad/vraj exceptions, the consonant-final prohibition,
and the exclusions from the option for light a,
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.2.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.3.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.4.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.5.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.7.htm
-/

namespace Panini.Whole.AccentIt
open Certified
open AugmentBans (Proposal Site)

abbrev Consonant := { phone : Sound // phone ∈ decode .h 14 }

inductive Tone where
  | high | low | falling
  deriving DecidableEq

def Tone.accent : Tone → AugmentBans.Accent
  | .high => .high
  | .low => .low
  | .falling => .falling

structure Root where
  onset : List Consonant
  post : Consonant
  rest : List Consonant := []
  teaching : Tone
  edit : Bool := false

def token (c : Consonant) := Integration.Nasal.iast (.listed c.val)
def Root.left (r : Root) := r.onset.map token
def Root.right (r : Root) := token r.post :: r.rest.map token
def Root.text (r : Root) := String.join (r.left ++ "a" :: r.right)

def Root.key (r : Root) :=
  match r.text with
  | "kṣaṇ" => "kṣaṇ.hurt"
  | "śvas" => "śvas.breathe"
  | t => t

def Root.slp (r : Root) := String.mk
  ((r.onset.map (fun c => Batch.B165.letter c.val)) ++
    'a' :: (r.post :: r.rest).map (fun c => Batch.B165.letter c.val))

def Root.marks (r : Root) : List String := if r.edit then ["e"] else []

structure Input where
  root : Root
  slot : Option PastStems.Marker := some .cli
  next : PastStems.Following := .lung .para .third .sg

def analysis (i : Input) : PastStems.Input :=
  {root := .lex i.root.key, current := i.slot, next := i.next,
   form := .vocalized (i.root.left.map PastStems.Sound.c) .a i.root.right,
   markers := i.root.marks.map PastStems.It.other}

def Domain (i : Input) :=
  i.slot = some .cli ∧ ∃ p n, i.next = .lung .para p n

/-! The sic offered by 3.1.44 is the only occupant admitted to this
boundary. Both tests below address its s. No input flag selects iṭ. -/

def offer (r : Root) : AugmentChoices.Query :=
  {root := r.slp, affix := .sic, onset := 's', out := ['i','s'],
   anga := r.slp.toList, pada := .para, category := .ardha}

def citation (r : Root) : AugmentBans.Citation :=
  ⟨r.left.map AugmentBans.Sound.c, .a, r.right, r.teaching.accent⟩

def veto (r : Root) : AugmentBans.Query :=
  AugmentBans.trial
    {root := .lex r.key, host := r.text, affix := .other "sic",
     suffix := String.mk (AugmentChoices.body (offer r)), citation := some (citation r),
     markers := r.marks}

def residue (r : Root) :=
  if AugmentChoices.defaultRun (offer r) &&
    !AugmentBans.run AugmentBans.low (veto r) then (offer r).out
  else (veto r).x.suffix.toList

def Residue (r : Root) (s : List Char) :=
  (r.teaching = .low ∧ s = ['s']) ∨ (r.teaching ≠ .low ∧ s = ['i','s'])

theorem veto_iff (r : Root) : AugmentBans.Low (veto r) ↔ r.teaching = .low := by
  have bare : AugmentBans.Bare (veto r) := (AugmentBans.bare_iff _).mp rfl
  have single : AugmentBans.Single (citation r) := by
    intro v
    simp [citation, List.mem_map]
  rw [AugmentBans.Low, and_iff_left bare]
  change (∃ c, some (citation r) = some c ∧ AugmentBans.Single c ∧ c.accent = .low) ↔ _
  simp only [Option.some.injEq, exists_eq_left', single, true_and]
  change r.teaching.accent = .low ↔ _
  cases r.teaching <;> decide

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.AugmentBans | residue_iff | The general proposal and the lexical veto determine the actual exponent of the same sic.
theorem residue_iff (r : Root) (s : List Char) : s = residue r ↔ Residue r s := by
  have pos : AugmentChoices.DefaultIt (offer r) := by
    exact ⟨⟨rfl, rfl, by change AugmentChoices.Val 's'; unfold AugmentChoices.Val; decide⟩, rfl⟩
  have ban := (AugmentBans.exactLow.iff_spec (veto r)).trans (veto_iff r)
  unfold residue
  rw [(AugmentChoices.exactDefault.iff_spec _).mpr pos]
  by_cases h : r.teaching = .low
  · rw [ban.mpr h]
    change s = ['s'] ↔ _
    simp [Residue,h]
  · rw [Bool.eq_false_iff.mpr (mt ban.mp h)]
    change s = ['i','s'] ↔ _
    simp [Residue,h]

/-! ## The handoff from morphology to grade -/

structure Edge where
  root : Root
  suffix : List Char
  person : PastStems.Person
  number : PastStems.Number

def Edge.next (e : Edge) := PastStems.Following.lung .para e.person e.number

def forward (r : Root) (w : PastStems.Word) : Option (PastStems.Word × Edge) :=
  match w.slot, w.next with
  | .sic, .lung .para p n => some (w, ⟨r, residue r, p, n⟩)
  | _, _ => none

def start (i : Input) := (PastStems.sic (analysis i)).filterMap (forward i.root)

def Handoff (i : Input) (w : PastStems.Word) (e : Edge) :=
  PastStems.Sic ⟨analysis i,w⟩ ∧ w.next = e.next ∧
    e.root = i.root ∧ Residue i.root e.suffix

theorem start_iff (i : Input) (w : PastStems.Word) (e : Edge) :
    (w,e) ∈ start i ↔ Handoff i w e := by
  have marked (v : PastStems.Word) : v ∈ PastStems.sic (analysis i) ↔
      PastStems.Sic ⟨analysis i,v⟩ :=
    (PastStems.run_iff PastStems.sic ⟨analysis i,v⟩).symm.trans
      (PastStems.exactSic.iff_spec _)
  rw [start, List.mem_filterMap]
  constructor
  · rintro ⟨v,hv,h⟩
    have hs := (marked v).mp hv
    have slot : v.slot = .sic := hs.2.2.2.2.1
    unfold forward at h
    rw [slot] at h
    split at h
    · rename_i p n _ hn
      cases h
      exact ⟨hs,hn,rfl,(residue_iff _ _).mp rfl⟩
    · contradiction
  · rcases e with ⟨r,s,p,n⟩
    rintro ⟨hw,hn,hr,hs⟩
    have slot : w.slot = .sic := hw.2.2.2.2.1
    change w.next = .lung .para p n at hn
    change r = i.root at hr
    have eq : s = residue i.root := (residue_iff _ _).mpr hs
    refine ⟨w,(marked w).mpr hw,?_⟩
    simp only [forward,slot,hn,hr,eq]

theorem handoff_frame {i : Input} {w : PastStems.Word} {e : Edge}
    (h : Handoff i w e) : Domain i ∧ e.next = i.next := by
  have hn : w.next = i.next := h.1.2.2.2.1
  have hn' : e.next = i.next := h.2.1.symm.trans hn
  exact ⟨⟨h.1.1.2,e.person,e.number,hn'.symm⟩,hn'⟩

theorem handoff_witness {i : Input} (d : Domain i) {s : List Char}
    (hs : Residue i.root s) :
    ∃ w e, Handoff i w e ∧ e.root = i.root ∧ e.suffix = s ∧ e.next = i.next := by
  obtain ⟨slot,p,n,hn⟩ := d
  refine ⟨(PastStems.trial (analysis i) .sic).out,⟨i.root,s,p,n⟩,
    ⟨⟨⟨⟨.para,p,n,hn⟩,slot⟩,?_⟩,hn,rfl,hs⟩,rfl,rfl,hn.symm⟩
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def opening : Pass Input PastStems.Word Edge where
  accepts := Domain
  allows := Handoff
  run := start
  checked := start_iff
  progress i := by
    constructor
    · intro d
      obtain ⟨w,e,h,_⟩ := handoff_witness d ((residue_iff _ _).mp rfl)
      exact ⟨w,e,h⟩
    · rintro ⟨w,e,h⟩
      exact (handoff_frame h).1

/-! ## Priority at the resulting suffix

The input to the following selection has actual suffix segments. In
particular the lexical tone is never consulted during grade selection. -/

def site (r : Root) (s : List Char) : Site :=
  {root := .lex r.key, before := r.left.map AugmentBans.Sound.c, peak := .a,
   coda := r.right, marks := r.marks, withIt := s.head? == some 'i'}

def prefer (a b : List Proposal) := if a = [] then b else a

def Wins (a b : Proposal → Prop) (g : Proposal) :=
  a g ∨ ((¬ ∃ z, a z) ∧ b g)

private theorem prefer_iff (a b : List Proposal) (g : Proposal) :
    g ∈ prefer a b ↔ g ∈ a ∨ ((¬ ∃ z, z ∈ a) ∧ g ∈ b) := by
  cases a <;> simp [prefer]

def named (x : Site) :=
  if AugmentBans.selected x then AugmentBans.beforeCluster x else []

def choices (x : Site) :=
  prefer (AugmentBans.restrict x) <|
  prefer (AugmentBans.liquid x) <|
  prefer (named x) <|
  prefer (AugmentBans.light x) <|
  prefer (AugmentBans.blockCoda x) (AugmentBans.beforeCluster x)

/-- The evidence concerns all potential rivals, including those that
would have supplied a different grade. The named part of 7.2.3 alone
can outrank the light-a option. -/
def Licensed (x : Site) : Proposal → Prop :=
  Wins (fun g => AugmentBans.Restricted ⟨x,g⟩) <|
  Wins (fun g => AugmentBans.Liquid ⟨x,g⟩) <|
  Wins (fun g => AugmentBans.Selected x ∧ AugmentBans.BeforeCluster ⟨x,g⟩) <|
  Wins (fun g => AugmentBans.Light ⟨x,g⟩) <|
  Wins (fun g => AugmentBans.BlockCoda ⟨x,g⟩) (fun g => AugmentBans.BeforeCluster ⟨x,g⟩)

private theorem named_iff (x : Site) (g : Proposal) :
    g ∈ named x ↔ AugmentBans.Selected x ∧ g ∈ AugmentBans.beforeCluster x := by
  rw [← AugmentBans.selected_iff]
  cases h : AugmentBans.selected x <;> simp [named,h]

theorem choices_iff (x : Site) (g : Proposal) : g ∈ choices x ↔ Licensed x g := by
  have localCheck (f : Site → List Proposal) (z : Proposal) :
      z ∈ f x ↔ AugmentBans.check f ⟨x,z⟩ = true :=
    (AugmentBans.check_iff f ⟨x,z⟩).symm
  simp only [choices,prefer_iff,named_iff,Licensed,Wins,
    localCheck AugmentBans.restrict, localCheck AugmentBans.liquid,
    localCheck AugmentBans.beforeCluster, localCheck AugmentBans.light,
    localCheck AugmentBans.blockCoda, AugmentBans.exactRestricted.iff_spec,
    AugmentBans.exactLiquid.iff_spec, AugmentBans.exactBeforeCluster.iff_spec,
    AugmentBans.exactLight.iff_spec, AugmentBans.exactBlockCoda.iff_spec]

private theorem keep (a b : List Proposal) (h : b ≠ []) : prefer a b ≠ [] := by
  unfold prefer
  split <;> assumption

theorem has_grade (r : Root) (s : List Char) : choices (site r s) ≠ [] := by
  unfold choices
  apply keep
  apply keep
  apply keep
  apply keep
  apply keep
  have act : AugmentBans.active (site r s) = true := rfl
  have closed : (site r s).coda.isEmpty = false := rfl
  unfold AugmentBans.beforeCluster
  split <;> simp [AugmentBans.outputs,act,closed]

private theorem limited (a b : List Proposal) (h : a.length ≤ 2) (k : b.length ≤ 2) :
    (prefer a b).length ≤ 2 := by
  unfold prefer
  split <;> assumption

private theorem small (x : Site) (test : Bool) (fs : List AugmentBans.Force)
    (h : fs.length ≤ 2) : (AugmentBans.outputs x test fs).length ≤ 2 := by
  cases test <;> simp [AugmentBans.outputs,h]

theorem grade_bound (x : Site) : (choices x).length ≤ 2 := by
  have base : (AugmentBans.beforeCluster x).length ≤ 2 := by
    unfold AugmentBans.beforeCluster
    split <;> apply small <;> decide
  unfold choices
  refine limited _ _ (small _ _ _ (by decide)) ?_
  refine limited _ _ (small _ _ _ (by decide)) ?_
  refine limited _ _ ?_ ?_
  · unfold named
    split
    · exact base
    · decide
  exact limited _ _ (small _ _ _ (by decide)) (limited _ _ (small _ _ _ (by decide)) base)

structure Result where
  stem : List AugmentBans.Sound
  suffix : List Char
  next : PastStems.Following
  deriving DecidableEq

def close (e : Edge) (g : Proposal) : Result := ⟨g.stem,e.suffix,e.next⟩

def grading : Pass Edge Proposal Result where
  accepts _ := True
  allows e g o := Licensed (site e.root e.suffix) g ∧ o = close e g
  run e := (choices (site e.root e.suffix)).map fun g => (g,close e g)
  checked e g o := by
    simp only [List.mem_map,Prod.mk.injEq, choices_iff]
    constructor
    · rintro ⟨_,h,rfl,rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨g,h,rfl,rfl⟩
  progress e := by
    refine iff_of_true trivial ?_
    obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil _ (has_grade e.root e.suffix)
    exact ⟨g,close e g,(choices_iff _ _).mp hg,rfl⟩

def chain := opening.chain grading (fun _ _ _ _ => trivial)
def run (i : Input) := chain.outputs i

/-- Independent of the hidden trace. The lexical condition fixes the
exponent, and the surviving exponent and host license a grade that
must spell the entire proposed stem. -/
def Reading (i : Input) (o : Result) :=
  Domain i ∧ o.next = i.next ∧ Residue i.root o.suffix ∧
    ∃ f, Licensed (site i.root o.suffix) ⟨f,o.stem⟩

-- connects: Panini.Certified.PastStems | Panini.Certified.AugmentBans | run_iff | Carry active sic with its resolved iṭ into competing whole-stem grades while preserving person and number.
theorem run_iff (i : Input) (o : Result) : o ∈ run i ↔ Reading i o := by
  rw [run, Pass.realizes]
  change (∃ t : PastStems.Word × Edge × Proposal,
    Handoff i t.1 t.2.1 ∧ Licensed (site t.2.1.root t.2.1.suffix) t.2.2 ∧
    o = close t.2.1 t.2.2) ↔ _
  constructor
  · rintro ⟨⟨w,e,g⟩,h,hg,rfl⟩
    obtain ⟨d,hn⟩ := handoff_frame h
    refine ⟨d,hn,h.2.2.2,g.force,?_⟩
    change Licensed (site e.root e.suffix) g at hg
    rw [h.2.2.1] at hg
    exact hg
  · rintro ⟨d,hn,hs,f,hg⟩
    obtain ⟨w,e,h,hr,he,hnext⟩ := handoff_witness d hs
    refine ⟨⟨w,e,⟨f,o.stem⟩⟩,h,?_,?_⟩
    · simpa only [hr,he] using hg
    · change o = ⟨o.stem,e.suffix,e.next⟩
      rw [he,hnext,← hn]

theorem progress (i : Input) : Domain i ↔ ∃ o, o ∈ run i := by
  simp only [run,Pass.realizes]
  exact (chain.progress i).trans exists_comm

/-- The two passes are acyclic. The first filter has at most one
surviving input to the second, whose longest choice has two grades. -/
theorem bound (i : Input) : (run i).length ≤ 2 := by
  have h : (opening.outputs i).length ≤ 1 := by
    unfold Pass.outputs
    rw [List.length_map]
    change (start i).length ≤ 1
    refine Nat.le_trans (List.length_filterMap_le _ _) ?_
    unfold PastStems.sic PastStems.emit
    split <;> simp
  rw [run,chain,Pass.outputs_chain]
  cases hem : opening.outputs i with
  | nil => simp
  | cons e es =>
    rw [hem,List.length_cons] at h
    have empty : es = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [empty,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Pass.outputs,List.length_map]
    change ((choices (site e.root e.suffix)).map (fun g => (g, close e g))).length ≤ 2
    rw [List.length_map]
    exact grade_bound _

/-! ## Worked controls at the boundary before later junction -/
private def pac : Root := {onset := [⟨.p,by decide⟩],post := ⟨.c,by decide⟩,teaching := .low}
private def noise : Root :=
  {onset := [⟨.k,by decide⟩],post := ⟨.«ṇ»,by decide⟩,teaching := .high}
private def flow : Root :=
  {onset := [⟨.k,by decide⟩,⟨.«ṣ»,by decide⟩],post := ⟨.r,by decide⟩,teaching := .high}
private def speak : Root :=
  {onset := [⟨.v,by decide⟩],post := ⟨.d,by decide⟩,teaching := .high}
private def expel : Root :=
  {onset := [⟨.v,by decide⟩],post := ⟨.m,by decide⟩,teaching := .high}
private def guardRoot : Root :=
  {onset := [⟨.r,by decide⟩],post := ⟨.k,by decide⟩,rest := [⟨.«ṣ»,by decide⟩],teaching := .high}

example : run {root := pac} =
    [⟨[.c "p",.v .longA,.c "c"],['s'],.lung .para .third .sg⟩] := by decide

example : run {root := noise,next := .lung .para .first .du} =
    [⟨[.c "k",.v .a,.c "ṇ"],['i','s'],.lung .para .first .du⟩,
     ⟨[.c "k",.v .longA,.c "ṇ"],['i','s'],.lung .para .first .du⟩] := by decide

example : run {root := flow} =
    [⟨[.c "k",.c "ṣ",.v .longA,.c "r"],['i','s'],.lung .para .third .sg⟩] ∧
    run {root := speak} =
    [⟨[.c "v",.v .longA,.c "d"],['i','s'],.lung .para .third .sg⟩] := by decide

example : run {root := expel} =
    [⟨[.c "v",.v .a,.c "m"],['i','s'],.lung .para .third .sg⟩] ∧
    run {root := guardRoot} =
    [⟨[.c "r",.v .a,.c "k",.c "ṣ"],['i','s'],.lung .para .third .sg⟩] := by decide

example : ⟨[.c "p",.v .longA,.c "c"],['i','s'],.lung .para .third .sg⟩ ∉ run {root := pac} ∧
    ⟨[.c "v",.v .a,.c "d"],['i','s'],.lung .para .third .sg⟩ ∉ run {root := speak} ∧
    run {root := noise, next := .lung .middle .third .sg} = [] ∧
    run {root := noise, slot := some .sap} = [] ∧
    run {root := noise, next := .hi} = [] := by decide

end Panini.Whole.AccentIt
