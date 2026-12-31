import Panini.Whole.TanStem
import Panini.Whole.PresentGrade
import Panini.Whole.VerbN
import Panini.Whole.FinalLoss

/-!
# Three different fates of śnā in the present of mīñ

The lexical analysis supplies kryādi mīñ (hiṃsā), an independently
licensed ordinary parasmaipada construction with no pronoun associate,
a count of actors, the register and either no prefix or contiguous
non-substantival pra with its governor. We test time, role, slot vacancy,
attachment and count. Nigama here means applying the specific shortening
in an otherwise regular laṭ derivation. No search for other Vedic licenses,
middle, divādi mīṅ, accent, additional prefixes or sentence sandhi.

Kāśikā 3.1.81 makes śnā an exception to śap. Bālamanoramā there
orders the jh replacement before the test of consonant onset.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.81.htm
Kāśikā 7.3.81 gives pramiṇanti (vratāni) vs pramīṇāti. Nyāsa names
the śnā loss and the nasal operation, and excludes mīṅ.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.81.htm
Kāśikā 8.4.15 also gives pramīṇītaḥ. Nyāsa requires the n of the
formative and keeps its identity after the vowel change.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.15.htm
For the boundaries compare Kāśikā and Nyāsa on the following rules.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.3.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.112.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.113.htm

TanStem treats different roots and only tip/tas. VerbN targets root n
of han. Here the shortening site and the tripādī target are separate.
The sign's n survives even in the plural, where the *ending* also has
an n. SLP1 inside the derivation, unaccented IAST at pause outside.
-/
namespace Panini.Whole.ClassGrade
open Batch Grammar Certified Derivation
open B018 (Vacana)
abbrev Text := List Char

inductive Register where
  | ordinary | nigama
  deriving DecidableEq

structure Input where
  time : Tense.Calendar
  actor : Personal.Party
  event : Nat
  pra : Option Nat
  register : Register
  role : PastStems.Use := .agent
  current : Option PastStems.Marker := none

def Linked (i : Nat) (p : Option Nat) := p = none ∨ p = some i

def attached (x : Input) :=
  match x.pra with
  | none => true
  | some i => Particles.upasarga
      {item := .lexeme "pra",action := ⟨x.event,.other "mīñ",true⟩,
       related := [i],result := [.nipata,.upasarga]}

theorem attached_iff (x : Input) : attached x ↔ Linked x.event x.pra := by
  have m : "pra" ∈ B015.pradi := by decide
  cases h : x.pra <;>
    simp [attached,h,Linked,Particles.exactUpasarga.iff_spec,Particles.upasargaSpec,
      Particles.pradi,Particles.attached,← List.mem_iff_append,m] <;> exact eq_comm

def slot (n : Vacana) : Personal.Agreement := ⟨.prathama,n⟩
def tin (n : Vacana) := Markers.ending .parasmai (Personal.slot (slot n))
def label (n : Vacana) : Absolutives.Designation :=
  {PresentGrade.personal (slot n) with markers := (Markers.spell (Markers.deleted (tin n))).toList}

theorem sarva (n : Vacana) : Absolutives.assigns (label n) .sarvadhatuka = true :=
  (Absolutives.exactSarva.iff_spec _).mpr ⟨rfl,.inl ⟨_,_,rfl⟩,rfl⟩

def seed (x : Input) (n : Vacana) : PastStems.Input :=
  {root := .lex "mīñ",form := .vocalized [.c "m"] .longI [],gana := .kri,
   preverbs := x.pra.toList.map fun _ => "pra",meaning := x.role,current := x.current,
   vedic := x.register == .nigama,markers := [.other "ñ"],
   next := .other (Markers.spell (Markers.source (tin n))),
   sarva := Absolutives.assigns (label n) .sarvadhatuka}

def Frame (x : Input) :=
  Tense.Present x.time ∧ Linked x.event x.pra ∧ x.role = .agent ∧ x.current = none

def Domain (x : Input) := Frame x ∧ 0 < x.actor.count

def Chosen (x : Input) (n : Vacana) :=
  Agreement.CertifiedChoice x.actor none .parasmai (Agreement.make .parasmai .prathama n)

theorem counted (x : Input) (n : Vacana) :
    Chosen x n ↔ Personal.CountFits x.actor.count n := by
  rw [Chosen,Agreement.controls,Personal.controller_iff]
  exact (and_iff_left rfl).trans (and_iff_right rfl)

def permits (x : Input) (n : Vacana) :=
  Tense.ongoing {time := x.time,result := .give .lat} && attached x &&
    x.role != .objectAgent &&
    PastStems.run PastStems.sap (PastStems.trial (seed x n) .sap)

theorem permits_iff (x : Input) (n : Vacana) : permits x n ↔ Frame x := by
  have g : PastStems.Gives (PastStems.trial (seed x n) .sap) .sap :=
    (PastStems.shape_iff _ _ _ _ _).mp rfl
  simp only [permits,Bool.and_eq_true,Tense.exactPresent.iff_spec,Tense.OngoingLaw,
    attached_iff,PastStems.exactSap.iff_spec,PastStems.Sap,g,and_true]
  simp only [PastStems.Stem,PastStems.Vacant,PastStems.Agent,PastStems.trial,seed,sarva,Frame]
  cases x.role <;> simp [and_assoc,and_comm,and_left_comm]

def pick (x : Input) :=
  (Personal.number x.actor.count).filter (permits x)

-- connects: Panini.Whole.Agreement | Panini.Certified.PastStems | pick_iff | A counted active ending opens the general agent slot only at the linked present occurrence.
theorem pick_iff (x : Input) (n : Vacana) : pick x = some n ↔ Frame x ∧ Chosen x n := by
  have h : Personal.number x.actor.count = some n ↔ Personal.CountFits x.actor.count n := by
    have u := Personal.controller_iff x.actor none .prathama n
    cases e : Personal.number x.actor.count <;>
      simpa [Personal.controller,e,B018.agree] using u
  simp only [pick,Option.filter_eq_some,Option.mem_def,permits_iff,h,counted,and_comm]

def grant (x : Input) (n : Vacana) := TanStem.placed (seed x n) .sna

-- connects: Panini.Whole.TanStem | Panini.Certified.PastStems | priority | The ordinary śap proposal is available but mīñ has only the kryādi exception, without a second sign from the stambh group.
theorem priority {x : Input} (h : Frame x) (n : Vacana) :
    PastStems.Sap (PastStems.trial (seed x n) .sap) ∧
    PastStems.Kryadi ⟨seed x n,grant x n⟩ ∧
    TanStem.choose (seed x n) = [grant x n] := by
  have hs : PastStems.Stem (seed x n) := ⟨⟨sarva n,h.2.2.2⟩,.inl h.2.2.1⟩
  have live := (PastStems.stem_iff _).mpr hs
  have specific : TanStem.specific (seed x n) = [grant x n] := by
    simp only [TanStem.specific,PastStems.stambh,PastStems.forClass,live,Bool.true_and]
    rfl
  have k := (TanStem.specific_iff (seed x n) (grant x n)).mp (by simp [specific])
  have banned : ¬ PastStems.Stambh ⟨seed x n,grant x n⟩ := by
    simp [PastStems.Stambh,seed]
  exact ⟨⟨hs,(PastStems.shape_iff _ _ _ _ _).mp rfl⟩,k.resolve_left banned,
    by simp [TanStem.choose,specific]⟩

structure Block where
  n : Vacana
  context : Register
  event : Nat
  pra : Option Nat
  source : PastStems.Base
  base : Text
  sign : PastStems.Marker

def encode : PastStems.Sound → Char
  | .c "m" => 'm' | .v .longI => 'I' | _ => '?'

def read (x : Input) (n : Vacana) (w : PastStems.Word) : Block :=
  ⟨n,x.register,x.event,x.pra,w.source,w.left.map encode,w.slot⟩

def block (x : Input) (n : Vacana) : Block :=
  ⟨n,x.register,x.event,x.pra,.lex "mīñ",['m','I'],.sna⟩

def prepare (x : Input) :=
  (pick x).toList.flatMap fun n =>
    (TanStem.choose (seed x n)).map fun w => (n,read x n w)

def Prepared (x : Input) (n : Vacana) (b : Block) :=
  Frame x ∧ Chosen x n ∧ b = block x n

theorem prepare_iff (x : Input) (n : Vacana) (b : Block) :
    (n,b) ∈ prepare x ↔ Prepared x n b := by
  simp only [prepare,List.mem_flatMap,Option.mem_toList,Option.mem_def,pick_iff,List.mem_map,
    Prod.mk.injEq,Prepared]
  constructor
  · rintro ⟨k,⟨f,c⟩,w,m,e,u⟩
    subst k b
    rw [(priority f n).2.2,List.mem_singleton] at m
    subst w
    exact ⟨f,c,rfl⟩
  · rintro ⟨f,c,rfl⟩
    exact ⟨n,⟨f,c⟩,grant x n,by simp [(priority f n).2.2],rfl,rfl⟩

def first : Pass Input Vacana Block where
  accepts := Domain
  run := prepare
  allows := Prepared
  checked := prepare_iff
  progress x := by
    simp only [Domain,Prepared,counted]
    constructor
    · rintro ⟨f,h⟩
      by_cases s : x.actor.count = 1
      · exact ⟨.eka,_,f,s,rfl⟩
      by_cases d : x.actor.count = 2
      · exact ⟨.dvi,_,f,d,rfl⟩
      exact ⟨.bahu,_,f,show 3 ≤ x.actor.count by omega,rfl⟩
    · rintro ⟨n,_,f,c,_⟩
      exact ⟨f,by cases n <;> simp only [Personal.CountFits] at c <;> omega⟩

def Ready (b : Block) :=
  b.source = .lex "mīñ" ∧ b.base = ['m','I'] ∧ b.sign = .sna ∧ Linked b.event b.pra

instance (b : Block) : Decidable (Ready b) := by unfold Ready Linked; infer_instance

def shortening (b : Block) : RootGrades.Marked :=
  {root := if b.source = .lex "mīñ" then .mi9 else .other,
   affix := PresentGrade.initial (TanStem.log b.sign),result := b.base.dropLast ++ ['i'],
   vedic := b.context == .nigama}

def graded (b : Block) :=
  if RootGrades.miRun (shortening b) then (shortening b).result else b.base

def nucleus (r : Register) : Text := ['m',if r = .nigama then 'i' else 'I']

-- connects: Panini.Whole.TanStem | Panini.Certified.RootGrades | grade_eq | The deleted initial ś of the placed sign triggers the nigama test while audible n and ā continue separately.
theorem grade_eq {b : Block} (h : Ready b) :
    graded b = nucleus b.context ∧ TanStem.residue b.sign = ['n','A'] := by
  have a : RootGrades.ShMarked (PresentGrade.initial (TanStem.log b.sign)) := by
    rw [h.2.2.1]
    exact .inr rfl
  have t : RootGrades.miRun (shortening b) ↔ b.context = .nigama := by
    rw [RootGrades.exactMi.iff_spec]
    simp [RootGrades.Mi,shortening,h.1,h.2.1,a]
  have r := (TanStem.sign_history (m := b.sign) (.inl h.2.2.1)).2.2.2
  exact ⟨by simp only [graded,t]; simp only [shortening,h.2.1]; cases b.context <;> rfl,
         by simpa [h.2.2.1] using r⟩

/-! Keep the ending's own marker status when jhi is replaced. -/

def raw (n : Vacana) := VerbalStem.encode (Markers.spell (Markers.audible (tin n))).toList

def proposal (n : Vacana) (host : Text) : EndingChanges.Jh :=
  {domain := .active,host,focus := (raw n).headD '?',after := (raw n).tail,
   output := ['a','n','t'] ++ (raw n).tail}

def edited (n : Vacana) (host : Text) :=
  if EndingChanges.defaultRun (proposal n host) then (proposal n host).output else raw n

def tail : Vacana → Text
  | .eka => ['t','i'] | .dvi => ['t','a','s'] | .bahu => ['a','n','t','i']

theorem ending_eq (n : Vacana) (host : Text) : edited n host = tail n := by
  have real : raw n = VerbalStem.encode (Personal.realize .lat (slot n) .parasmai).ending.toList :=
    congrArg (fun s : String => VerbalStem.encode s.toList) (Markers.realized (slot n) .parasmai).1
  have j : EndingChanges.defaultRun (proposal n host) ↔ n = .bahu := by
    rw [EndingChanges.exactAnt.iff_spec]
    simp only [EndingChanges.DefaultChange,EndingChanges.Live,EndingChanges.Doubled,
      EndingChanges.Middle,proposal,real]
    cases n <;> simp <;> decide
  simp only [edited,j,proposal,real]
  cases n <;> rfl

def host (b : Block) := graded b ++ TanStem.residue b.sign

def transfer (b : Block) :=
  Naya.assignNg (label b.n) (if (edited b.n (host b)).head? = some 'a' then .a else .t)
    ((label b.n).markers.contains 'p')

def following (b : Block) : StemElisions.Affix :=
  {sounds := edited b.n (host b),marks := if Retention.fromClass (transfer b) then ['N'] else [],
   series := if Absolutives.assigns (label b.n) .sarvadhatuka then .sarva else .other}

def site (b : Block) (z : Text) : StemElisions.Long :=
  {left := (host b).dropLast,last := (host b).getLast?.getD '?',sna := b.sign == .sna,
   following := following b,out := (host b).dropLast ++ z}

def raises (b : Block) := StemElisions.runFinal StemElisions.longI [['I']] (site b ['I'])
def loses (b : Block) := StemElisions.runFinal StemElisions.longSite [[]] (site b [])

def survive (b : Block) : Text :=
  if raises b then ['I'] else if loses b then [] else (host b).getLast?.toList

def remainder : Vacana → Text
  | .eka => ['A'] | .dvi => ['I'] | .bahu => []

-- connects: Panini.Certified.EndingChanges | Panini.Certified.StemElisions | competition | Only after jhi has become anti does the plural avoid the consonant exception that overrides loss in the dual.
theorem competition {b : Block} (h : Ready b) :
    (raises b ↔ b.n = .dvi) ∧ (loses b ↔ b.n ≠ .eka) := by
  have ng : Retention.fromClass (transfer b) ↔ b.n ≠ .eka := by
    rw [Retention.exactClass.iff_spec]
    simp only [Retention.classSpec,transfer,Naya.assignNg,sarva,if_true]
    cases b.n <;> simp [label,PresentGrade.personal] <;> decide
  have last : (host b).getLast?.getD '?' = 'A' := by
    rw [host,(grade_eq h).2]
    simp
  rw [raises,loses,StemElisions.exactLongI.iff_spec,StemElisions.exactDropLong.iff_spec]
  simp only [StemElisions.LongI,StemElisions.DropLong,StemElisions.LongSite,site,last,h.2.2.1,
    StemElisions.Weak,StemElisions.Marked,StemElisions.Consonant,following,sarva,ng,ending_eq]
  cases b.n <;> simp [tail,StemElisions.Hal,StemElisions.Jhal] <;> decide

theorem survive_eq {b : Block} (h : Ready b) : survive b = remainder b.n := by
  simp only [survive,(competition h).1,(competition h).2,host,(grade_eq h).2]
  cases b.n <;> simp [remainder]

/-- Test the nasal of the remaining stem, even if śnā has lost its
last sound. Distinguish the new i and surviving long ī in the gap. -/
def segment (c : Char) : ClusterChanges.Letter :=
  if c = 'I' then .plain .ii else VerbN.letter c

def nasal (b : Block) : ClusterChanges.Verbal :=
  let u : ClusterChanges.Span :=
    {src := if b.pra.isSome then ClusterChanges.lit .r else .other,
     gap := ('a' :: (host b).dropLast.dropLast).map fun c => .segment (segment c),
     target := segment ((host b).dropLast.getLast?.getD '?'),out := []}
  {w := {u with out := u.emit .«ṇ»},source := (b.pra.map ClusterChanges.Source.upasarga).getD .other,
   node := b.event,verb := match b.source with | .lex k => k | _ => "",
   locus := .formative (Markers.spell (Markers.source (TanStem.log b.sign))),
   following := (survive b ++ (following b).sounds).head?.map segment}

-- connects: Panini.Certified.RootGrades | Panini.Certified.ClusterChanges | retraction | The shortened and the unchanged root both transmit the pra trigger to the surviving formative n.
theorem retraction {b : Block} (h : Ready b) :
    ClusterChanges.presentStem (nasal b) ↔ b.pra = some b.event := by
  rw [ClusterChanges.exactPresent.iff_spec,ClusterChanges.PresentSpec,ClusterChanges.Prefix,
    ← ClusterChanges.sound_iff]
  simp only [nasal,host,(grade_eq h).1,(grade_eq h).2,h.1,h.2.2.1]
  rcases h.2.2.2 with p|p <;> rw [p] <;> cases b.context <;>
    simp [Option.map,Option.getD,ClusterChanges.Changes] <;> decide

def transcript (s : Text) :=
  String.mk (s.map fun c => if c = 'I' then 'ī' else if c = 'A' then 'ā' else
    if c = 'R' then 'ṇ' else c)

def front (b : Block) :=
  let before := (host b).dropLast
  let stem := if ClusterChanges.presentStem (nasal b) then before.dropLast ++ ['R'] else before
  stem ++ survive b

def pre (p : Option Nat) := if p.isSome then "pra" else ""

def spell (b : Block) :=
  pre b.pra ++ transcript (front b ++ (following b).sounds)

def expected (r : Register) (p : Option Nat) (n : Vacana) :=
  pre p ++ (if r = .nigama then "mi" else "mī") ++ (if p.isSome then "ṇ" else "n") ++
    match n with
    | .eka => "āti"
    | .dvi => "ītas"
    | .bahu => "anti"

theorem spell_eq {b : Block} (h : Ready b) :
    spell b = expected b.context b.pra b.n := by
  simp only [spell,front,retraction h,survive_eq h,following,ending_eq,host,(grade_eq h).1,
    (grade_eq h).2]
  rcases h.2.2.2 with p|p <;> rw [p] <;> cases b.context <;> cases b.n <;>
    simp only [reduceCtorEq,eq_self,if_true,if_false] <;> rfl

def Finished (b : Block) (t : Text) (w : String) :=
  Ready b ∧ t = remainder b.n ∧ FinalLoss.Paused (expected b.context b.pra b.n) w

def finish (b : Block) :=
  if Ready b then [(survive b,FinalLoss.pause (spell b))] else []

theorem finish_iff (b : Block) (t : Text) (w : String) :
    (t,w) ∈ finish b ↔ Finished b t w := by
  by_cases h : Ready b
  · simp [finish,h,Finished,spell_eq h,survive_eq h,FinalLoss.pause_iff]
  · simp [finish,h,Finished]

def last : Pass Block Text String where
  accepts := Ready
  run := finish
  allows := Finished
  checked := finish_iff
  progress b := by
    simp only [Finished,FinalLoss.pause_iff]
    exact ⟨fun h => ⟨_,_,h,rfl,rfl⟩,fun ⟨_,_,h,_,_⟩ => h⟩

theorem safe : first.Feeds last := by
  rintro x n b ⟨f,_,rfl⟩
  exact ⟨rfl,rfl,rfl,f.2.1⟩

def grammar := first.chain last safe
def words (x : Input) := grammar.outputs x

def Reading (x : Input) (w : String) :=
  Frame x ∧ ∃ n, Chosen x n ∧ FinalLoss.Paused (expected x.register x.pra n) w

-- connects: Panini.Certified.PastStems | Panini.Certified.ClusterChanges | sound_complete | The effective kryādi sign determines which nasal receives ṇatva after register and number have edited its two neighbors.
-- connects: Panini.Certified.StemElisions | Panini.Whole.FinalLoss | sound_complete | Only the surviving dual ī meets tas whose final s becomes visarga at pause.
theorem sound_complete (x : Input) (w : String) : w ∈ words x ↔ Reading x w := by
  rw [words,Pass.realizes]
  constructor
  · rintro ⟨⟨n,b,t⟩,⟨f,c,u⟩,_,_,p⟩
    change b = block x n at u
    subst b
    exact ⟨f,n,c,p⟩
  · rintro ⟨f,n,c,p⟩
    have u : Prepared x n (block x n) := ⟨f,c,rfl⟩
    exact ⟨(n,block x n,remainder n),u,safe _ _ _ u,rfl,p⟩

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ words x := by
  change grammar.accepts x ↔ _
  simp only [words,Pass.realizes,grammar.progress]
  exact exists_comm

theorem continues {x : Input} {n : Vacana} {b : Block} (h : Prepared x n b) :
    ∃ t w, ((n,b,t),w) ∈ grammar.run x :=
  Pass.continues first last safe ((prepare_iff ..).mpr h)

/-- One count lookup, one class grant, one ending replacement and one
nasal test. The list scans are structural, with no iteration of rules. -/
theorem bound (x : Input) : (words x).length ≤ 1 := by
  rw [words,grammar,Pass.outputs_chain]
  change (((prepare x).map Prod.snd).flatMap (fun b => (finish b).map Prod.snd)).length ≤ 1
  cases e : pick x with
  | none => simp [prepare,e]
  | some n =>
    have f := ((pick_iff ..).mp e).1
    simp [prepare,e,(priority f n).2.2,finish]
    split <;> simp

def sample (r : Register) (count : Nat) : Input :=
  {time := ⟨7,4,2,⟨4,some 3⟩,[]⟩,actor := ⟨8,count⟩,
   event := 5,pra := some 5,register := r}

theorem cited :
    words (sample .nigama 3) = ["pramiṇanti"] ∧
    words (sample .ordinary 1) = ["pramīṇāti"] ∧
    words (sample .ordinary 2) = ["pramīṇītaḥ"] := by decide

theorem predictions :
    words (sample .ordinary 4) = ["pramīṇanti"] ∧
    words {sample .ordinary 1 with pra := none} = ["mīnāti"] ∧
    words (sample .nigama 2) = ["pramiṇītaḥ"] := by decide

/-- A stale jhi, with identical apit status, would falsely trigger the
dual operation. The live plural and its changed onset prevent this. -/
theorem stale_onset :
    let b := block (sample .nigama 3) .bahu
    let q := site b ['I']
    StemElisions.runFinal StemElisions.longI [['I']]
      {q with following := {q.following with sounds := raw .bahu}} = true ∧
    raises b = false ∧ loses b = true ∧
    (following b).sounds = "anti".toList ∧ front b = "miR".toList := by decide

theorem controls :
    "pramiṇīanti" ∉ words (sample .nigama 3) ∧
    "pramiṇaṇti" ∉ words (sample .nigama 3) ∧
    "pramīṇanti" ∉ words (sample .nigama 3) ∧
    "pramīntaḥ" ∉ words (sample .ordinary 2) ∧
    "pramīnāti" ∉ words (sample .ordinary 1) ∧
    words {sample .ordinary 1 with pra := some 7} = [] ∧
    words {sample .ordinary 1 with current := some .sap} = [] ∧
    words {sample .ordinary 1 with role := .objectAgent} = [] ∧
    words (sample .ordinary 0) = [] := by decide

end Panini.Whole.ClassGrade
