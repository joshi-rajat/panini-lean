import Panini.Whole.GatherKrt
import Panini.Whole.LongKrt
import Panini.Whole.StriyaResolved
import Panini.Whole.Alternating
import Panini.Derivation.PreparedForms

/-!
# The woman who saw the other world

Kāśikā on 3.2.94 cites merudṛśvā and paralokadṛśvā. The Laghu text
adds pāradṛśvā. The Kāśikā explains the repetition after 3.2.75 as
excluding competitors. Nyāsa and Bālamanoramā distinguish aṇ and the
other coordinated suffixes from independent niṣṭhā. At 4.1.7 the
Kāśikā gives **paralokadṛśvarī** and Nyāsa explicitly identifies the
kvanip history under 3.2.75. The other feminine forms below are predictions.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.75.htm

We follow the past reading. No claim that a different tense is prohibited.
The aṇ proposal is local, before anabhidhāna (compare ādityaṃ paśyati
at 3.2.1). The directed nominal occurrence denotes the same participant
as in the perception event. Goal rankings and matching effects are as
in ObjectsFromEvents. Only the root-independent object and dependency
test of GatherKrt is used. No hṛ formation is queried.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.1.htm

PastAgents.see_exact starts with the object role and ends in masculine
-vā. Here the winning k survives as a marker in the grade test. Loss of
that information would wrongly expose the light ṛ to guṇa. We reuse
LongKrt's marker reading, which omits the pronunciation vowel (Nyāsa
3.2.74), but its ā-final roots and 6.4.66 are outside this derivation.
We carry suffixal van into VanStem and its altered body into all six
ordinary feminine direct cells. For instance ī glides before jas but
survives before śas despite the shared audible as.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.74.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.77.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.102.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.105.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.107.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.15.htm

Unprefixed seeing, feminine agent reference, ordinary speech. The
referent may be a group. Assume prepared nominal members, no iṭ or
additional interveners, ordinary internal contact, no conflicting role,
no haś exception (the root ends in ś), no accent or external junction.
Outer case and count are supplied. A second justification records an
independently diagnostic stem citation under 3.2.75, with normalization
and rival evidence as in VerbalAttestations. It does not add a second
suffix to the word. Silence or ambiguity leaves the explicit grant
intact. We do not generate other kṛts or the separate paraphrase.
-/

namespace Panini.Whole.CensureKrt
open Batch Certified Derivation
open LongKrt (Suffix)
open VerbalAttestations (Corpus Use Seen)
open B160 (Direct)
open B063 (Count)

inductive Target where
  | world | mountain | shore
  deriving DecidableEq

def nominal : Target → GatherKrt.Noun
  | .world => ⟨"paralok",.a⟩
  | .mountain => ⟨"mer",.u⟩
  | .shore => ⟨"pār",.a⟩

def left (o : Target) := (nominal o).lemma

structure Input where
  target : Target
  scene : B015.Scene
  actor : Nat
  thing : Nat
  verb : Nat
  described : Nat
  rank : Nat → Relations.Scale
  effects : List (Nat × Nat) := []
  usual : List Relations.Reference := []
  links : List (Nat × Nat)
  finite : List Nat := []
  time : Tense.Calendar
  row : Direct
  count : Nat
  corpus : Corpus Use := {citations := []}

def arguments (x : Input) : GatherKrt.Reading :=
  {scene := x.scene, actor := x.actor, thing := x.thing, verb := x.verb,
   rank := x.rank, effects := x.effects, usual := x.usual, links := x.links,
   finite := x.finite, noun := nominal x.target, habitual := false}

def linked (x : Input) := ClassMarkers.designate (GatherKrt.mention (arguments x))

def Directed (x : Input) :=
  GatherKrt.Object (arguments x) ∧ (x.thing,x.verb) ∈ x.links

theorem linked_iff (x : Input) : linked x = true ↔ Directed x :=
  GatherKrt.directed (arguments x)

def Eligible (x : Input) := Directed x ∧ x.described = x.actor
def Pair (x : Input) :=
  x.thing ≠ x.verb ∧ x.thing ∉ x.finite ∧ x.verb ∉ x.finite
def Scope (x : Input) := Eligible x ∧ Pair x ∧ Tense.Past x.time

def prior (x : Input) : AgentNouns.Frame :=
  {base := .root "dṛś", last := "ś", word := left x.target,
   link := if linked x then .object else .absent,
   meaning := if x.described = x.actor then .agent else .other}

def ordinary (x : Input) := KrtQualifications.objectAn (AgentNouns.attach (prior x) "aṇ")

-- connects: Panini.Whole.GatherKrt | Panini.Certified.KrtQualifications | ordinary_iff | A ranked or incidental object with the directed verbal dependency supplies the general aṇ proposal for this seer.
theorem ordinary_iff (x : Input) : ordinary x = true ↔ Eligible x := by
  have take : AgentNouns.Takes (AgentNouns.attach (prior x) "aṇ") "aṇ" :=
    ⟨_,rfl,(AgentNouns.formation_iff ..).mpr rfl⟩
  rw [ordinary,KrtQualifications.exactObjectAn.iff_spec,KrtQualifications.ObjectAn,
    and_iff_left take]
  simp [AgentNouns.attach,prior,linked_iff,Eligible]

def governor (x : Input) : Coordination.Governor :=
  ⟨⟨⟨⟨x.thing,left x.target,none⟩,⟨x.verb,"dṛś",none⟩,x.links⟩,x.finite⟩,
    if linked x then [(x.thing,x.verb)] else []⟩

def joins (x : Input) :=
  Coordination.regular ⟨governor x,.join .tatpurusa [x.thing,x.verb]⟩

theorem joins_iff (x : Input) : joins x = true ↔ Directed x ∧ Pair x := by
  have h : (x.thing,x.verb) ∈ (governor x).upapadaOf ↔ Directed x := by
    simp [governor,linked_iff]
  rw [joins,Coordination.exactUpapada.iff_spec]
  change (Coordination.Compatible (governor x).context ∧
    (x.thing,x.verb) ∈ (governor x).upapadaOf) ∧ _ ↔ _
  rw [h]
  constructor
  · rintro ⟨⟨⟨d,_,n,v⟩,e⟩,_⟩
    exact ⟨e,d,n,v⟩
  · rintro ⟨e,d,n,v⟩
    exact ⟨⟨⟨d,.inl e.2,n,v⟩,e⟩,rfl⟩

section
open RecurringActs

def context (x : Input) : Frame :=
  {root := "dṛś", last := "ś", actor := x.actor, nominalId := x.thing,
   u := .nominal (left x.target) (if CensureKrt.linked x then .object else .other) .particular,
   meaning := if x.described = x.actor then .agent else .other,
   time := if Tense.before x.time x.time.now then .past else .unspecified}

def link (x : Input) : Linkage := if joins x then .compound else .separate
def grants (x : Input) (a : String) :=
  see {grantTrial (context x) a with linkage := link x}
def bars (x : Input) (a : String) :=
  see {vetoTrial (context x) a with linkage := link x}

theorem trigger (x : Input) :
    ((link x = .compound ∧ Agent (context x)) ∧ Linked (context x) .object ∧
      (context x).time = .past ∧ (context x).root = "dṛś") ↔ Scope x := by
  have obj : Linked (context x) .object ↔ Directed x := by
    rw [← RecurringActs.linked_iff]
    by_cases h : Directed x <;>
      simp [RecurringActs.linked,context,CensureKrt.linked_iff,h]
  rw [obj]
  simp [link,joins_iff,Agent,context,Tense.past_iff,Scope,Eligible,and_assoc,and_left_comm,and_comm]

-- connects: Panini.Certified.Coordination | Panini.Certified.RecurringActs | restriction | The positive decision and every veto use the very same nonfinite object compound. Separate words are excluded.
theorem restriction (x : Input) (a : String) :
    (grants x a = true ↔ Scope x ∧ a = "kvanip") ∧
    (bars x a = true ↔ Scope x ∧ a ≠ "kvanip") := by
  have yes : Takes (attach (context x) a) "kvanip" ↔ a = "kvanip" :=
    LongKrt.takes ..
  have no : ¬ Bars (attach (context x) a) a := by
    rintro ⟨_,h,_⟩
    contradiction
  have b : Bars (forbid (context x) a) a := ⟨_,rfl,(formation_iff ..).mpr rfl⟩
  have n : ¬ Takes (forbid (context x) a) "kvanip" := by
    rintro ⟨_,h,_⟩
    contradiction
  simp only [grants,bars,exactSee.iff_spec,SeeSpec,LocalAgent,grantTrial,vetoTrial,
    show (attach (context x) a).f = context x from rfl,
    show (forbid (context x) a).f = context x from rfl,yes,no,b,n,← trigger,and_assoc]
  simp

def displaced (x : Input) := ordinary x && bars x "aṇ"

-- connects: Panini.Certified.KrtQualifications | Panini.Certified.RecurringActs | priority | The general grant is tested independently. Its actual removal requires past time and a compatible pair.
theorem priority (x : Input) : displaced x = true ↔ Scope x := by
  rw [displaced,Bool.and_eq_true,ordinary_iff,(restriction x _).2]
  have different : "aṇ" ≠ "kvanip" := by decide
  exact ⟨fun h => h.2.1,fun h => ⟨h.1,h,different⟩⟩

end

/-! The two suffixes have the same audible material. Their marker
histories distinguish the two ordinary host grades at this site. -/

def marks (s : Suffix) : List VerbAlternation.Mark :=
  (LongKrt.tags s).filterMap fun
    | 'k' => some .k | 'p' => some .p | _ => none

def window (s : Suffix) (w : List Char) : VerbAlternation.Site :=
  {left := ['d'],trial := 'f',right := ['S'],out := w,
   a := {cls := if Absolutives.assigns (LongKrt.classify s) .ardhadhatuka then .ardha else .other,
         text := (LongKrt.residue s).toList, marks := marks s}}

-- connects: Panini.Whole.LongKrt | Panini.Certified.VerbAlternation | grade_iff | The erased k distinguishes dṛś from the otherwise applicable guṇa of the light penult.
theorem grade_iff (s : Suffix) (w : List Char) :
    VerbAlternation.internalRun (window s w) = true ↔ s = .vanip ∧ w = ['d','a','r','S'] := by
  have p := LongKrt.parsed s
  have a := (Absolutives.exactRemainder.iff_spec _).mpr p.classed
  have l : VerbAlternation.Light (window s w) :=
    ⟨.inr (.inr (.inl rfl)),'S',by decide,rfl⟩
  rw [VerbAlternation.exactInternal.iff_spec,VerbAlternation.Internal,
    or_iff_left_of_imp (fun _ => l)]
  simp only [l,true_and]
  simp only [VerbAlternation.Free,VerbAlternation.Verbal,window,marks,
    p.markers,a,if_true,VerbAlternation.Graded,VerbAlternation.Guna]
  cases s <;> simp

def host (s : Suffix) :=
  if VerbAlternation.internalRun (window s ['d','a','r','S']) then "darś" else "dṛś"

theorem host_eq (s : Suffix) : host s = if s = .vanip then "darś" else "dṛś" := by
  simp [host,grade_iff]

def series : VerbalAttestations.Series := ⟨host .vanip,host .kvanip,host .vanip⟩

def diagnostic (x : Input) (s : Suffix) :=
  VerbalAttestations.additional
    ⟨RecurringActs.attach (context x) s.label,"see",series,x.corpus⟩

def RecordFor (x : Input) (s : Suffix) :=
  Seen x.corpus "see" (context x) (if s = .vanip then "darśvan" else "dṛśvan")

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.VerbalAttestations | diagnostic_iff | A normalized word of the right use must identify its suffix against the whole four-member series and independent homophones.
theorem diagnostic_iff (x : Input) (s : Suffix) (h : Scope x) :
    diagnostic x s = true ↔ RecordFor x s := by
  have ag : RecurringActs.Agent (context x) := ((trigger x).mpr h).1.2
  have ordinarySpeech : ¬ RecurringActs.Vedic (context x) := by
    simp [RecurringActs.Vedic,context]
  have reflex (w : String) : VerbalAttestations.Reflex series s.label w ↔
      w = if s = .vanip then "darśvan" else "dṛśvan" := by
    cases s <;> simp [VerbalAttestations.Reflex,series,host_eq,LongKrt.Suffix.label] <;> rfl
  have unique : ∀ b, VerbalAttestations.Reflex series b
      (if s = .vanip then "darśvan" else "dṛśvan") → b = s.label := by
    rw [← VerbalAttestations.enough_iff,series,host_eq,host_eq]
    cases s <;> decide
  rw [diagnostic,VerbalAttestations.exactFour.iff_spec,VerbalAttestations.Additional]
  simp only [show (RecurringActs.attach (context x) s.label).f = context x from rfl,
    ag,ordinarySpeech,not_false_eq_true,true_or,true_and,LongKrt.takes]
  constructor
  · rintro ⟨a,w,r,_,_,u,rfl⟩
    rw [(reflex _).mp r] at u
    exact u
  · intro u
    exact ⟨s.label,_,(reflex _).mpr rfl,fun e => by cases s <;> contradiction,
      unique,u,rfl⟩

inductive Origin where | explicitGrant | usage
  deriving DecidableEq

abbrev Path := Origin × Suffix

def proposed (x : Input) (p : Path) :=
  match p.1 with
  | .explicitGrant => grants x p.2.label
  | .usage => diagnostic x p.2

def paths (x : Input) : List Path :=
  if displaced x then
    [(.explicitGrant,.kvanip),(.usage,.kvanip),(.usage,.vanip)].filter fun p =>
      proposed x p && !bars x p.2.label
  else []

def Evidence (x : Input) (p : Path) :=
  Scope x ∧ p.2 = .kvanip ∧ (p.1 = .explicitGrant ∨ RecordFor x .kvanip)

theorem surviving (x : Input) (h : Scope x) :
    paths x = (.explicitGrant,.kvanip) ::
      (if diagnostic x .kvanip then [(.usage,.kvanip)] else []) := by
  have g := (restriction x "kvanip").1.mpr ⟨h,rfl⟩
  have v := (restriction x "vanip").2.mpr ⟨h,by decide⟩
  have k : bars x "kvanip" = false := Bool.eq_false_iff.mpr fun e =>
    ((restriction x _).2.mp e).2 rfl
  simp [paths,priority,h,List.filter_cons,proposed,LongKrt.Suffix.label,g,v,k]

-- connects: Panini.Certified.VerbalAttestations | Panini.Certified.RecurringActs | paths_iff | Even a diagnostic vanip report cannot defeat the specific past restriction. Only kvanip can have both grounds.
theorem paths_iff (x : Input) (p : Path) : p ∈ paths x ↔ Evidence x p := by
  by_cases h : Scope x
  · rw [surviving x h]
    rcases p with ⟨r,s⟩
    cases r <;> cases s <;>
      simp [Evidence,h,List.mem_ite_nil_right,diagnostic_iff x _ h]
  · simp [paths,priority,Evidence,h]

/-! Supply the actual suffix identity, lexical head and full compound.
The comparison against vanip below is at a downstream site only. -/

def base (o : Target) (s : Suffix) : Feminines.Stem :=
  let head := host s ++ LongKrt.residue s
  {word := left o ++ head,citation := head,kind := .other,suffixName := s.label}

def body (o : Target) (s : Suffix) : String :=
  left o ++ if s = .vanip then "darśvar" else "dṛśvar"

-- connects: Panini.Whole.LongKrt | Panini.Whole.VanStem | feminine | The recorded suffix and actually exposed van force the coupled r replacement, displacing an unchanged n with ṅīp.
theorem feminine (o : Target) (s : Suffix) :
    VanStem.grammar.outputs (base o s) = [((body o s).toList,.ngip)] := by
  have endVan : (base o s).word.toList = (left o ++ host s).toList ++ ['v','a','n'] := by
    rw [base,(LongKrt.parsed s).audible]
    change (left o ++ (host s ++ "van")).data = (left o ++ host s).data ++ ['v','a','n']
    simp only [String.data_append,List.append_assoc]
  have van : VanStem.Van (base o s) :=
    ⟨⟨rfl,rfl⟩,by cases s <;> first | exact .inl rfl | exact .inr rfl,_,endVan⟩
  have rn : VanStem.RN (base o s) := by
    refine ⟨van.1,.inr ⟨(left o ++ host s).toList ++ ['v','a'],?_⟩⟩
    rw [endVan,List.append_assoc]
    rfl
  have shifted : VanStem.primary (base o s) = ((body o s).toList,.ngip) := by
    symm
    apply (VanStem.primary_iff ..).mpr
    left
    apply (VanStem.paired_iff ..).mpr
    refine ⟨van,?_⟩
    rw [VanStem.shifted,endVan,host_eq]
    cases o <;> cases s <;> rfl
  have allowed : VanStem.test Feminines.suppress (base o s) .vetoAll = false := by
    cases s <;> rfl
  have free : VanStem.veto (base o s) = false := by
    cases o <;> cases s <;> rfl
  have notPad : VanStem.test Feminines.pad (base o s) .ngip = false := rfl
  have proposal := (VanStem.rn_iff _).mpr rn
  simp [Pass.outputs,VanStem.grammar,VanStem.derive,VanStem.issue,VanStem.release,
    proposal,shifted,allowed,free,notPad]

def inflect (d : Direct) (n : B160.Count) (f : VanStem.Form) (a : String) :=
  if a == (B160.Sup.direct d n).citation && f.2 == .ngip then
    let b : B160.Nominal := ⟨(LongKrt.write f).toList,.common,false⟩
    (Feminine.realize .ngip (B160.directEnding b d n)).map (String.mk f.1 ++ ·)
  else []

def finish (o : Target) (s : Suffix) (d : Direct) (n : Count) :=
  (Striya.casesOf (base o s) (Feminine.row d) n).flatMap fun z =>
    inflect d (PreparedForms.toNumber n) z.1 z.2

def ending (d : Direct) (n : Count) :=
  Feminine.tail .ngip d (PreparedForms.toNumber n)

-- connects: Panini.Whole.StriyaResolved | Panini.Derivation.Feminine | finish_eq | Pass the shifted body and its verified slot into ordinary direct inflection, including the two different treatments of as.
theorem finish_eq (o : Target) (s : Suffix) (d : Direct) (n : Count) :
    finish o s d n = [body o s ++ ending d n] := by
  let m := PreparedForms.toNumber n
  have u : B063.sup (Feminine.row d) n = (B160.Sup.direct d m).citation := by
    cases d <;> cases n <;> rfl
  have retained (w : String) :
      B160.directEnding ⟨w.toList,.common,false⟩ d m = .keep (.direct d m) := by
    cases d <;> cases m <;>
      simp [B160.directEnding,B160.numeralPlural,B160.Kind.pronominal]
  have r := Feminine.realized_cells .ngip d m
  simp only [reduceCtorEq,false_and,if_false] at r
  rw [finish,Striya.casesOf,Striya.lift _ _ (Striya.survives _),feminine,u]
  simp only [List.map_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil,inflect,
    show PreparedForms.toNumber n = m from rfl,beq_self_eq_true,Bool.and_true,if_true,
    retained,r]
  rfl

abbrev Trace := Path × Count

def run (x : Input) : List (Trace × String) :=
  (Integration.NumberCase.number? x.count).toList.flatMap fun n =>
    (paths x).flatMap fun p =>
      (finish x.target p.2 x.row n).map fun w => ((p,n),w)

def Reading (x : Input) (t : Trace) (w : String) :=
  Evidence x t.1 ∧ Nominal.Numbered x.count t.2 ∧
    w = (left x.target ++ "dṛśvar") ++ ending x.row t.2

def Domain (x : Input) := Scope x ∧ 0 < x.count

theorem normalized (x : Input) (n : Count)
    (a : Integration.NumberCase.number? x.count = some n) :
    run x = (paths x).map fun p =>
      ((p,n), body x.target p.2 ++ ending x.row n) := by
  simp only [run,a,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    finish_eq,List.map_singleton]
  induction paths x with
  | nil => rfl
  | cons p ps ih => simp [ih]

-- connects: Panini.Certified.RecurringActs | Panini.Whole.VanStem | sound_complete | The object restriction eliminates the strong vanip analysis before the feminine edit and hence before any direct ending.
-- connects: Panini.Whole.Attachment | Panini.Derivation.Feminine | sound_complete | The positive cardinal determines the column of the generated feminine compound, independently of the number of objects.
theorem sound_complete (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Reading x t w := by
  rcases t with ⟨p,n⟩
  simp only [run,List.mem_flatMap,Option.mem_toList,Option.mem_def,Nominal.column,
    paths_iff,finish_eq,List.map_singleton,List.mem_singleton,Prod.mk.injEq,Reading]
  constructor
  · rintro ⟨_,num,_,e,⟨rfl,rfl⟩,rfl⟩
    exact ⟨e,num,by rw [e.2.1]; rfl⟩
  · rintro ⟨e,num,rfl⟩
    exact ⟨n,num,p,e,⟨rfl,rfl⟩,by rw [e.2.1]; rfl⟩

theorem progress (x : Input) : Domain x ↔ ∃ t w, Reading x t w := by
  rw [Domain,Alternating.has_number]
  constructor
  · rintro ⟨h,n,num⟩
    exact ⟨((.explicitGrant,.kvanip),n),_,⟨h,rfl,.inl rfl⟩,num,rfl⟩
  · rintro ⟨t,_,e,num,_⟩
    exact ⟨e.1,t.2,num⟩

def grammar : Pass Input Trace String := ⟨Domain,Reading,run,sound_complete,progress⟩

theorem continues (x : Input) (p : Path) (h : p ∈ paths x) (k : 0 < x.count) :
    ∃ n w, ((p,n),w) ∈ run x := by
  obtain ⟨n,a⟩ := (Alternating.has_number _).mp k
  exact ⟨n,_,(sound_complete ..).mpr ⟨(paths_iff ..).mp h,a,rfl⟩⟩

/-- Acyclic passes scan finite event, interval and evidence lists. One
column, three candidate pairs, at most two justifications and one word. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  cases n : Integration.NumberCase.number? x.count with
  | none => simp [run,n]
  | some m =>
    rw [normalized x m n,List.length_map]
    by_cases h : Scope x
    · rw [surviving x h]
      split <;> decide
    · simp [paths,priority,h]

theorem unique_word (x : Input) (u v : String)
    (a : u ∈ grammar.outputs x) (b : v ∈ grammar.outputs x) : u = v := by
  obtain ⟨p,hp⟩ := (grammar.realizes ..).mp a
  obtain ⟨q,hq⟩ := (grammar.realizes ..).mp b
  have m := (Nominal.column ..).mpr (show Reading x p u from hp).2.1
  have n := (Nominal.column ..).mpr (show Reading x q v from hq).2.1
  rw [(show Reading x p u from hp).2.2,(show Reading x q v from hq).2.2,
    Option.some.inj (m.symm.trans n)]

/-- Given admissible evidence, exactly the two direct duals coincide
across rows. Both plural endings expose as, yet the rows remain distinct. -/
theorem syncretism (x : Input) (n : Count) (h : Scope x)
    (num : Nominal.Numbered x.count n) :
    (∃ w, w ∈ grammar.outputs {x with row := .nom} ∧
          w ∈ grammar.outputs {x with row := .acc}) ↔ n = .du := by
  have form (d : Direct) (w : String) :
      w ∈ grammar.outputs {x with row := d} ↔
        w = (left x.target ++ "dṛśvar") ++ ending d n := by
    rw [grammar.realizes]
    constructor
    · rintro ⟨t,e⟩
      have a : Reading {x with row := d} t w := e
      have b : Nominal.Numbered x.count t.2 := a.2.1
      have c := Option.some.inj (((Nominal.column ..).mpr b).symm.trans
        ((Nominal.column ..).mpr num))
      exact a.2.2.trans (by rw [c])
    · intro e
      exact ⟨((.explicitGrant,.kvanip),n),⟨h,rfl,.inl rfl⟩,num,e⟩
  simp only [form,exists_eq_left]
  cases n <;> cases x.target <;> decide

private def world : Input :=
  {target := .world, scene := ⟨[1,2,3],[(1,2),(1,3)],[],[]⟩,
   actor := 1, thing := 2, verb := 4, described := 1,
   rank := fun _ z => if z = 2 then 2 else 1, links := [(2,4)],
   time := ⟨10,6,2,⟨3,some 4⟩,[]⟩, row := .nom, count := 1}

private def incidental : Input :=
  {world with
    rank := fun _ _ => 0, effects := [(2,7)], usual := [⟨[3],fun _ => 1,[(3,7)]⟩]}

private def witnessed (w : String) (rival : Bool := false) : Input :=
  let record := VerbalAttestations.Record.mk (Use.mk (context world) "see") ["paraloka",w]
  {world with corpus := ⟨[record],if rival then [record] else []⟩}

theorem examples :
    grammar.outputs world = ["paralokadṛśvarī"] ∧
    grammar.outputs incidental = ["paralokadṛśvarī"] ∧
    grammar.outputs {world with row := .acc} = ["paralokadṛśvarīm"] ∧
    grammar.outputs {world with target := .mountain,count := 2} = ["merudṛśvaryau"] ∧
    grammar.outputs {world with target := .shore,count := 3} = ["pāradṛśvaryaḥ"] ∧
    grammar.outputs {world with target := .shore,count := 3,row := .acc} = ["pāradṛśvarīḥ"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The strong record here is a deliberately counterfactual diagnostic
test. It cannot create a word even though the extension test succeeds. -/
theorem contrast :
    ordinary world = true ∧ bars world "aṇ" = true ∧
    diagnostic (witnessed "darśvan") .vanip = true ∧
    bars (witnessed "darśvan") "vanip" = true ∧
    grammar.outputs (witnessed "darśvan") = ["paralokadṛśvarī"] ∧
    run (witnessed "dṛśvan") =
      [(((.explicitGrant,.kvanip),.sg),"paralokadṛśvarī"),
       (((.usage,.kvanip),.sg),"paralokadṛśvarī")] ∧
    grammar.outputs (witnessed "dṛśvan" true) = ["paralokadṛśvarī"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    run {world with links := [(4,2)]} = [] ∧
    run {world with finite := [4]} = [] ∧
    run {world with described := 3} = [] ∧
    run {world with rank := fun _ z => if z = 3 then 2 else 1} = [] ∧
    run {incidental with effects := [(2,8)]} = [] ∧
    run {world with time := {world.time with more := [⟨8,some 2⟩]}} = [] ∧
    run {world with count := 0} = [] ∧
    "paralokadarśvarī" ∉ grammar.outputs world ∧
    "paralokadṛśvanī" ∉ grammar.outputs world := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [examples.1]
  decide

end Panini.Whole.CensureKrt
