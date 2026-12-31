import Panini.Whole.Pass
import Panini.Whole.TimeEdge
import Panini.Derivation.Habitual
import Panini.Derivation.Markers
import Panini.Certified.AgentNouns
import Panini.Certified.RecurringActs
import Panini.Certified.ClassMarkers
import Panini.Certified.Coordination
import Panini.Certified.Quantity
import Panini.Certified.RootChanges
import Panini.Certified.WordJoins
import Panini.Certified.NominalBases
import Panini.Certified.Sandhi

/-!
# When rātri can lose the nasal alternative

We derive an ordinary agent with one nominal dependent and one unprefixed
verb. The dependency graph, lexical root including class, locus or
attribution reading, agent and bearer identities and finite tokens come
from the analysis. The two citations for the left member are declinable,
singular and have their ordinary meanings. Only rātri enters the locus
construction here. The two attributions are to be understood as calling
someone night or a cow. No claim about the frequency of these readings.

* Kāśikā and Nyāsa on the nonfinite upapada and internal suP.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.92.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.93.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.19.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.46.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm
* Kāśikā on the required locus of car, the class of manyate and the
  continuation of ṇini beside khaś in self-attribution.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.16.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.82.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.83.htm
* Kāśikā gives rātriñcaraḥ and rātricaraḥ. Nyāsa identifies ṭa and
  explains the priority of compulsory mum. Bālamanoramā gives rātrimmanyaḥ
  with khaś. Use the case loss explicitly described there.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.72.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.67.htm
* Kāśikā and Bālamanoramā give gāmmanyaḥ. The new am supersedes mum,
  assumes accusative singular status and licenses o + a → ā.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.68.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.93.htm
* Use the first member as a pada in saṃhitā, as in GoingKrt.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm

Outputs are IAST stems, prior to outer inflection and any consequent
changes to final n. The anusvāra spellings and combinations with mānin
are predictions. Habitual's judgment scenes use three other qualities.
We reuse its right-member derivations before joining a new first member.
HiddenJoin concerns accompaniment, and SchoolEntry uses pāta with ña.
No aṭ, other kṛt competition, shifted neuter gender, aluk variants,
special names, accent, optional doubling or additional external contacts.
-/

namespace Panini.Whole.NightWord

open Batch Certified Derivation

inductive Noun where
  | night | cow
  deriving DecidableEq

def Noun.key : Noun → String
  | .night => "rātri" | .cow => "go"

inductive Reading where
  | locus | attributes (bearer : Nat) | other
  deriving DecidableEq

structure Input where
  noun : Noun
  token : Nat
  verb : Nat
  root : String
  actor : Nat
  reading : Reading
  links : List (Nat × Nat)
  finite : List Nat := []

inductive Affix where
  | ta | nini | khash
  deriving DecidableEq

def Affix.source : Affix → Catalog.Ref
  | .ta => ⟨3,2,16⟩ | .nini => ⟨3,2,82⟩ | .khash => ⟨3,2,83⟩

def Affix.key : Affix → String
  | .ta => "ṭa" | .nini => "ṇini" | .khash => "khaś"

def motion (x : Input) : AgentNouns.Frame :=
  {base := .root x.root, word := x.noun.key,
   link := if x.reading = .locus then .locus else .otherSup}

def opinion (x : Input) : RecurringActs.Frame :=
  {root := x.root, actor := x.actor, nominalId := x.token,
   u := match x.reading with
     | .attributes _ => .nominal x.noun.key .object .particular
     | _ => .bare
   propertyOf := match x.reading with
     | .attributes i => some i
     | _ => none}

/-- The general ṇini candidate is retained once even for self-attribution. -/
def grant (x : Input) (a : Affix) :=
  match a with
  | .ta => x.noun == Noun.night && AgentNouns.wander (AgentNouns.attach (motion x) a.key)
  | .nini => RecurringActs.think (RecurringActs.attach (opinion x) a.key)
  | .khash => RecurringActs.selfOpinion (RecurringActs.attach (opinion x) a.key)

def Walk (x : Input) := x.noun = .night ∧ x.reading = .locus ∧ x.root = "car"
def Think (x : Input) := x.root = "man IV" ∧ ∃ i, x.reading = .attributes i

def Ground (x : Input) : Affix → Prop
  | .ta => Walk x
  | .nini => Think x
  | .khash => x.root = "man IV" ∧ x.reading = .attributes x.actor

theorem grant_iff (x : Input) (a : Affix) : grant x a = true ↔ Ground x a := by
  have take (s) : RecurringActs.Takes (RecurringActs.attach (opinion x) s) s :=
    ⟨_,rfl,(RecurringActs.formation_iff ..).mpr rfl⟩
  cases a with
  | ta =>
    have ht : AgentNouns.Takes (AgentNouns.attach (motion x) "ṭa") "ṭa" :=
      ⟨_,rfl,(AgentNouns.formation_iff ..).mpr rfl⟩
    simp only [grant,Affix.key,Bool.and_eq_true,beq_iff_eq,AgentNouns.exactWander.iff_spec,
      AgentNouns.WanderSpec,ht,and_true,Ground,Walk]
    cases r : x.reading <;> simp [AgentNouns.Plain,AgentNouns.attach,motion,r]
  | nini =>
    simp only [grant,Affix.key,RecurringActs.exactThink.iff_spec,
      RecurringActs.ThinkSpec,take,and_true,Ground,Think]
    cases r : x.reading <;>
      simp [RecurringActs.Agent,RecurringActs.Nominal,RecurringActs.attach,
        RecurringActs.attachAs,opinion,r]
  | khash =>
    simp only [grant,Affix.key,RecurringActs.exactSelfOpinion.iff_spec,
      RecurringActs.SelfOpinionSpec,take,true_or,and_true,Ground]
    cases r : x.reading <;>
      simp [RecurringActs.Agent,RecurringActs.Nominal,RecurringActs.attach,
        RecurringActs.attachAs,opinion,r]

def mention (x : Input) (a : Affix) : ClassMarkers.Environment :=
  let w : ClassMarkers.Word :=
    ⟨x.token,x.noun.key,if x.reading = .locus then .seventh else .second⟩
  ⟨a.source,x.verb,[⟨.seventh,if grant x a then [w] else []⟩],x.links,("upapada",w)⟩

theorem scope (a : Affix) : Obligation.AfterHeading a.source := by
  apply (Obligation.inScope_iff _).mp
  cases a <;> rfl

-- connects: Panini.Certified.RecurringActs | Panini.Certified.ClassMarkers | designated | The bearer identity limits the set of grants whose locative term can designate this very dependent.
theorem designated (x : Input) (a : Affix) :
    ClassMarkers.designate (mention x a) = true ↔
      (x.token,x.verb) ∈ x.links ∧ Ground x a := by
  rw [ClassMarkers.exactUpapada.iff_spec]
  by_cases h : Ground x a <;> simp [ClassMarkers.Designate,mention,scope,grant_iff,h]

def governor (x : Input) (a : Affix) : Coordination.Governor :=
  ⟨⟨⟨⟨x.token,x.noun.key,none⟩,⟨x.verb,x.root,none⟩,x.links⟩,x.finite⟩,
    if ClassMarkers.designate (mention x a) then [(x.token,x.verb)] else []⟩

def plan (x : Input) := Coordination.Plan.join .tatpurusa [x.token,x.verb]

def Linked (x : Input) :=
  (x.token,x.verb) ∈ x.links ∧ x.token ≠ x.verb ∧
    x.token ∉ x.finite ∧ x.verb ∉ x.finite

def Licensed (x : Input) (a : Affix) := Linked x ∧ Ground x a
def Domain (x : Input) := Linked x ∧ (Walk x ∨ Think x)

-- connects: Panini.Certified.AgentNouns | Panini.Certified.Coordination | formation | The locus route and the two judgment routes fix the same nonfinite order, even with no realized right case.
theorem formation (x : Input) (a : Affix) (p : Coordination.Plan) :
    Coordination.regular ⟨governor x a,p⟩ = true ↔ Licensed x a ∧ p = plan x := by
  have edge : (x.token,x.verb) ∈ (governor x a).upapadaOf ↔
      (x.token,x.verb) ∈ x.links ∧ Ground x a := by
    simp [governor,designated]
  rw [Coordination.exactUpapada.iff_spec]
  change (Coordination.Compatible (governor x a).context ∧
    (x.token,x.verb) ∈ (governor x a).upapadaOf) ∧ p = plan x ↔ _
  rw [edge]
  constructor
  · rintro ⟨⟨⟨d,_,n,v⟩,e,h⟩,r⟩
    exact ⟨⟨⟨e,d,n,v⟩,h⟩,r⟩
  · rintro ⟨⟨⟨e,d,n,v⟩,h⟩,r⟩
    exact ⟨⟨⟨d,.inl e,n,v⟩,e,h⟩,r⟩

/-- The accusative of the judgment paraphrase is removed, just like the
locative in rātrau carati. The am considered below is a fresh augment. -/
def exposed (x : Input) (a : Affix) :=
  let c := Coordination.regular ⟨governor x a,plan x⟩
  let stem := Quantity.extended ⟨⟨[],[]⟩,x.token,.group (if c then some .tatpurusa else none)⟩
  RootChanges.internalLuk ⟨.sup (if x.reading = .locus then .seventh else .second) .sg,
    if stem then .pratipadika else .external,.luk⟩

-- connects: Panini.Certified.Coordination | Panini.Certified.RootChanges | exposed_iff | The ordered compound puts the left suP inside a stem exactly on successful formation.
theorem exposed_iff (x : Input) (a : Affix) : exposed x a = true ↔ Licensed x a := by
  by_cases h : Licensed x a <;>
    simp [exposed,RootChanges.exactInternal.iff_spec,RootChanges.internalSpec,
      Quantity.exactExtendedStem.iff_spec,Quantity.stem,formation,h]

/-! The same marked derivative supplies a pronounced right member and
a historical marker list. In particular cara and manya both end in a. -/

def taught : Affix → List B008.Phone
  | .ta => [.c (.stop .retroflex .voiceless),B008.oral .a]
  | .nini => Habitual.taught .nini
  | .khash => Habitual.taught .khash

def log (a : Affix) := Markers.parse (.affix false false) (taught a)
def marks (a : Affix) := (Markers.deleted (log a)).map fun p => Markers.spell [p]
def heard (a : Affix) := Markers.spell (Markers.audible (log a))

def right : Affix → String
  | .ta => "car" ++ heard .ta
  | .nini => Habitual.iast (Habitual.before (.judge .divadi)) ++ heard .nini
  | .khash => (Habitual.manya .divadi).headD ""

def Head : Affix → String
  | .ta => "cara" | .nini => "mānin" | .khash => "manya"

-- connects: Panini.Derivation.Habitual | Panini.Derivation.Markers | right_eq | The grade or the internal śyan contact belongs to the same taught suffix whose hidden kh will govern the other member.
theorem right_eq (a : Affix) : right a = Head a := by
  have sound (b : Affix) : heard b = Markers.spell (B008.surface (.affix false false) (taught b)) :=
    congrArg Markers.spell (Markers.accounting _ _).2.1
  cases a with
  | ta => rw [right,sound]; rfl
  | nini => rw [right,sound,(Habitual.hidden_class .divadi).2.2.2]; rfl
  | khash => rw [right,(Habitual.hidden_class .divadi).2.2.1]; rfl

theorem marked (a : Affix) : "kh" ∈ marks a ↔ a = .khash := by
  cases a <;> decide

def krt (a : Affix) :=
  let item : Obligation.Affix := ⟨a.key,a.source,false⟩
  Obligation.classify ⟨item,.krt,item⟩

theorem classified (a : Affix) : krt a = true :=
  (Obligation.exactKrt.iff_spec _).mpr ⟨⟨scope a,rfl⟩,rfl,rfl⟩

def nightOption (n : Noun) (a : Affix) (z : String) :=
  WordJoins.form "rātri" WordJoins.night "rātrim" true
    ⟨{left := n.key, right := right a, affixOfRight := a.key, markers := marks a,
      family := if krt a then .krt else .other},z⟩

-- connects: Panini.Certified.Obligation | Panini.Certified.WordJoins | optional_iff | A kṛt designation alone is insufficient for optional mum because the erased kh excludes one of the three derivatives.
theorem optional_iff (n : Noun) (a : Affix) (z : String) :
    nightOption n a z = true ↔
      n = .night ∧ a ≠ .khash ∧ (z = "rātrim" ∨ z = "rātri") := by
  rw [nightOption,WordJoins.exactNight.iff_spec]
  have h : n.key = "rātri" ↔ n = .night := by cases n <;> decide
  simp [WordJoins.Night,WordJoins.Allows,WordJoins.Inside,h,classified,marked,
    and_assoc,and_left_comm,and_comm]

def front : Noun → List Char
  | .night => ['r','A','t','r'] | .cow => ['g']

def last : Noun → Char
  | .night => 'i' | .cow => 'o'

def regular (n : Noun) (a : Affix) : WordJoins.Khit :=
  {init := front n,last := last n,itLetters := marks a,
   out := front n ++ [B147.shortSound (last n),'m']}

theorem obligatory_iff (n : Noun) (a : Affix) :
    WordJoins.mum (regular n a) = true ↔ a = .khash := by
  rw [WordJoins.exactMum.iff_spec]
  refine ⟨fun h => (marked a).mp h.1.2.1,?_⟩
  rintro rfl
  refine ⟨⟨⟨.tatpurusa,rfl⟩,(marked .khash).mpr rfl,rfl⟩,.inl ⟨B147.shortSound (last n),?_,rfl⟩⟩
  cases n <;> simp [WordJoins.Short,regular,last,B147.shortSound]

def special (n : Noun) (a : Affix) : NominalBases.Augment :=
  ⟨front n,last n,(marks a).map fun s => if s = "kh" then 'K' else ' ',
   front n ++ [last n,'a','m'],.accSing⟩

theorem exceptional_iff (n : Noun) (a : Affix) :
    NominalBases.am (special n a) = true ↔ n = .cow ∧ a = .khash := by
  rw [NominalBases.exactAm.iff_spec]
  have k : 'K' ∈ (special n a).suffixMarks ↔ a = .khash := by
    cases n <;> cases a <;> decide
  constructor
  · rintro ⟨m,_,h,_⟩
    refine ⟨?_,k.mp m⟩
    cases n with
    | cow => rfl
    | night => exact (h 'A' (by change 'A' ∈ ['r','A','t','r']; decide) (by decide)).elim
  · rintro ⟨rfl,rfl⟩
    refine ⟨by decide,by decide,?_,rfl,rfl⟩
    intro c h
    obtain rfl : c = 'g' := List.mem_singleton.mp h
    decide

def window (q : NominalBases.Augment) : Sandhi.Nominal :=
  {w := ⟨Sandhi.basic (if q.final = 'o' then .o else .i),Sandhi.basic .a,true,[Sandhi.aa]⟩,
   ending := if q.analogy = .accSing then .am else .other}

def contract (q : NominalBases.Augment) :=
  if Sandhi.accO (window q) then
    [Habitual.iast (String.mk (q.start ++ ['A'] ++ q.out.drop (q.start.length + 2)))]
  else []

-- connects: Panini.Certified.NominalBases | Panini.Certified.Sandhi | contraction | The monosyllabic am grant supplies the status needed to contract o and the new a while retaining the new m.
theorem contraction (n : Noun) (a : Affix) (h : NominalBases.am (special n a) = true) :
    contract (special n a) = ["gām"] := by
  obtain ⟨rfl,rfl⟩ := (exceptional_iff ..).mp h
  have acc : Sandhi.accO (window (special .cow .khash)) = true :=
    (Sandhi.exactAccusativeO.iff_spec _).mpr ⟨rfl,rfl,rfl,.inl rfl,rfl⟩
  rw [contract,if_pos acc]
  rfl

def lefts (n : Noun) (a : Affix) :=
  if NominalBases.am (special n a) then contract (special n a)
  else if WordJoins.mum (regular n a) then [Habitual.iast (String.mk (regular n a).out)]
  else if n = .night then ["rātri","rātrim"].filter (nightOption n a)
  else [n.key]

-- connects: Panini.Certified.NominalBases | Panini.Certified.WordJoins | priority | Two khit inputs meet the ordinary mum test but only go supplies an overriding am. Non-khit rātri offers both first members.
theorem priority (n : Noun) (a : Affix) :
    lefts n a = if a = .khash then [if n = .cow then "gām" else "rātrim"]
      else if n = .night then ["rātri","rātrim"] else ["go"] := by
  by_cases h : NominalBases.am (special n a) = true
  · rw [lefts,if_pos h,contraction n a h]
    obtain ⟨rfl,rfl⟩ := (exceptional_iff ..).mp h
    rfl
  rw [lefts,if_neg h]
  rw [exceptional_iff] at h
  cases n <;> cases a <;>
    simp [obligatory_iff,List.filter_cons,optional_iff,Noun.key] at h ⊢
  rfl

/-! Use TimeEdge's general enumerator. Its printer has no palatal
entry, so extend the printer before taking the c contact. -/

def printNasal : B200.Segment → String
  | .bare .«ñ» => "ñ"
  | z => Repetition.nasalText z

def sounds (v : String) :=
  match v.toList.head? with
  | some 'c' => (Repetition.normalized .c).map printNasal
  | some 'm' => (Repetition.normalized .m).map printNasal
  | _ => []

def nasalLetter : Affix → String
  | .ta => "ñ" | _ => "m"

-- connects: Panini.Whole.TimeEdge | Panini.Whole.CommandEdge | sounds_eq | Test the actual c or m onset of the derived right member before printing the two nasal alternatives.
theorem sounds_eq (a : Affix) : sounds (right a) = ["ṃ",nasalLetter a] := by
  have ok (sym : Sound) (t : B200.Segment) (m : Sibilants.FinalMSpec (Meal.nasal sym))
      (p : Consonants.NasalPartner sym t) :
      Oblation.nasal sym .anusvara = true ∧ Oblation.nasal sym t = true :=
    ⟨(Oblation.nasal_iff ..).mpr ⟨m,rfl,rfl,rfl,t,p,.head _⟩,
     (Oblation.nasal_iff ..).mpr ⟨m,rfl,rfl,rfl,t,p,.tail _ (.head _)⟩⟩
  have c := ok .c (.bare .«ñ») ((Sibilants.exactFinalM.iff_spec _).mp rfl)
    (.inr (.inl ⟨by decide,rfl⟩))
  have m := ok .m (.bare .m) ((Sibilants.exactFinalM.iff_spec _).mp rfl)
    (.inr (.inr (.inr (.inr (.inl ⟨by decide,rfl⟩)))))
  have cp : Repetition.normalized .c = [.anusvara,.bare .«ñ»] := by
    change [B200.Segment.anusvara,.bare .«ñ»].filter (Oblation.nasal .c) = _
    simp [c.1,c.2]
  have mp : Repetition.normalized .m = [.anusvara,.bare .m] := by
    change [B200.Segment.anusvara,.bare .m].filter (Oblation.nasal .m) = _
    simp [m.1,m.2]
  rw [right_eq]
  cases a with
  | ta =>
    change (Repetition.normalized .c).map printNasal = _
    rw [cp]; rfl
  | nini | khash =>
    change (Repetition.normalized .m).map printNasal = _
    rw [mp]; rfl

def contact (l r : String) : List String :=
  if l.data.getLast? = some 'm' then
    (sounds r).map fun z => l.dropRight 1 ++ z ++ r
  else [l ++ r]

/-- A criterion on the input evidence and an analysed output. It uses
neither the proposed compound, the deleted markers nor any local tests. -/
def First (n : Noun) (a : Affix) (l : String) :=
  if a = .khash then l = (if n = .night then "rātrim" else "gām")
  else l = n.key ∨ (n = .night ∧ l = "rātrim")

def Written (a : Affix) (l w : String) :=
  if l.data.getLast? = some 'm' then
    w = l.dropRight 1 ++ "ṃ" ++ Head a ∨
    w = l.dropRight 1 ++ nasalLetter a ++ Head a
  else w = l ++ Head a

theorem first_iff (n : Noun) (a : Affix) (l : String) :
    l ∈ lefts n a ↔ First n a l := by
  rw [priority]
  cases n <;> cases a <;> simp [First,Noun.key]

theorem written_iff (a : Affix) (l w : String) :
    w ∈ contact l (right a) ↔ Written a l w := by
  by_cases h : l.data.getLast? = some 'm'
  · rw [contact,if_pos h,sounds_eq,right_eq]
    simp [Written,h]
  · simp [contact,h,Written,right_eq]

abbrev Trace := Affix × String

def derive (n : Noun) (a : Affix) : List (Trace × String) :=
  (lefts n a).flatMap fun l => (contact l (right a)).map fun w => ((a,l),w)

def branch (x : Input) (a : Affix) :=
  if exposed x a then derive x.noun a else []

def run (x : Input) := [Affix.ta,.nini,.khash].flatMap (branch x)

def ReadingOf (x : Input) (t : Trace) (w : String) :=
  Licensed x t.1 ∧ First x.noun t.1 t.2 ∧ Written t.1 t.2 w

-- connects: Panini.Certified.RecurringActs | Panini.Certified.WordJoins | run_iff | Self-attribution opens the compulsory nasal branch while leaving the optional rātri branch of ṇini intact.
-- connects: Panini.Certified.Coordination | Panini.Certified.NominalBases | run_iff | A single authorized compound carries go through am and the nasal contact without reusing the original accusative.
theorem run_iff (x : Input) (t : Trace) (w : String) : (t,w) ∈ run x ↔ ReadingOf x t w := by
  obtain ⟨a,l⟩ := t
  rw [run,List.mem_flatMap]
  constructor
  · rintro ⟨b,_,h⟩
    unfold branch at h
    split at h
    · rename_i p
      rw [derive,List.mem_flatMap] at h
      obtain ⟨z,hz,q⟩ := h
      rw [List.mem_map] at q
      obtain ⟨v,hv,e⟩ := q
      cases e
      exact ⟨(exposed_iff ..).mp p,(first_iff ..).mp hz,(written_iff ..).mp hv⟩
    · contradiction
  · rintro ⟨h,f,c⟩
    refine ⟨a,by cases a <;> decide,?_⟩
    rw [branch,if_pos ((exposed_iff x a).mpr h),derive,List.mem_flatMap]
    exact ⟨l,(first_iff ..).mpr f,List.mem_map.mpr ⟨w,(written_iff ..).mpr c,rfl⟩⟩

/-- No admitted suffix gets stuck, even with the stronger am demand. -/
theorem continues (x : Input) (a : Affix) :
    Licensed x a ↔ ∃ l w, ((a,l),w) ∈ run x := by
  constructor
  · intro h
    have e : ∃ l, First x.noun a l := by
      by_cases k : a = .khash
      · exact ⟨_,by rw [First,if_pos k]⟩
      · exact ⟨x.noun.key,by simp [First,k]⟩
    obtain ⟨l,f⟩ := e
    refine ⟨l,?_⟩
    by_cases b : l.data.getLast? = some 'm'
    · exact ⟨l.dropRight 1 ++ "ṃ" ++ Head a,
        (run_iff ..).mpr ⟨h,f,by simp [Written,b]⟩⟩
    · exact ⟨l ++ Head a,(run_iff ..).mpr ⟨h,f,by simp [Written,b]⟩⟩
  · rintro ⟨l,w,h⟩
    exact ((run_iff ..).mp h).1

theorem progress (x : Input) : Domain x ↔ ∃ t w, ReadingOf x t w := by
  constructor
  · rintro ⟨d,g⟩
    have e : ∃ a, Licensed x a :=
      g.elim (fun h => ⟨.ta,d,h⟩) (fun h => ⟨.nini,d,h⟩)
    obtain ⟨a,h⟩ := e
    obtain ⟨l,w,m⟩ := (continues ..).mp h
    exact ⟨(a,l),w,(run_iff ..).mp m⟩
  · rintro ⟨⟨a,l⟩,w,⟨d,g⟩,_⟩
    refine ⟨d,?_⟩
    cases a with
    | ta => exact .inl g
    | nini => exact .inr g
    | khash => exact .inr ⟨g.1,x.actor,g.2⟩

def grammar : Pass Input Trace String := ⟨Domain,ReadingOf,run,run_iff,progress⟩

theorem outputs_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Linked x ∧
      ∃ a l, Ground x a ∧ First x.noun a l ∧ Written a l w := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨⟨a,l⟩,⟨d,g⟩,f,c⟩
    exact ⟨d,a,l,g,f,c⟩
  · rintro ⟨d,a,l,g,f,c⟩
    exact ⟨(a,l),⟨d,g⟩,f,c⟩

/-- The two possible right members of manyate contribute at most
three plus two surfaces. The walking reading cannot co-occur. All
list scans are structural on the supplied lists or fixed citations. -/
theorem bound (x : Input) : (run x).length ≤ 5 := by
  have length (a : Affix) :
      (branch x a).length ≤ (if a = .khash then 2 else 3) := by
    unfold branch
    split
    · rw [derive,priority,right_eq]
      generalize x.noun = n
      cases n <;> cases a <;> decide
    · simp
  have lt := length .ta
  have ln := length .nini
  have lk := length .khash
  simp only [reduceCtorEq,if_false,if_true] at lt ln lk
  simp only [run,List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_nil]
  by_cases h : x.root = "car"
  · have ne : x.root ≠ "man IV" := by rw [h]; decide
    have n : branch x .nini = [] := by simp [branch,exposed_iff,Licensed,Ground,Think,ne]
    rw [n,List.length_nil]
    omega
  · have t : branch x .ta = [] := by simp [branch,exposed_iff,Licensed,Ground,Walk,h]
    rw [t,List.length_nil]
    omega

def walk : Input :=
  {noun := .night,token := 4,verb := 7,root := "car",actor := 2,
   reading := .locus,links := [(4,7)]}

def judge : Input :=
  {walk with root := "man IV", reading := .attributes 2}

theorem contrasts :
    grammar.outputs walk = ["rātricara","rātriṃcara","rātriñcara"] ∧
    grammar.outputs judge =
      ["rātrimānin","rātriṃmānin","rātrimmānin","rātriṃmanya","rātrimmanya"] ∧
    grammar.outputs {judge with noun := .cow} = ["gomānin","gāṃmanya","gāmmanya"] ∧
    grammar.outputs {judge with actor := 3} = ["rātrimānin","rātriṃmānin","rātrimmānin"] := by
  decide

theorem controls :
    "rātrimanya" ∉ grammar.outputs judge ∧
    "gummanya" ∉ grammar.outputs {judge with noun := .cow} ∧
    grammar.outputs {judge with root := "man VIII"} = [] ∧
    grammar.outputs {walk with reading := .other} = [] ∧
    grammar.outputs {walk with links := [(7,4)]} = [] ∧
    grammar.outputs {walk with finite := [7]} = [] := by
  decide

end Panini.Whole.NightWord
