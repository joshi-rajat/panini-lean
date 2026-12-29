import Panini.RuleExact
import Panini.Batch.B017
import Panini.Batch.B018

/-!
# Designations and agreement at the end of 1.4

Numbers in the certificates follow the pinned sūtra text. In the linked
Sanskrit Documents edition the *file* index here is one lower than the
number in the Kāśikā heading. We matched the Sanskrit incipit in each
case. The proof concerns the local output, prior to spelling changes.

### The ordered affixes

Use B018's positions of 3.4.78 and 4.1.2, zero based, with distinct slots
even for homophones. The two nonfinite pairs in B017 are the l substitutes
in this reading of 1.4.99–100. A similar sounding suffix not substituting
for l (for instance cānaś) belongs to the other input class. The two pada
certificates concern the effective designations after the explicit exception.
-/

namespace Panini.Certified.Person

open Panini.Batch
open B018 (Ting Sup Vacana Triplet Affix selectTing selectSup classify)

abbrev Who := B018.Person

inductive Occurrence where
  | la (s : B017.LaSubstitute)
  | other (citation : String)
  deriving DecidableEq, Repr

def pada (want : B017.Pada) : Occurrence → Bool
  | .la s => B017.pada s == want
  | .other _ => false

def parasmai : Occurrence → Prop
  | .la (.ting i) => ∃ h n, i = selectTing .parasmai h n
  | x => x = .la .satr ∨ x = .la .kvasu

def atmane : Occurrence → Prop
  | .la (.ting i) => ∃ h n, i = selectTing .atmane h n
  | x => x = .la .sanac ∨ x = .la .kanac

theorem reconstruct (i : Ting) :
    selectTing (B018.padaAt i) (B018.personAt i) (B018.numberAt i.val) = i := by
  revert i
  decide

theorem firstNine (i : Ting) :
    B017.pada (.ting i) = .parasmai ↔ ∃ h n, i = selectTing .parasmai h n := by
  constructor
  · intro h
    have hp : B018.padaAt i = .parasmai := by
      simp [B017.pada] at h
      simp [B018.padaAt, h]
    exact ⟨_, _, hp ▸ (reconstruct i).symm⟩
  · rintro ⟨p,n,rfl⟩
    cases p <;> cases n <;> decide

theorem secondNine (i : Ting) :
    B017.pada (.ting i) = .atmane ↔ ∃ h n, i = selectTing .atmane h n := by
  constructor
  · intro h
    have hp : B018.padaAt i = .atmane := by
      simp [B017.pada] at h
      simp [B018.padaAt, h]
    exact ⟨_, _, hp ▸ (reconstruct i).symm⟩
  · rintro ⟨p,n,rfl⟩
    cases p <;> cases n <;> decide

-- coverage: 1.4.99 | exactParasmai | The surviving default class consists of the first three tiṅ triplets plus śatṛ and kvasu.
-- reading: 1.4.99 | exactParasmai | Kāśikā on laḥ parasmaipadam after the taṅ and āna override | Original l substitution and affix occurrence, other origins explicitly excluded | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.98.htm
-- connects: Panini.Batch.B017 | Panini.Batch.B018 | exactParasmai | The default after override agrees with the inverse person-number index on both finite series.
theorem exactParasmai : RuleExact "1.4.99" (pada .parasmai) parasmai := by
  refine ⟨?_, ⟨.la .kvasu, rfl⟩, ⟨.la .kanac, rfl⟩⟩
  rintro (s | c)
  · cases s with
    | ting i => simpa [pada, parasmai] using firstNine i
    | _ => simp [pada, parasmai, B017.pada]
  · simp [pada, parasmai]

-- coverage: 1.4.100 | exactAtmane | The second three tiṅ triplets and just the two āna substitutes of l receive ātmanepada.
-- reading: 1.4.100 | exactAtmane | Kāśikā on taṅānāv ātmanepadam taking āna as śānac and kānac | Affix identity and original l substitution, including non-l contrasts | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.99.htm
-- connects: Panini.Batch.B017 | Panini.Batch.B018 | exactAtmane | Characterize the nine taṅ slots by reconstruction from all three persons and numbers.
theorem exactAtmane : RuleExact "1.4.100" (pada .atmane) atmane := by
  refine ⟨?_, ⟨.la .sanac, rfl⟩, ⟨.other "cānaś", rfl⟩⟩
  rintro (s | c)
  · cases s with
    | ting i => simpa [pada, atmane] using secondNine i
    | _ => simp [pada, atmane, B017.pada]
  · simp [pada, atmane]

def personRun (q : Ting × Who) := B018.personAt q.1 == q.2
def personSpec (q : Ting × Who) : Prop := ∃ p n, q.1 = selectTing p q.2 n

-- coverage: 1.4.101 | exactPerson | Assign the person of each tiṅ occurrence by its triplet with a fresh start for the second pada.
-- reading: 1.4.101 | exactPerson | Kāśikā on tiṅas trīṇi trīṇi with three triplets per pada | One of all eighteen ordered tiṅ occurrences and any proposed person | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.100.htm
theorem exactPerson : RuleExact "1.4.101" personRun personSpec := by
  refine ⟨?_, ⟨(9, .prathama), rfl⟩, ⟨(9, .uttama), rfl⟩⟩
  rintro ⟨i,h⟩
  simp only [personRun, personSpec, beq_iff_eq]
  constructor
  · rintro rfl
    exact ⟨_, _, (reconstruct i).symm⟩
  · rintro ⟨p,n,rfl⟩
    exact B018.personTriplets p h n

def numberRun {n : Nat} (q : Fin n × Vacana) := B018.numberAt q.1.val == q.2
def verbalSpec (q : Ting × Vacana) : Prop := ∃ p h, q.1 = selectTing p h q.2
def nominalSpec (q : Sup × Vacana) : Prop := ∃ c, q.1 = selectSup c q.2

-- coverage: 1.4.102 | exactVerbalNumber | Give each individual tiṅ its number in the six successive triplets.
-- reading: 1.4.102 | exactVerbalNumber | Laghusiddhāntakaumudī on tāny ekavacana restoring the order within each person | Any tiṅ occurrence and proposed singular, dual or plural label | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.101.htm
theorem exactVerbalNumber : RuleExact "1.4.102" numberRun verbalSpec := by
  refine ⟨?_, ⟨(17, .bahu), rfl⟩, ⟨(17, .dvi), rfl⟩⟩
  rintro ⟨i,v⟩
  simp only [numberRun, verbalSpec, beq_iff_eq]
  constructor
  · rintro rfl
    exact ⟨_, _, (reconstruct i).symm⟩
  · rintro ⟨p,h,rfl⟩
    exact B018.verbalColumns p h v

-- coverage: 1.4.103 | exactNominalNumber | Classify every sup occurrence, including repeated spellings, by its position within a case triplet.
-- reading: 1.4.103 | exactNominalNumber | Kāśikā on supaḥ inheriting the three individual number labels | Ordered sup occurrence and any proposed number | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.102.htm
theorem exactNominalNumber : RuleExact "1.4.103" numberRun nominalSpec := by
  refine ⟨?_, ⟨(19, .dvi), rfl⟩, ⟨(19, .bahu), rfl⟩⟩
  rintro ⟨i,v⟩
  simp only [numberRun, nominalSpec, beq_iff_eq]
  constructor
  · rintro rfl
    refine ⟨B018.caseAt i, ?_⟩
    revert i
    decide
  · rintro ⟨c,rfl⟩
    exact (B018.nominalColumns c v).2

/-- A proposed vibhakti is an ordered list of original occurrences.
The algorithm checks the three numbers while retaining the labels from
101–103, and checks identity of row, including the verbal series. -/
def triad : List Affix → Bool
  | [x,y,z] =>
    match classify x with
    | some (t,.eka) => classify y == some (t,.dvi) && classify z == some (t,.bahu)
    | _ => false
  | _ => false

def vibhakti (xs : List Affix) : Prop :=
  ∃ t : Triplet, xs = [t.member .eka, t.member .dvi, t.member .bahu]

theorem readOff {a : Affix} {t : Triplet} {n : Vacana}
    (h : classify a = some (t,n)) : a = t.member n := by
  have e := B018.vibhaktiRoundTrip a
  rw [h] at e
  cases a <;> simp_all [classify] <;> exact Eq.symm e

theorem triadSound (xs : List Affix) (h : triad xs = true) : vibhakti xs := by
  unfold triad at h
  split at h
  · rename_i x y z
    split at h
    · rename_i t eq
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨t, by rw [readOff eq, readOff h.1, readOff h.2]⟩
    · contradiction
  · contradiction

-- coverage: 1.4.104 | exactVibhakti | Exactly the six verbal and seven nominal triplets receive the additional name vibhakti.
-- reading: 1.4.104 | exactVibhakti | Kāśikā on vibhaktiś ca retaining both sup and tiṅ and the three-at-a-time condition | Proposed ordered sequence of affix occurrences from the two inventories, with nonfinite controls | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.103.htm
theorem exactVibhakti : RuleExact "1.4.104" triad vibhakti := by
  refine ⟨fun xs => ⟨triadSound xs, ?_⟩, ⟨[.sup 3, .sup 4, .sup 5], rfl⟩,
    ⟨[.ting 0, .ting 10, .ting 2], rfl⟩⟩
  rintro ⟨t,rfl⟩
  simp [triad, B018.classifyMember]

/-!
### Computing agreement

One verbal ending can express more than one participant. An occurrence
of an associate has both a referent and a kāraka index. A match requires
both. The list of expressed pairs represents the analysis of the verb's
ending, not necessarily the agent. The associates are syntactically
related upapadas. Distances in intervening words and pronunciation can
vary independently. The Nyāsa on asmad (1.4.107) gives priority to uttama
in joint predication of you and me. With separate predicates, make two
queries instead. No discourse inference or coordination parsing is assumed.

The paired input is an action quoted with an attendant verb. In the
Bālamanoramā and Nyāsa reading of 1.4.106 the exchange operates on
otherwise first-person (uttama) action and second-person (madhyama)
thinking. The śyan citation separates divādi man from tanādi man.
The series of each verb and the ordinary number of each participant
group are supplied independently. Only the attendant's number is forced.
-/

open B018 (Stem Realization)

structure Associate where
  stem : Stem
  entity : Nat
  role : Nat
  presence : Realization
  gap : Nat

structure Verb where
  expressed : List (Nat × Nat)
  associates : List Associate
  series : B018.Pada
  count : Vacana

def hasStem (v : Verb) (s : Stem) : Bool :=
  v.associates.any fun a =>
    a.stem == s && v.expressed.any fun x => x.1 == a.entity && x.2 == a.role

def Linked (v : Verb) (s : Stem) : Prop :=
  ∃ a ∈ v.associates, a.stem = s ∧ (a.entity, a.role) ∈ v.expressed

theorem linked_iff (v : Verb) (s : Stem) : hasStem v s ↔ Linked v s := by
  simp only [hasStem, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Linked]
  constructor
  · rintro ⟨a,h,e,⟨x,y⟩,h',rfl,rfl⟩
    exact ⟨a,h,e,h'⟩
  · rintro ⟨a,h,e,h'⟩
    exact ⟨a,h,e,_,h',rfl,rfl⟩

def usual (v : Verb) : Who :=
  if hasStem v .asmad then .uttama
  else if hasStem v .yusmad then .madhyama
  else .prathama

theorem speaker (v : Verb) : usual v = .uttama ↔ Linked v .asmad := by
  simp only [usual, ← linked_iff]
  cases hasStem v .asmad <;> cases hasStem v .yusmad <;> decide

theorem addressed (v : Verb) :
    usual v = .madhyama ↔ Linked v .yusmad ∧ ¬ Linked v .asmad := by
  simp only [usual, ← linked_iff]
  split <;> simp_all

theorem remainder (v : Verb) :
    usual v = .prathama ↔ ¬ Linked v .yusmad ∧ ¬ Linked v .asmad := by
  simp only [usual, ← linked_iff]
  split <;> simp_all

inductive Attendant where
  | manDivadi | manTanadi | other
  deriving DecidableEq, Repr

inductive Force where
  | teasing | other
  deriving DecidableEq, Repr

structure Pair where
  action : Verb
  attendant : Verb
  verb : Attendant
  force : Force

def exchange (p : Pair) : Bool :=
  p.force == .teasing && p.verb == .manDivadi &&
  usual p.action == .uttama && usual p.attendant == .madhyama

def Teasing (p : Pair) : Prop :=
  p.force = .teasing ∧ p.verb = .manDivadi ∧ Linked p.action .asmad ∧
  Linked p.attendant .yusmad ∧ ¬ Linked p.attendant .asmad

theorem exchange_iff (p : Pair) : exchange p ↔ Teasing p := by
  simp [exchange, speaker, addressed, Teasing, and_assoc]

inductive Position where
  | single (v : Verb)
  | quoted (p : Pair)
  | attending (p : Pair)

def Position.verb : Position → Verb
  | .single v => v
  | .quoted p => p.action
  | .attending p => p.attendant

def Position.blocked : Position → Bool
  | .single _ => false
  | .quoted p | .attending p => exchange p

def Ordinary : Position → Prop
  | .single _ => True
  | .quoted p | .attending p => ¬ Teasing p

theorem ordinary_iff (x : Position) : (!x.blocked) = true ↔ Ordinary x := by
  cases x <;> simp [Position.blocked, Ordinary, ← exchange_iff]

/-- Read the outputs by classification of any proposed tiṅ occurrence.
The executable procedure constructs an occurrence from the inputs. -/
def Matches (i : Ting) (v : Verb) (h : Who) (n : Vacana) : Prop :=
  classify (.ting i) = some (.verbal v.series h,n)

theorem matches_iff (v : Verb) (i : Ting) (h : Who) (n : Vacana) :
    i = selectTing v.series h n ↔ Matches i v h n := by
  constructor
  · rintro rfl
    exact B018.classifyVerbal _ _ _
  · intro hi
    have e := readOff hi
    exact Affix.ting.inj e

abbrev Question := Position × Ting

def ordinaryRun (h : Who) (q : Question) : Bool :=
  let v := q.1.verb
  !q.1.blocked && usual v == h && q.2 == selectTing v.series h v.count

theorem ordinaryRun_iff (h : Who) (x : Position) (i : Ting) :
    ordinaryRun h (x,i) ↔ Ordinary x ∧ usual x.verb = h ∧ Matches i x.verb h x.verb.count := by
  simp only [ordinaryRun, Bool.and_eq_true, ordinary_iff, beq_iff_eq, matches_iff, and_assoc]

def secondSpec (q : Question) : Prop :=
  let v := q.1.verb
  Ordinary q.1 ∧ Linked v .yusmad ∧ ¬ Linked v .asmad ∧ Matches q.2 v .madhyama v.count

def firstSpec (q : Question) : Prop :=
  let v := q.1.verb
  Ordinary q.1 ∧ Linked v .asmad ∧ Matches q.2 v .uttama v.count

def thirdSpec (q : Question) : Prop :=
  let v := q.1.verb
  Ordinary q.1 ∧ ¬ Linked v .yusmad ∧ ¬ Linked v .asmad ∧ Matches q.2 v .prathama v.count

def teaseRun (q : Pair × Ting × Ting) : Bool :=
  let p := q.1
  exchange p && q.2.1 == selectTing p.action.series .madhyama p.action.count &&
    q.2.2 == selectTing p.attendant.series .uttama .eka

def teaseSpec (q : Pair × Ting × Ting) : Prop :=
  Teasing q.1 ∧ Matches q.2.1 q.1.action .madhyama q.1.action.count ∧
    Matches q.2.2 q.1.attendant .uttama .eka

private def you : Verb := ⟨[(5,0)], [⟨.yusmad,5,0,.understood,0⟩], .atmane, .bahu⟩
private def i : Verb := ⟨[(8,0)], [⟨.asmad,8,0,.spoken,2⟩], .parasmai, .eka⟩
private def both : Verb :=
  ⟨[(5,0),(8,0)], you.associates ++ i.associates, .parasmai, .dvi⟩
private def differentRole : Verb := {you with expressed := [(5,1)]}
private def mock : Pair := ⟨i, you, .manDivadi, .teasing⟩

-- coverage: 1.4.105 | exactSecond | Compute the effective ordinary madhyama ending for a matched yuṣmad in either series and all numbers, including silent and distant associates.
-- reading: 1.4.105 | exactSecond | Kāśikā on yuṣmady upapade with equal referent and kāraka, excluding the exchange and joint asmad precedence | Syntactic associates with overt or understood status, expressed role pairs, series, count and proposed tiṅ | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.104.htm
theorem exactSecond : RuleExact "1.4.105" (ordinaryRun .madhyama) secondSpec := by
  refine ⟨?_, ⟨(.single you,14), rfl⟩, ⟨(.single both,4), rfl⟩⟩
  rintro ⟨x,j⟩
  simp [ordinaryRun_iff, secondSpec, addressed, and_assoc]

-- coverage: 1.4.106 | exactTeasing | Give the quoted action madhyama preserving number, and the attendant divādi man uttama singular even for multiple thinkers.
-- reading: 1.4.106 | exactTeasing | Nyāsa and Bālamanoramā on prahāse ca, exchanging ordinary uttama and madhyama in mockery and excluding tanādi man | Linked quote and attendant with lexical class, force, two ordinary agreement inputs and proposed pair of tiṅ slots | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.105.htm
theorem exactTeasing : RuleExact "1.4.106" teaseRun teaseSpec := by
  refine ⟨?_, ⟨(mock,3,15), rfl⟩, ⟨({mock with verb := .manTanadi},3,15), rfl⟩⟩
  rintro ⟨p,j,k⟩
  simp only [teaseRun, Bool.and_eq_true, beq_iff_eq, exchange_iff, matches_iff,
    teaseSpec, and_assoc]

-- coverage: 1.4.107 | exactFirst | Compute the ordinary uttama ending when asmad matches, including joint predication with yuṣmad.
-- reading: 1.4.107 | exactFirst | Kāśikā and Nyāsa on asmady uttamaḥ, with priority in shared predication and the separate teasing construction excluded | Associated words, expressed entities and roles, series, number, construction and proposed tiṅ | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.106.htm
theorem exactFirst : RuleExact "1.4.107" (ordinaryRun .uttama) firstSpec := by
  refine ⟨?_, ⟨(.single both,7), rfl⟩, ⟨(.quoted mock,6), rfl⟩⟩
  rintro ⟨x,j⟩
  simp [ordinaryRun_iff, firstSpec, speaker]

-- coverage: 1.4.108 | exactThird | Compute prathama exactly outside the two personal domains, testing all associates and allowing no overt controller.
-- reading: 1.4.108 | exactThird | Kāśikā on śeṣe prathamaḥ with the ordinary residue defined by lack of matching yuṣmad and asmad | Full associate list, expressed entities and roles, series, count, construction and proposed tiṅ | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.107.htm
theorem exactThird : RuleExact "1.4.108" (ordinaryRun .prathama) thirdSpec := by
  refine ⟨?_, ⟨(.single differentRole,11), rfl⟩, ⟨(.single you,11), rfl⟩⟩
  rintro ⟨x,j⟩
  simp [ordinaryRun_iff, thirdSpec, remainder, and_assoc]

example : teaseRun (mock,3,17) = false ∧
    ordinaryRun .madhyama (.attending mock,14) = false ∧
    ordinaryRun .uttama (.single i,6) = true := by decide

/-!
### Phonic contact and rest

The Kāśikā gives a half-mātrā interval for closest contact. One utterance
is a sequence of consecutive sound events between rests. We allow an
arbitrary even number of clock ticks per mātrā, so every rational timing
of finitely many sounds can be represented after rescaling. No threshold
for converting audio to utterances is assumed. For virāma take the
instrumental etymology in the Kāśikā and Nyāsa, assigning the designation
to the final sound at which one stops. The alternative designating the
absence of sound is not used here.
-/

structure Contact where
  scale : Nat
  events : List B018.Segment
  index : Nat

def junction (q : Contact) : Option B018.Junction :=
  match q.events.drop q.index with
  | [] => none
  | _ :: [] => some .avasana
  | a :: b :: _ =>
    if a.onset + a.duration + (q.scale+1) = b.onset then some .samhita else none

def closeRun (q : Contact) := junction q == some .samhita
def stopRun (q : Contact) := junction q == some .avasana

def closeSpec (q : Contact) : Prop :=
  ∃ pre : List B018.Segment, ∃ a b tail, pre.length = q.index ∧
    q.events = pre ++ a :: b :: tail ∧
    2 * b.onset = 2 * (a.onset + a.duration) + (2*q.scale+2)

def stopSpec (q : Contact) : Prop := q.events.length = q.index + 1

private def sounds : List B018.Segment := [⟨"i",0,6⟩, ⟨"a",9,6⟩]

-- coverage: 1.4.109 | exactContact | Classify the queried junction as saṃhitā exactly for two successive sounds separated by half a mātrā.
-- reading: 1.4.109 | exactContact | Kāśikā on paraḥ saṃnikarṣaḥ taking maximal proximity as the half-mātrā interval | Consecutive sound events within an utterance, zero-based index and arbitrary even clock resolution | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.108.htm
theorem exactContact : RuleExact "1.4.109" closeRun closeSpec := by
  refine ⟨?_, ⟨⟨2,sounds,0⟩, rfl⟩, ⟨⟨3,sounds,0⟩, rfl⟩⟩
  rintro ⟨k,xs,n⟩
  simp only [closeRun, junction, beq_iff_eq, closeSpec]
  constructor
  · intro h
    cases he : xs.drop n with
    | nil => simp [he] at h
    | cons a tail =>
      cases tail with
      | nil => simp [he] at h
      | cons b t =>
        simp [he] at h
        have hl := congrArg List.length he
        simp at hl
        refine ⟨xs.take n, a, b, t, by rw [List.length_take]; omega, ?_, by omega⟩
        rw [← he, List.take_append_drop]
  · rintro ⟨pre,a,b,t,rfl,rfl,h⟩
    have h' : a.onset + a.duration + (k+1) = b.onset := by omega
    simp [h']

-- coverage: 1.4.110 | exactRest | Designate the final sound at a cessation of speech, excluding all internal and missing positions.
-- reading: 1.4.110 | exactRest | Kāśikā and Nyāsa on virāmo 'vasānam, taking virāma as the sound with which one stops | Sequence delimited by actual speech rests and an arbitrary queried sound index | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.109.htm
theorem exactRest : RuleExact "1.4.110" stopRun stopSpec := by
  refine ⟨?_, ⟨⟨2,sounds,1⟩, rfl⟩, ⟨⟨2,sounds,0⟩, rfl⟩⟩
  rintro ⟨k,xs,n⟩
  simp only [stopRun, junction, beq_iff_eq, stopSpec]
  cases he : xs.drop n with
  | nil =>
    have hl := congrArg List.length he
    simp at hl
    simp
    omega
  | cons a tail =>
    cases tail with
    | nil =>
      have hl := congrArg List.length he
      simp at hl
      simp
      omega
    | cons b t =>
      have hl := congrArg List.length he
      simp at hl
      have hn : xs.length ≠ n + 1 := by omega
      simp [hn]

/-!
### Karmapravacanīya, 1.4.84–98

The heading of 1.4.83 gives the new designation, and the nipāta heading
also contributes through api, stopping before adhīśvare. See Kāśikā at
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.82.htm
and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.56.htm .
These are the labels contributed by this step in fixed order. Earlier
independent nipāta status is outside the list. Taking the KP designation
displaces competing gati/upasarga treatment. Withholding the designation
in 98 contributes no labels and leaves prior rules operative.

One analysis is considered at a time. The eleven particle keys of B017
are disambiguated lexical occurrences. None covers all other entries.
The input frame represents the sense independently of the chosen word.
Rank and measure use ordinal codes of the compared values on a common
scale. Only their order matters, so arbitrarily close degrees are
representable. Association denotes the sense of saha per Nyāsa, and a
causal sign is an actual cause as distinct from an identifying landmark.
The performance fields distinguish praising the action from continuing
it after completion. Extra steps count any further activity. The five
api readings are ellipsis of another word's sense, an extraordinary
capability, permission at will, censure and conjunction.
-/

open B017 (Particle Frame)

inductive Label where
  | nipata | kp | gati | upasarga
  deriving DecidableEq, Repr

structure Use where
  particle : Option Particle
  frame : Frame
  proposed : List Label

inductive Clause where
  | cause | withSense | lower | upa | excluding | boundary | four | three
  | replacing | redundant | approving | excess | api | authority | appointment
  deriving DecidableEq, Repr

/-- Attribute the candidates from the shared meaning-first selector
to the local prescription. 97 is the general step and 98 separately
tests the alternatives under the more specific construction. -/
def route (p : Particle) : Frame → List Clause
  | .causalSign => [.cause]
  | .association => [.withSense]
  | .rank .. => if p == .anu then [.lower] else [.upa]
  | .measure .. => [.upa]
  | .exclusion => [.excluding]
  | .limit _ => [.boundary]
  | .reference _ => if p == .abhi then [.three] else [.four]
  | .exchange _ => [.replacing]
  | .noAddedMeaning => [.redundant]
  | .performance .. => if p == .su then [.approving] else [.excess]
  | .utterance _ => [.api]
  | .authority d => if d == .beforeKr then [.authority,.appointment] else [.authority]
  | .other => []

def choices : Clause → List (List Label)
  | .authority => [[.kp]]
  | .appointment => [[.kp], []]
  | _ => [[.nipata, .kp]]

def recognizes (c : Clause) (q : Use) : Bool :=
  match q.particle with
  | none => false
  | some p => (B017.candidates q.frame).contains p && (route p q.frame).contains c
      && (choices c).contains q.proposed

def dualName (q : Use) : Prop := q.proposed = [.nipata, .kp]

private theorem membership {α : Type} (x : α) (s t : List α) (P : Prop) [Decidable P] :
    x ∈ (if P then s else t) ↔ (P ∧ x ∈ s) ∨ (¬P ∧ x ∈ t) := by
  split <;> simp_all

def causeSpec (q : Use) : Prop :=
  q.particle = some .anu ∧ q.frame = .causalSign ∧ dualName q

-- coverage: 1.4.84 | exactCause | Assign karmapravacanīya together with nipāta to causal anu in distinction to a mere landmark.
-- reading: 1.4.84 | exactCause | Nyāsa on anur lakṣaṇe restricting this application to the efficient cause | Lexical entry, semantic relation and proposed new designations | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.83.htm
theorem exactCause : RuleExact "1.4.84" (recognizes .cause) causeSpec := by
  refine ⟨?_, ⟨⟨some .anu,.causalSign,[.nipata,.kp]⟩, rfl⟩,
    ⟨⟨some .anu,.reference .landmark,[.nipata,.kp]⟩, rfl⟩⟩
  rintro ⟨p,f,l⟩
  cases p <;> cases f <;> simp [recognizes, causeSpec, dualName, B017.candidates,
    B017.referenceParticles, choices, route, membership]

def companySpec (q : Use) : Prop :=
  q.particle = some .anu ∧ q.frame = .association ∧ dualName q

-- coverage: 1.4.85 | exactCompany | Extend the two designations to anu marking the accompaniment relation.
-- reading: 1.4.85 | exactCompany | Nyāsa on tṛtīyārthe taking the instrumental sense as sahārtha | Lexical key, semantic frame and proposed labels, with causal anu a different use | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.84.htm
theorem exactCompany : RuleExact "1.4.85" (recognizes .withSense) companySpec := by
  refine ⟨?_, ⟨⟨some .anu,.association,[.nipata,.kp]⟩, rfl⟩,
    ⟨⟨some .anu,.causalSign,[.nipata,.kp]⟩, rfl⟩⟩
  rintro ⟨p,f,l⟩
  cases p <;> cases f <;> simp [recognizes, companySpec, dualName, B017.candidates,
    B017.referenceParticles, choices, route, membership]

def Inferior (f : Frame) : Prop := ∃ a b, f = .rank a b ∧ a+1 ≤ b
def Additional (f : Frame) : Prop := ∃ a b, f = .measure a b ∧ b+1 ≤ a

def lowerSpec (q : Use) : Prop :=
  q.particle = some .anu ∧ Inferior q.frame ∧ dualName q

private theorem ordinal (a b : Nat) : a + 1 ≤ b ↔ a < b := by omega

-- coverage: 1.4.86 | exactInferior | The anu designation in a rank comparison requires strict inferiority to the standard.
-- reading: 1.4.86 | exactInferior | Kāśikā on hīne with the inferior evaluated relative to the superior | Lexeme, relation including the two ordinal ranks, and proposed new labels | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.85.htm
theorem exactInferior : RuleExact "1.4.86" (recognizes .lower) lowerSpec := by
  refine ⟨?_, ⟨⟨some .anu,.rank 2 3,[.nipata,.kp]⟩, rfl⟩,
    ⟨⟨some .anu,.rank 2 2,[.nipata,.kp]⟩, rfl⟩⟩
  rintro ⟨p,f,l⟩
  cases p <;> cases f <;> simp [recognizes, lowerSpec, Inferior, dualName, B017.candidates,
    B017.referenceParticles, choices, route, membership, and_assoc]
  rename_i w _ _
  cases w <;> simp [ordinal]

def upaSpec (q : Use) : Prop :=
  q.particle = some .upa ∧ (Inferior q.frame ∨ Additional q.frame) ∧ dualName q

-- coverage: 1.4.87 | exactUpa | Upa receives the designations for an excess above the base amount and for the inherited inferiority reading.
-- reading: 1.4.87 | exactUpa | Kāśikā on upo 'dhike ca retaining hīne by ca | Particle, comparison kind, ordinal codes for the two values and proposed labels | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.86.htm
theorem exactUpa : RuleExact "1.4.87" (recognizes .upa) upaSpec := by
  refine ⟨?_, ⟨⟨some .upa,.measure 8 7,[.nipata,.kp]⟩, rfl⟩,
    ⟨⟨some .upa,.rank 8 7,[.nipata,.kp]⟩, rfl⟩⟩
  rintro ⟨p,f,l⟩
  cases p <;> cases f <;> simp [recognizes, upaSpec, Inferior, Additional, dualName, B017.candidates,
    B017.referenceParticles, choices, route, membership, and_assoc]
  all_goals rename_i w _ _
  all_goals cases w <;> simp [ordinal]

def exclusionSpec (q : Use) : Prop :=
  (q.particle = some .apa ∨ q.particle = some .pari) ∧ q.frame = .exclusion ∧ dualName q

-- coverage: 1.4.88 | exactExclusion | Give the two labels to apa and pari in a relation excluding an item from the connection under discussion.
-- reading: 1.4.88 | exactExclusion | Kāśikā on apaparī varjane, with ordinary verbal uses outside this clause | Particle, relation to the contextual domain, proposed new labels | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.87.htm
theorem exactExclusion : RuleExact "1.4.88" (recognizes .excluding) exclusionSpec := by
  refine ⟨?_, ⟨⟨some .pari,.exclusion,[.nipata,.kp]⟩, rfl⟩,
    ⟨⟨some .pari,.noAddedMeaning,[.nipata,.kp]⟩, rfl⟩⟩
  rintro ⟨p,f,l⟩
  cases p <;> cases f <;> simp [recognizes, exclusionSpec, dualName, B017.candidates,
    B017.referenceParticles, choices, route, membership]

def limitSpec (q : Use) : Prop :=
  q.particle = some .ang ∧
  (q.frame = .limit .exclusive ∨ q.frame = .limit .inclusive) ∧ dualName q

-- coverage: 1.4.89 | exactLimit | The āṅ designation covers a limit both including and excluding the endpoint.
-- reading: 1.4.89 | exactLimit | Kāśikā on āṅ maryādāvacane taking vacana to include abhividhi, excluding mere slightness and verbal association | Lexical āṅ distinguished from homonyms, relation and proposed labels | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.88.htm
theorem exactLimit : RuleExact "1.4.89" (recognizes .boundary) limitSpec := by
  refine ⟨?_, ⟨⟨some .ang,.limit .inclusive,[.nipata,.kp]⟩, rfl⟩,
    ⟨⟨some .ang,.limit .exclusive,[.kp]⟩, rfl⟩⟩
  rintro ⟨p,f,l⟩
  cases p <;> cases f <;> simp [recognizes, limitSpec, dualName, B017.candidates,
    B017.referenceParticles, choices, route, membership]
  rename_i edge
  cases edge <;> simp

def commonReference (f : Frame) : Prop :=
  f = .reference .landmark ∨ f = .reference .characterization ∨ f = .reference .distribution

def fourSpec (q : Use) : Prop :=
  (q.particle = some .prati ∨ q.particle = some .pari ∨ q.particle = some .anu) ∧
  (commonReference q.frame ∨ q.frame = .reference .share) ∧ dualName q

def threeSpec (q : Use) : Prop :=
  q.particle = some .abhi ∧ commonReference q.frame ∧ dualName q

-- coverage: 1.4.90 | exactFour | Exactly prati, pari and anu receive both labels for landmark, characterization, share or distributive repetition.
-- reading: 1.4.90 | exactFour | Kāśikā on lakṣaṇetthambhūtākhyāna, with an identifying landmark distinguished from the causal use in 84 | Particle and disambiguated sense, including the four reference senses, plus proposed labels | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.89.htm
theorem exactFour : RuleExact "1.4.90" (recognizes .four) fourSpec := by
  refine ⟨?_, ⟨⟨some .anu,.reference .share,[.nipata,.kp]⟩, rfl⟩,
    ⟨⟨some .abhi,.reference .share,[.nipata,.kp]⟩, rfl⟩⟩
  rintro ⟨p,f,l⟩
  cases p <;> cases f <;> simp [recognizes, fourSpec, commonReference, dualName, B017.candidates,
    B017.referenceParticles, choices, route, membership]
  rename_i w ref
  cases ref <;> cases w <;> simp

-- coverage: 1.4.91 | exactAbhi | Abhi takes both labels in the three inherited reference senses remaining after removal of share.
-- reading: 1.4.91 | exactAbhi | Kāśikā on abhir abhāge restricting the negation to the inherited domain | Particle and semantic analysis, with a share understood as an allocated portion, plus proposed labels | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.90.htm
theorem exactAbhi : RuleExact "1.4.91" (recognizes .three) threeSpec := by
  refine ⟨?_, ⟨⟨some .abhi,.reference .distribution,[.nipata,.kp]⟩, rfl⟩,
    ⟨⟨some .abhi,.reference .share,[.nipata,.kp]⟩, rfl⟩⟩
  rintro ⟨p,f,l⟩
  cases p <;> cases f <;> simp [recognizes, threeSpec, commonReference, dualName, B017.candidates,
    B017.referenceParticles, choices, route, membership]
  rename_i w ref
  cases ref <;> cases w <;> simp

def exchangeSpec (q : Use) : Prop :=
  q.particle = some .prati ∧
    (q.frame = .exchange .substitute ∨ q.frame = .exchange .returnGift) ∧ dualName q

-- coverage: 1.4.92 | exactPrati | Prati carries the designations for a substitute like the original and for a countergift.
-- reading: 1.4.92 | exactPrati | Kāśikā on pratiḥ pratinidhipratidānayoḥ distinguishing these additional senses from those under 90 | Lexical particle, intended relation and proposed designations | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.91.htm
theorem exactPrati : RuleExact "1.4.92" (recognizes .replacing) exchangeSpec := by
  refine ⟨?_, ⟨⟨some .prati,.exchange .returnGift,[.nipata,.kp]⟩, rfl⟩,
    ⟨⟨some .prati,.reference .share,[.nipata,.kp]⟩, rfl⟩⟩
  rintro ⟨p,f,l⟩
  cases p <;> cases f <;> simp [recognizes, exchangeSpec, dualName, B017.candidates,
    B017.referenceParticles, choices, route, membership]
  rename_i rel
  cases rel <;> simp

def emptySpec (q : Use) : Prop :=
  (q.particle = some .adhi ∨ q.particle = some .pari) ∧
    q.frame = .noAddedMeaning ∧ dualName q

-- coverage: 1.4.93 | exactRedundant | Adhi and pari adding no new meaning get nipāta and karmapravacanīya without competing gati or upasarga designations.
-- reading: 1.4.93 | exactRedundant | Kāśikā on adhiparī anarthakau interpreting anarthaka as absence of additional meaning | Particle, analyzed semantic contribution and proposed new labels | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.92.htm
theorem exactRedundant : RuleExact "1.4.93" (recognizes .redundant) emptySpec := by
  refine ⟨?_, ⟨⟨some .adhi,.noAddedMeaning,[.nipata,.kp]⟩, rfl⟩,
    ⟨⟨some .adhi,.noAddedMeaning,[.nipata,.gati]⟩, rfl⟩⟩
  rintro ⟨p,f,l⟩
  cases p <;> cases f <;> simp [recognizes, emptySpec, dualName, B017.candidates,
    B017.referenceParticles, choices, route, membership]

def praiseSpec (q : Use) : Prop :=
  q.particle = some .su ∧ (∃ k, q.frame = .performance true k) ∧ dualName q

-- coverage: 1.4.94 | exactSu | Assign the two labels to su when the action itself is praised, independently of any activity beyond completion.
-- reading: 1.4.94 | exactSu | Kāśikā on suḥ pūjāyām taking praise of the verbal meaning and suppressing the competing prefix label | Particle, sense including action appraisal, and proposed labels | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.93.htm
theorem exactSu : RuleExact "1.4.94" (recognizes .approving) praiseSpec := by
  refine ⟨?_, ⟨⟨some .su,.performance true 0,[.nipata,.kp]⟩, rfl⟩,
    ⟨⟨some .su,.performance false 3,[.nipata,.kp]⟩, rfl⟩⟩
  rintro ⟨p,f,l⟩
  cases p <;> cases f <;> simp [recognizes, praiseSpec, dualName, B017.candidates,
    B017.referenceParticles, choices, route, membership]
  rename_i w praise n
  cases praise <;> cases w <;> simp

def atiSpec (q : Use) : Prop :=
  q.particle = some .ati ∧
    ((∃ k, q.frame = .performance true k) ∨
     (∃ praise k, q.frame = .performance praise (k+1))) ∧ dualName q

-- coverage: 1.4.95 | exactAti | Ati receives the designations when the action continues after completion or when the action is praised.
-- reading: 1.4.95 | exactAti | Kāśikā on atir atikramaṇe ca retaining praise and treating atikramaṇa as activity after the result is complete | Particle, action appraisal, count of post-completion activity and proposed labels | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.94.htm
theorem exactAti : RuleExact "1.4.95" (recognizes .excess) atiSpec := by
  refine ⟨?_, ⟨⟨some .ati,.performance false 1,[.nipata,.kp]⟩, rfl⟩,
    ⟨⟨some .ati,.performance false 0,[.nipata,.kp]⟩, rfl⟩⟩
  rintro ⟨p,f,l⟩
  cases p <;> cases f <;> simp [recognizes, atiSpec, dualName, B017.candidates,
    B017.referenceParticles, choices, route, membership]
  rename_i w praise n
  cases n <;> cases praise <;> cases w <;> simp

def apiSpec (q : Use) : Prop :=
  q.particle = some .api ∧
    (q.frame = .utterance .ellipsis ∨ q.frame = .utterance .possibility ∨
     q.frame = .utterance .permission ∨ q.frame = .utterance .reproach ∨
     q.frame = .utterance .conjunction) ∧ dualName q

-- coverage: 1.4.96 | exactApi | The five api uses receive both designations, with the anuktapada sense represented by ellipsis.
-- reading: 1.4.96 | exactApi | Kāśikā on apiḥ padārtha etc., covering implied word meaning, remarkable capability, free permission, reproach and conjunction | Lexical identity, semantic or discourse function and proposed designations | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.95.htm
theorem exactApi : RuleExact "1.4.96" (recognizes .api) apiSpec := by
  refine ⟨?_, ⟨⟨some .api,.utterance .ellipsis,[.nipata,.kp]⟩, rfl⟩,
    ⟨⟨some .api,.other,[.nipata,.kp]⟩, rfl⟩⟩
  rintro ⟨p,f,l⟩
  cases p <;> cases f <;> simp [recognizes, apiSpec, dualName, B017.candidates,
    B017.referenceParticles, choices, route, membership]
  rename_i rel
  cases rel <;> simp

def ownerSpec (q : Use) : Prop :=
  q.particle = some .adhi ∧ (∃ d, q.frame = .authority d) ∧ q.proposed = [.kp]

-- coverage: 1.4.97 | exactOwner | Adhi in the owner-owned relation receives karmapravacanīya without a new nipāta label from this step.
-- reading: 1.4.97 | exactOwner | Kāśikā on adhīśvare, both directions of predication, before the optional refinement with kṛñ | Lexical key, relation of control irrespective of which participant is given, and proposed new labels | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.96.htm
theorem exactOwner : RuleExact "1.4.97" (recognizes .authority) ownerSpec := by
  refine ⟨?_, ⟨⟨some .adhi,.authority .independent,[.kp]⟩, rfl⟩,
    ⟨⟨some .adhi,.authority .independent,[.nipata,.kp]⟩, rfl⟩⟩
  rintro ⟨p,f,l⟩
  cases p <;> cases f <;> simp [recognizes, ownerSpec, B017.candidates,
    B017.referenceParticles, choices, route, membership]

def krSpec (q : Use) : Prop :=
  q.particle = some .adhi ∧ q.frame = .authority .beforeKr ∧
  (q.proposed = [.kp] ∨ q.proposed = [])

-- coverage: 1.4.98 | exactAppointment | Authority adhi with kṛñ permits both taking and withholding the KP designation, with no third outcome.
-- reading: 1.4.98 | exactAppointment | Nyāsa and Bālamanoramā on vibhāṣā kṛñi retaining īśvare from 97, a prāpta-vibhāṣā | Lexical particle, authority relation with following kṛñ distinguished from all other environments and proposed labels | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.97.htm
theorem exactAppointment : RuleExact "1.4.98" (recognizes .appointment) krSpec := by
  refine ⟨?_, ⟨⟨some .adhi,.authority .beforeKr,[]⟩, rfl⟩,
    ⟨⟨some .adhi,.authority .independent,[]⟩, rfl⟩⟩
  rintro ⟨p,f,l⟩
  cases p <;> cases f <;> simp [recognizes, krSpec, B017.candidates,
    B017.referenceParticles, choices, route, membership, and_assoc]

/-!
### Placement, read as a regulation of usage

The gati or upasarga and its own governing root have already been
identified. A placement query concerns their span, with an arbitrary
specified sequence of interveners. The Nyāsa on vyavahitāś ca says that
intervening gatis/upasargas of the same kind do not count as separation.
This allows stacks such as sam + ā + hṛ. Arbitrary spacing on either
side in the Veda follows the Padamañjarī on 82. Each query asks for
the positive contribution of the indicated clause, with api and ca
retaining the earlier Vedic options. A negative answer to a Vedic
clause leaves ordinary placement independently available under 80.
-/

structure Intervener where
  token : Nat
  names : List Label
  deriving DecidableEq, Repr

inductive Unit where
  | particle | root | intervening (w : Intervener)
  deriving DecidableEq, Repr

structure Placement where
  register : B017.Register
  names : List Label
  middle : List Intervener
  proposed : List Unit

def verbal (names : List Label) : Bool :=
  names.contains .upasarga || names.contains .gati

def spanOrders (x : Placement) (initiallyFinally : List (Unit × Unit)) : List (List Unit) :=
  initiallyFinally.map fun pair =>
    pair.1 :: ((x.middle.map Unit.intervening) ++ [pair.2])

def preposed (x : Placement) : Bool :=
  verbal x.names && x.middle.all (fun w => verbal w.names) &&
    (spanOrders x [(.particle,.root)]).contains x.proposed

def vedicOrders (x : Placement) : Bool :=
  x.register == .vedic && verbal x.names &&
    (spanOrders x [(.particle,.root),(.root,.particle)]).contains x.proposed

def nearbyVedic (x : Placement) : Bool :=
  x.middle.all (fun w => verbal w.names) && vedicOrders x

def Named (names : List Label) : Prop := Label.gati ∈ names ∨ Label.upasarga ∈ names

def Adjacent (x : Placement) : Prop := ∀ w ∈ x.middle, Named w.names

def Before (x : Placement) : Prop :=
  x.proposed = [.particle] ++ x.middle.map Unit.intervening ++ [.root]

def After (x : Placement) : Prop :=
  x.proposed = [.root] ++ x.middle.map Unit.intervening ++ [.particle]

def defaultPlacement (x : Placement) : Prop := Named x.names ∧ Adjacent x ∧ Before x
def allVedic (x : Placement) : Prop :=
  x.register = .vedic ∧ Named x.names ∧ (Before x ∨ After x)
def bothVedic (x : Placement) : Prop := allVedic x ∧ Adjacent x

private def stack : Intervener := ⟨1,[.nipata,.gati,.upasarga]⟩
private def interruption : Intervener := ⟨2,[]⟩

theorem verbal_iff (xs : List Label) : verbal xs ↔ Named xs := by
  simp [verbal, Named, or_comm]

-- coverage: 1.4.80 | exactPrepose | Generate the default order with gati or upasarga before its governing root, permitting same-class stacks.
-- reading: 1.4.80 | exactPrepose | Kāśikā and Nyāsa on te prāg dhātoḥ as a usage rule with adjacency explained on 82, prior to Vedic extensions | Linked root, assigned particle designations, intervening tokens with labels and proposed full span | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.79.htm
theorem exactPrepose : RuleExact "1.4.80" preposed defaultPlacement := by
  refine ⟨?_, ⟨⟨.ordinary,[.gati],[stack],[.particle,.intervening stack,.root]⟩, rfl⟩,
    ⟨⟨.ordinary,[.gati],[interruption],[.particle,.intervening interruption,.root]⟩, rfl⟩⟩
  intro q
  simp [preposed, defaultPlacement, Adjacent, Before, verbal_iff, spanOrders, and_assoc]

theorem vedic_iff (q : Placement) : vedicOrders q ↔ allVedic q := by
  simp [vedicOrders, spanOrders, allVedic, Before, After, verbal_iff, and_assoc]

-- coverage: 1.4.81 | exactPostpose | In Vedic usage allow both preposition and postposition of the linked verbal particle before extension to genuine separation.
-- reading: 1.4.81 | exactPostpose | Kāśikā on chandasi pare 'pi retaining the earlier order and adding the converse | Register, assigned labels, fixed intervening sequence and proposed span for a linked pair | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.80.htm
theorem exactPostpose : RuleExact "1.4.81" nearbyVedic bothVedic := by
  refine ⟨?_, ⟨⟨.vedic,[.upasarga],[],[.root,.particle]⟩, rfl⟩,
    ⟨⟨.ordinary,[.upasarga],[],[.root,.particle]⟩, rfl⟩⟩
  intro q
  simp only [nearbyVedic, bothVedic, Bool.and_eq_true, vedic_iff, Adjacent,
    List.all_eq_true, verbal_iff, and_comm]

-- coverage: 1.4.82 | exactSeparate | Generate both Vedic orders preserving any intervening sequence, including empty and same-class sequences.
-- reading: 1.4.82 | exactSeparate | Padamañjarī on vyavahitāś ca extending Vedic order to separation before and after the root | Register, particle designations, root association, ordered intervening tokens and proposed span | https://sanskritvidya.com/panini/1/4/82
theorem exactSeparate : RuleExact "1.4.82" vedicOrders allVedic := by
  exact ⟨vedic_iff,
    ⟨⟨.vedic,[.upasarga],[interruption],[.root,.intervening interruption,.particle]⟩, rfl⟩,
    ⟨⟨.vedic,[.kp],[interruption],[.root,.intervening interruption,.particle]⟩, rfl⟩⟩

/-! ### Whole domain of the karmapravacanīya heading

Test the heading by a separate dispatch on meaning, ignoring the
downstream case field of B017. It must generate the union of the
individual prescriptions. The general authority rule is the last
headword. Its kṛñ subcase keeps the designation optional under 98,
as in Nyāsa. The empty outcome arises only there. -/

def heading (q : Use) : Bool :=
  match q.particle with
  | none => false
  | some p =>
    let paths := B017.analyses p q.frame none
    let selected := paths.contains (.kp (B017.dependent q.frame))
    let names := match q.frame with
      | .authority _ => [Label.kp]
      | _ => [.nipata, .kp]
    selected && (q.proposed == names || (paths.contains (.fallback none) && q.proposed.isEmpty))

def applications (q : Use) : Prop :=
  causeSpec q ∨ companySpec q ∨ lowerSpec q ∨ upaSpec q ∨ exclusionSpec q ∨
  limitSpec q ∨ fourSpec q ∨ threeSpec q ∨ exchangeSpec q ∨ emptySpec q ∨
  praiseSpec q ∨ atiSpec q ∨ apiSpec q ∨ ownerSpec q ∨ krSpec q

private theorem heading_iff (p : Particle) (f : Frame) (l : List Label) :
    heading ⟨some p,f,l⟩ ↔
      p ∈ B017.candidates f ∧
      (l = (match f with | .authority _ => [Label.kp] | _ => [.nipata,.kp]) ∨
       (f = .authority .beforeKr ∧ l = [])) := by
  simp only [heading, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem, B017.scope_iff, B017.fallback_iff, List.isEmpty_iff]
  by_cases h : p ∈ B017.candidates f <;> simp [h]

set_option maxHeartbeats 800000 in
-- coverage: 1.4.83 | exactHeading | The heading as applied to analyzed particles yields exactly the union of the local prescriptions through adhi including its kṛñ refinement.
-- reading: 1.4.83 | exactHeading | Kāśikā on karmapravacanīyāḥ through adhīśvare with the Nyāsa interpretation of the option in 98 | Lexical identity, complete disambiguated semantic frame and proposed new labels, excluding downstream case selection | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.4.82.htm
theorem exactHeading : RuleExact "1.4.83" heading applications := by
  refine ⟨?_, ⟨⟨some .adhi,.authority .beforeKr,[]⟩, rfl⟩,
    ⟨⟨some .abhi,.reference .share,[.nipata,.kp]⟩, rfl⟩⟩
  rintro ⟨p,f,l⟩
  cases p with
  | none =>
    simp [heading, applications, causeSpec, companySpec, lowerSpec, upaSpec, exclusionSpec,
      limitSpec, fourSpec, threeSpec, exchangeSpec, emptySpec, praiseSpec, atiSpec, apiSpec,
      ownerSpec, krSpec]
  | some p =>
    rw [heading_iff]
    cases f <;> simp [applications, causeSpec, companySpec, lowerSpec, upaSpec, exclusionSpec,
      limitSpec, fourSpec, threeSpec, exchangeSpec, emptySpec, praiseSpec, atiSpec, apiSpec,
      ownerSpec, krSpec, commonReference, dualName, Inferior, Additional, ordinal, B017.candidates,
      B017.referenceParticles, membership]
    case rank => cases p <;> simp [and_assoc]
    case measure => cases p <;> simp [and_assoc]
    case limit b => cases b <;> simp
    case reference r => cases r <;> cases p <;> simp
    case exchange e => cases e <;> simp
    case performance b n => cases b <;> cases p <;> simp
    case utterance u => cases u <;> simp
    case authority d => cases d <;> cases p <;> simp [or_assoc]

end Panini.Certified.Person
