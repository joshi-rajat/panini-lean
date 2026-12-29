import Panini.Clause
import Panini.Derivation.PersonNumber

/-!
# Reading the finite verb pac in a delimited utterance

Use the same cooking frame as Clause, now also testing understood first-
and second-person agents, the loṭ forms admitted by VerbalStem, and
the three beneficiary readings used by Personal. For passive requests
the patient remains a third-person noun. Number belongs to the controller,
so a passive plural counts the objects cooked. The participant outside
agreement is held singular and the ordinary object is present throughout.

We use the unaccented thematic grids and exclusions of VerbalStem,
including no optional tātāṅ. For ru and visarga at pause see the cited
sources in PersonNumber. No competing lexical roots, Vedic readings,
other tenses, word order or external contact are included. In particular
an analysis is relative to the finite table specified below.
-/

namespace Panini.Pac
open Grammar Grammar.Personal Derivation Batch
open B018 (Person Vacana)

inductive Use where
  | other | self | explicit
  deriving Repr, DecidableEq

inductive Subject where
  | agent (forWhom : Use) (person : Person)
  | patient
  deriving Repr, DecidableEq

structure Reading where
  mood : Mood
  subject : Subject
  number : Vacana
  deriving Repr, DecidableEq

def count : Vacana → Nat
  | .eka => 1 | .dvi => 2 | .bahu => 3

def associate : Person → Option B018.Associate
  | .prathama => none
  | .madhyama => some ⟨.yusmad,1,.understood⟩
  | .uttama => some ⟨.asmad,1,.understood⟩

def beneficiary : Use → Benefit
  | .other => .intended 3
  | .self => .intended 1
  | .explicit => .explicitSelf

def request (r : Reading) : Request :=
  match r.subject with
  | .agent u p =>
    {verb := .pac (beneficiary u), agent := ⟨1,count r.number⟩,
      patient := some ⟨2,1⟩, associate := associate p}
  | .patient =>
    {verb := .pac (.intended 3), agent := ⟨1,1⟩,
      patient := some ⟨2,count r.number⟩, role := .object}

def atPause (m : Mood) (b : VerbalStem.Branch) : String :=
  (PersonNumber.visarga (VerbalStem.front b.stem) m b.ending.index 0 1 none).getD
    (VerbalStem.render b)

def forms (r : Reading) :=
  (VerbalStem.derive r.mood (request r)).map (atPause r.mood)

def pick (n : Vacana) (a b c : String) : String :=
  match n with | .eka => a | .dvi => b | .bahu => c

/-- A second, direct spelling table makes the scope explicit. -/
def row (m : Mood) (p : Person) (n : Vacana) (d : B018.Pada) : String :=
  match m,d,p with
  | .lat,.parasmai,.prathama => pick n "pacati" "pacataḥ" "pacanti"
  | .lat,.parasmai,.madhyama => pick n "pacasi" "pacathaḥ" "pacatha"
  | .lat,.parasmai,.uttama => pick n "pacāmi" "pacāvaḥ" "pacāmaḥ"
  | .lat,.atmane,.prathama => pick n "pacate" "pacete" "pacante"
  | .lat,.atmane,.madhyama => pick n "pacase" "pacethe" "pacadhve"
  | .lat,.atmane,.uttama => pick n "pace" "pacāvahe" "pacāmahe"
  | .lot,.parasmai,.prathama => pick n "pacatu" "pacatām" "pacantu"
  | .lot,.parasmai,.madhyama => pick n "paca" "pacatam" "pacata"
  | .lot,.parasmai,.uttama => pick n "pacāni" "pacāva" "pacāma"
  | .lot,.atmane,.prathama => pick n "pacatām" "pacetām" "pacantām"
  | .lot,.atmane,.madhyama => pick n "pacasva" "pacethām" "pacadhvam"
  | .lot,.atmane,.uttama => pick n "pacai" "pacāvahai" "pacāmahai"

def table (r : Reading) : List String :=
  match r.subject with
  | .agent .other p => [row r.mood p r.number .parasmai]
  | .agent .self p => [row r.mood p r.number .atmane]
  | .agent .explicit p => [row r.mood p r.number .parasmai, row r.mood p r.number .atmane]
  | .patient => [match r.mood with
      | .lat => pick r.number "pacyate" "pacyete" "pacyante"
      | .lot => pick r.number "pacyatām" "pacyetām" "pacyantām"]

-- coverage: 1.3.72 | direct | In the intended self-benefit reading of pac the active controller selects the middle series throughout the two restricted grids.
-- coverage: 1.3.77 | direct | Explicit self-benefit admits both series for every modeled agent in both moods.
-- coverage: 3.1.67 | direct | The six passive third-person readings of pac give the y-containing forms shown in the independent pause table.
-- coverage: 8.3.15 | direct | The four s-final active present slots receive visarga at pause as part of the full inflection.
-- connects: Panini.Derivation.VerbalStem | Panini.Derivation.PersonNumber | direct | Combining verbal branch generation and pause processing gives the directly specified forms at all sixty input analyses.
theorem direct (r : Reading) : forms r = table r := by
  rcases r with ⟨m,subj,n⟩
  cases subj with
  | patient => cases m <;> cases n <;> decide +kernel
  | agent u p => cases m <;> cases u <;> cases p <;> cases n <;> decide +kernel

def numbers := [Vacana.eka,.dvi,.bahu]
def subjects : List Subject := [.patient] ++
  [Person.prathama,.madhyama,.uttama].flatMap fun p =>
    [Use.other,.self,.explicit].map fun u => Subject.agent u p

def all := [Mood.lat,.lot].flatMap fun m =>
  subjects.flatMap fun s => numbers.map (Reading.mk m s)

theorem covered (r : Reading) : r ∈ all := by
  rcases r with ⟨m,subj,n⟩
  have hm : m ∈ [Mood.lat,.lot] := by cases m <;> decide
  have hs : subj ∈ subjects := by
    cases subj with
    | patient => decide
    | agent u p => cases u <;> cases p <;> decide
  have hn : n ∈ numbers := by cases n <;> decide
  exact List.mem_flatMap.mpr ⟨m,hm,List.mem_flatMap.mpr
    ⟨_,hs,List.mem_map.mpr ⟨_,hn,rfl⟩⟩⟩

def analyze (word : String) : List Reading :=
  all.filter fun r => (table r).contains word

theorem inverse (word : String) (r : Reading) :
    r ∈ analyze word ↔ word ∈ forms r := by simp [analyze,covered,direct]

def vocabulary := (all.flatMap table).eraseDups

theorem sizes :
    all.Nodup ∧ all.length = 60 ∧ (all.flatMap forms).length = 78 ∧
    vocabulary.length = 41 := by
  rw [show forms = table from funext direct]
  decide +kernel

def person (r : Reading) : Person :=
  match r.subject with
  | .agent _ p => p
  | .patient => .prathama

def voice (r : Reading) : Roles.Voice :=
  match r.subject with
  | .agent .. => .active
  | .patient => .passive

/-- Check the complete vocabulary in both directions. -/
private theorem exact_words :
    vocabulary.Nodup ∧ (∀ r ∈ all, ∀ w ∈ table r, w ∈ vocabulary) ∧
    ∀ w ∈ vocabulary, analyze w ≠ [] := by decide +kernel

theorem recognized (w : String) : w ∈ vocabulary ↔ analyze w ≠ [] := by
  refine ⟨exact_words.2.2 w,fun h => ?_⟩
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ h
  exact exact_words.2.1 r (covered r) w (by simpa [direct] using (inverse w r).mp hr)

def stable (w : String) (r : Reading) : Prop :=
  ∀ s ∈ analyze w, r.mood = s.mood ∧ person r = person s ∧ voice r = voice s ∧
    (w ≠ "pacatām" → r.number = s.number)

private theorem exhaustive :
    ∀ w ∈ vocabulary, ∀ r ∈ analyze w,
      (∀ s ∈ analyze w, r.mood = s.mood ∧ person r = person s ∧ voice r = voice s ∧
        (w ≠ "pacatām" → r.number = s.number)) ∧
      (analyze w).length =
        (if w = "pacatām" then 4 else if voice r = .active then 2 else 1) := by
  decide +kernel

-- coverage: 1.4.101 | recovered | In this pac table the word at pause determines person across both moods and all three beneficiary readings, even when the number is ambiguous.
-- coverage: 1.4.102 | recovered | All recognized spellings other than pacatām determine the number of their controller in this restricted frame.
-- connects: Panini.Derivation.PersonNumber | Panini.Derivation.VerbalStem | recovered | Use the independently generated branch as a witness, then read mood, person and active versus passive back from its spelling.
theorem recovered {r : Reading} {w : String} (h : w ∈ forms r) :
    stable w r ∧ (analyze w).length =
        (if w = "pacatām" then 4 else if voice r = .active then 2 else 1) := by
  have mem := (inverse w r).mpr h
  exact exhaustive w ((recognized w).mpr (List.ne_nil_of_mem mem)) r mem

theorem four :
    analyze "pacatām" =
      [⟨.lot,.agent .other .prathama,.dvi⟩,
       ⟨.lot,.agent .self .prathama,.eka⟩,
       ⟨.lot,.agent .explicit .prathama,.eka⟩,
       ⟨.lot,.agent .explicit .prathama,.dvi⟩] := by decide +kernel

-- coverage: 1.4.102 | number_iff | A pause form permits two distinct controller numbers exactly at the imperative pacatām. The explicit self-benefit reading itself licenses both.
theorem number_iff (w : String) :
    (∃ r s : Reading, w ∈ forms r ∧ w ∈ forms s ∧ r.number ≠ s.number) ↔ w = "pacatām" := by
  constructor
  · rintro ⟨r,s,hr,hs,diff⟩
    exact Classical.byContradiction fun ne =>
      diff (((recovered hr).1 s ((inverse ..).mpr hs)).2.2.2 ne)
  · rintro rfl
    refine ⟨⟨.lot,.agent .explicit .prathama,.eka⟩,
      ⟨.lot,.agent .explicit .prathama,.dvi⟩,?_⟩
    rw [direct,direct]
    decide

def select (c : Clause.Reading) : Reading :=
  ⟨.lat,match c.voice with
        | .active => .agent .other .prathama
        | .passive => .patient,
    match Clause.governs c with | .sg => .eka | .du => .dvi | .pl => .bahu⟩

-- coverage: 3.4.69 | sentence | Every generated cooking clause has the same final verb as the independent table at the agent number in the active and patient number in the passive.
-- connects: Panini.Clause | Panini.Derivation.PersonNumber | sentence | Compare the sentence model's phrase-final realization to a second computation from the selected tiṅ slot and its pause context.
theorem sentence (c : Clause.Reading) :
    forms (select c) = [Clause.finalVerb c.voice (Clause.governs c)] ∧
    forms (select c) = (Clause.predicate c).flatMap Clause.verbAtPause := by
  rw [direct]
  rcases c with ⟨v,x,y⟩
  cases v <;> cases x <;> cases y <;> decide +kernel

end Panini.Pac
