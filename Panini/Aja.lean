import Panini.Derivation.Feminine
import Panini.Grammar.Paradigm
import Panini.Conflict

/-!
# Can endings tell us when ṭāp entered?

An unaccented ordinary short-a noun with a feminine reading taking ṭāp,
no other markers or exceptional behavior. Compare the objection about
ajābhiḥ in Scharf's review with Rajpopat's reply. The latter requires
that the intended feminine stem be available for case attachment.
We test that requirement against two counterfactual orderings.

* https://sanskritlibrary.org/pub/scharf-ReviewOfRajpopat-InPaniniWeTrust.pdf#page=4
* https://list.indology.info/pipermail/indology/attachments/20230410/9738f590/attachment.pdf#page=1
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.88.htm

The 12 slots are precisely the domain of B160.Sup. We compare decisions
at that point, before the later oblique rules for feminine stems. Only
the instrumental plural is followed to its spelling at pause.
-/

namespace Panini.Aja
open Batch B160 Derivation Grammar

inductive Order where
  /-- Form the feminine stem, attach sup, process the ending. -/
  | first
  /-- Attach sup, form the feminine stem, process the ending. -/
  | middle
  /-- Attach sup, process the ending, then form the feminine stem. -/
  | last
  deriving Repr, DecidableEq

def slots : List Sup :=
  [.direct .nom .sg,.direct .nom .du,.direct .nom .pl,
   .direct .acc .sg,.direct .acc .du,.direct .acc .pl,
   .Ta,.bhis,.Ne,.Nasi,.Nas,.Ni]

def cell : Sup → B063.Case × B063.Count
  | .direct d n => (Feminine.row d,Feminine.column n)
  | .Ta => (.instr,.sg)
  | .bhis => (.instr,.pl)
  | .Ne => (.dat,.sg)
  | .Nasi => (.abl,.sg)
  | .Nas => (.gen,.sg)
  | .Ni => (.loc,.sg)

theorem distinct : slots.length = 12 ∧ (slots.map cell).Nodup := by decide

theorem included (s : Sup) : s ∈ slots := by
  cases s with
  | direct d n => cases d <;> cases n <;> decide
  | _ => decide

def proposed (b : String) : List B063.Base :=
  B063.proposals .feminine (.regular (b ++ "a") [])

-- coverage: 4.1.4 | tap | For every unmarked short-a input to the regular feminine branch, the sole proposal is ṭāp and its stem ends in long ā.
-- connects: Panini.Batch.B063 | Panini.Batch.B128 | tap | Apply the contraction used for the feminine stem after short-a selection.
theorem tap (b : String) :
    proposed b = [.extended (b ++ "a") .tap] ∧
    Feminine.stem b .tap = b ++ "ā" := by
  have ha : (b ++ "a").toList.getLast? = some 'a' := by
    change (b ++ "a").data.getLast? = _
    simp [String.data_append,List.getLast?_append]
  have hb : b ++ "a" ∉ B063.svasradi := by
    intro h
    have hh : ∀ w ∈ B063.svasradi, w.toList.getLast? ≠ some 'a' := by decide
    exact hh _ h ha
  exact ⟨(B063.tapShortA _ ha hb).1,rfl⟩

def host (b : String) : Order → B063.Base
  | .first => .extended (b ++ "a") .tap
  | _ => .plain (b ++ "a")

def attached (b : String) (o : Order) (s : Sup) : Option String := do
  let (_, .nominal name) ← B063.attach (cell s).1 (cell s).2 (host b o) | none
  return name

-- coverage: 4.1.1 | eligible | Both the plain and extended input pass the local base test. Only the first ordering uses the specified feminine extension at attachment.
-- coverage: 4.1.2 | eligible | All twelve coordinates give the same sup citation under all three orders.
theorem eligible (b : String) (o : Order) (s : Sup) :
    attached b o s = some s.citation ∧ (host b o ∈ proposed b ↔ o = .first) := by
  constructor
  · cases s with
    | direct d n => cases o <;> cases d <;> cases n <;> rfl
    | _ => cases o <;> rfl
  · rw [(tap b).1]
    cases o <;> simp [host]

def boundary (b : String) : Order → Nominal
  | .last => ⟨(b ++ "a").data,.common,false⟩
  | _ => Feminine.nominal b .tap

def result (b : String) (o : Order) (s : Sup) : List Ending :=
  if attached b o s = some s.citation then rewriteSup .ordinary (boundary b o) s else []

def template (o : Order) (s : Sup) : Ending :=
  match o,s with
  | .last,.bhis => .replace "ais"
  | .last,.Ta => .replace "ina"
  | .last,.Ne => .replace "ya"
  | .last,.Nasi => .replace "āt"
  | .last,.Nas => .replace "sya"
  | .last,_ => .keep s
  | _,.direct _ .du => .replace "śī"
  | _,_ => .keep s

-- coverage: 7.1.9 | decisions | Bhis changes to ais exactly with the original short-a input to ending processing.
-- coverage: 7.1.12 | decisions | Processing first changes three singular obliques to ina, āt and sya at this stage.
-- coverage: 7.1.13 | decisions | Premature short-a processing supplies ya for dative singular.
-- coverage: 7.1.18 | decisions | The two direct duals receive śī exactly if the feminine stem has formed by decision time.
-- connects: Panini.Batch.B063 | Panini.Batch.B160 | decisions | Complete the same twelve local decisions under all three orders of attachment and stem formation.
theorem decisions (b : String) (o : Order) (s : Sup) :
    result b o s = [template o s] := by
  rw [result,(eligible b o s).1,if_pos rfl]
  cases s with
  | direct d n =>
    cases d <;> cases n <;> cases o <;>
      simp [template,boundary,Feminine.nominal,Feminine.stem_eq,Feminine.endingVowel,
        rewriteSup,directEnding,numeralPlural,Kind.pronominal,
        String.data_append,List.getLast?_append] <;> rfl
  | _ =>
    cases o <;> simp [template,boundary,Feminine.nominal,Feminine.stem_eq,
      Feminine.endingVowel,rewriteSup,bhisChoices,Kind.blocksAis,Kind.pronominal,
      String.data_append,List.getLast?_append] <;> rfl


def probes : List Sup :=
  [.direct .nom .du,.direct .acc .du,.Ta,.bhis,.Ne,.Nasi,.Nas]

theorem seven (b : String) :
    slots.filter (fun s => result b .first s != result b .last s) = probes ∧
    probes.length = 7 := by
  simp only [slots,List.filter_cons,decisions]
  decide

theorem distinguishes (b : String) (o q : Order) (s : Sup) :
    result b o s ≠ result b q s ↔
    s ∈ probes ∧ ¬ (o = .last ↔ q = .last) := by
  rw [decisions,decisions]
  cases s with
  | direct d n => cases o <;> cases q <;> cases d <;> cases n <;> decide
  | _ => cases o <;> cases q <;> decide

/-- Exact experimental design. A list identifies whether the rewrite
preceded ṭāp just when it contains one of the seven probes, regardless
of repetition. No such list distinguishes first and middle. -/
theorem panel (b : String) (o q : Order) (tests : List Sup) :
    tests.map (result b o) = tests.map (result b q) ↔
    (o = .last ↔ q = .last) ∨ ∀ s ∈ tests, s ∉ probes := by
  have eq : tests.map (result b o) = tests.map (result b q) ↔
      ∀ x ∈ tests, result b o x = result b q x := by
    induction tests with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [eq]
  constructor
  · intro h
    by_cases same : (o = .last ↔ q = .last)
    · exact .inl same
    exact .inr fun s hs hp => (distinguishes b o q s).mpr ⟨hp,same⟩ (h s hs)
  · intro h s hs
    apply Classical.byContradiction
    intro bad
    obtain ⟨hp,hn⟩ := (distinguishes b o q s).mp bad
    exact h.elim hn (fun f => f s hs hp)

/-- All three routes have formed ā by the time we combine the pieces.
Only the stored ending decision can differ. -/
def combine (b : String) : Ending → List String
  | .keep .bhis => [Feminine.stem b .tap ++ "bhis"]
  | .replace "ais" => B127.realize b (.internal .long) (.plain .ai) "s"
  | _ => []

def words (b : String) (o : Order) : List String :=
  ((result b o .bhis).flatMap (combine b)).flatMap Paradigm.pause

-- coverage: 6.1.88 | pause | The early ais gives ai against long ā. A retained bhis preserves ā.
-- coverage: 8.2.66 | pause | Both ordinary final s sounds feed ru in the two branches.
-- coverage: 8.3.15 | pause | Both final s branches give visarga at pause.
-- connects: Panini.Batch.B127 | Panini.Grammar.Paradigm | pause | Complete both paths from the alternative boundary decisions through the same word-final treatment.
theorem pause (b : String) (o : Order) :
    words b o = [b ++ (if o = .last then "aiḥ" else "ābhiḥ")] := by
  rw [words,decisions]
  cases o <;>
    simp [template,combine,Feminine.stem_eq,Feminine.endingVowel,Paradigm.pause,
      B127.realize,B127.Junction.surface,B127.alternatives,B127.ordinary,
      B127.Right.vowel,B127.V.vrddhi,B127.V.isGuna,
      String.join,
      String.data_append,List.reverse_append] <;> rfl


-- coverage: 4.1.4 | recovery | Of three experimental orders, exactly the first two give ajābhiḥ, though only the first uses the feminine base when attaching bhis.
-- connects: Panini.Conflict | Panini.Derivation.Feminine | recovery | Reconstruct the abstract comparison independently through attachment, rewriting, contraction and pause.
theorem recovery (p : Conflict.Priority) (h : Conflict.Fits p) (o : Order) :
    (words "aj" o = ["ajābhiḥ"] ↔ o = .first ∨ o = .middle) ∧
    (words "aj" o = ["ajaiḥ"] ↔ o = .last) ∧
    (words "aj" .last).map some =
      (Conflict.normalize p (Conflict.start .bhis)).map
        (fun s => Conflict.display "aj" (Conflict.feminine s.ending)) ∧
    (words "aj" .first).map some =
      (Conflict.normalize p (Conflict.feminine .bhis)).map (Conflict.display "aj") := by
  rw [(Conflict.aja_timing h).1,(Conflict.aja_timing h).2]
  simp only [pause]
  cases o <;> decide

/-- Even seeing every local decision plus the final word cannot certify
which base was supplied at the instant of attachment. -/
theorem ambiguity (b : String) (tests : List Sup) :
    tests.map (result b .first) = tests.map (result b .middle) ∧
    words b .first = words b .middle ∧
    host b .first ∈ proposed b ∧ host b .middle ∉ proposed b := by
  rw [panel,pause,pause,(eligible b .first .bhis).2,(eligible b .middle .bhis).2]
  simp

end Panini.Aja
