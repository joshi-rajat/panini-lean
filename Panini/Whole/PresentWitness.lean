import Panini.Derivation.ParticipleChoice
import Panini.Whole.SatChoice
import Panini.Whole.StriyaSurface
import Panini.Certified.NasalPositions

/-!
# An effortless student and the ordinary present of adhi + iṅ

Ordinary first-case agreement, one agent, one occurrence, no address,
sign or cause. The input gives the adādi study reading with śap gone
and the middle pada of iṅ. The event window is half open. The old
ParticipleChoice comparison expressly omits the wider nominative
discussion. Here we add just the replacement illustrated for this root,
then take both histories to *feminine nominative singular*. These are
available analyses, with the direct reading requiring ease. The middle
analysis describes study without specifying ease. This is no claim of
free interchange on a single interpretation.

Attestation and limits

* Kāśikā 3.2.130, first illustration adhīyan pārāyaṇam and the
  akṛcchriṇi control kṛcchreṇa adhīte. Nyāsa explains the agent
  condition and iyaṅ. Tattvabodhinī points out the middle pada of iṅ.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.130.htm
* Kāśikā 3.2.124, first-case examples after kvacit, adhīyānaḥ and
  adhīte. Nyāsa on adhīyānaḥ specifies adhi + iṅ and iyaṅ.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.124.htm
* Dhātuvṛtti under iṅ adhyayane, after adhīyan pārāyaṇam, explicitly
  gives feminine adhīyatī from ugit and explains why śānac survives.
  Compare Kṛdantarūpamālā items 6, 9 and 12 at the same URL. Its note
  9 labels ugitaś ca with a different number. We follow Kāśikā 4.1.6.
  https://kosha.sanskrit.today/word/sa/%E0%A4%87%E0%A4%99%E0%A5%8D
* Predicted feminine adhīyānā uses regular short-a ṭāp. No claim that
  this feminine appears in the above passages. Contrast the attested
  adhīyatī. Its a belongs entirely to śatṛ. Compare the exclusions at
  the end of Kāśikā 7.1.80 and the discussion of adatī in Nyāsa.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.6.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.10.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.80.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm

LivingKrt concerns different direct affixes. PartNasal treats replacement
śatṛ with a live theme. Here śatṛ is direct, the apparent a before t is
misleading, and a different suffix supplies the competing feminine.
No accent, further inflection, or external sandhi is attempted.
-/

namespace Panini.Whole.PresentWitness

open Batch Certified Derivation.ParticipleChoice
open B045 (Affix)

structure Input where
  event : B045.Event
  now : Nat
  agent : Nat
  head : Nat
  denotes : B045.Denotation := .agent
  arduous : Bool := false
  gender : B063.Gender := .feminine

def scene (i : Input) : Scene :=
  {event := i.event, now := i.now, agent := i.agent, head := i.head,
   denotes := i.denotes, arduous := i.arduous}

def Present (i : Input) :=
  (i.event.start ≤ i.now ∧ i.now < i.event.finish) ∧
    i.denotes = .agent ∧ i.agent = i.head

instance (i : Input) : Decidable (Present i) := by unfold Present; infer_instance

theorem ease (i : Input) :
    Special .study (scene i) ↔ Present i ∧ i.arduous = false := by
  simp [Special,Active,scene,Root.sense,Root.condition,Present]

theorem excluded (i : Input) : ¬ Substitute .study (scene i) := by
  simp [Substitute,scene,Site.licenses]

/-- Check the earlier masculine prediction within its stated scope. -/
theorem previous (i : Input) :
    results .study (scene i) .sg =
      if Present i ∧ i.arduous = false then [(.satr,"adhīyan")] else [] := by
  simp only [results_eq,excluded i,if_false,List.append_nil,ease i]
  rfl

def trial (i : Input) : KrtQualifications.PresentUse :=
  {beforeStep := .lat,afterStep := .lat,pada := .atmane,participant := i.agent,
   target := .agrees i.head .first,act := 0}

/-- Regulated option for this attested construction alone. The finite
branch is visible here and is never declined as a participle. -/
theorem options (i : Input) :
    Participle.options (trial i) =
      if i.agent = i.head then [.shanac,.lat] else [] := by
  have noForce : ¬ Participle.Forced (trial i) := by
    simp [Participle.Forced,KrtQualifications.Pointing,trial]
  by_cases h : i.agent = i.head
  · rw [if_pos h]
    exact Participle.optional _ ⟨rfl,by simp [trial,h],noForce⟩
  · simp [Participle.options,Participle.replace_iff,Participle.stay_iff,
      Participle.Replaces,Participle.Stays,noForce,Participle.General,
      show (trial i).target = .agrees i.head .first from rfl,
      show (trial i).participant = i.agent from rfl,Ne.symm h,h]

def histories (i : Input) : List Affix :=
  grants .study (scene i) ++
    if B045.ordinaryPresent i.event i.now == some .lat && i.denotes == .agent &&
      (Participle.options (trial i)).contains .shanac then [.sanac] else []

-- connects: Panini.Derivation.ParticipleChoice | Panini.Whole.SatChoice | histories_eq | Restore just the attested first-case middle alternative on the same study event without relaxing ease for direct śatṛ.
theorem histories_eq (i : Input) :
    histories i = (if Present i ∧ i.arduous = false then [.satr] else []) ++
      (if Present i then [.sanac] else []) := by
  have m : Tense.Sign.shanac ∈ Participle.options (trial i) ↔ i.agent = i.head := by
    rw [options]
    split <;> simp_all
  simp only [histories,grants_eq,excluded,if_false,List.append_nil,ease,
    Bool.and_eq_true,beq_iff_eq,B045.presentExactly,and_true,List.contains_iff,m,
    and_assoc,Present,Root.direct]

/-- No input short-a stem or ugit flag. Recover the word and deleted
markers from the same suffix and phonological history. The sat field
in Feminines means the numeral designation ṣaṭ under 4.1.10. -/
def nominal (g : B063.Gender) (a : Affix) (xs : B163.Stem) : Feminines.Stem :=
  let text := if a = .satr then Integration.Nasal.spell (B163.satrStem xs) else ana xs
  let desc := match verbal a with
    | .otherVerbal label marks => (label,marks)
    | _ => ("",[])
  {word := text,citation := text,gender := g,terminal := [⟨.affix,desc.2⟩],
   suffixName := desc.1,sat := false}

def frontPhones (a : Affix) := (front .study a).filterMap Grammar.Phonemes.readSLP?

def spine : B163.Stem := [.listed .a,.listed .dh,.ii,.listed .y]

theorem decoded (a : Affix) : frontPhones a = [spine] := by
  rw [frontPhones,(fronts .study a).2]
  rfl

def nasalSite (xs : B163.Stem) : NasalPositions.Part :=
  ⟨B163.satrStem xs,true,false,false,.nadi,.other,
    if B163.endsInA xs then .merged else .suffixOnly⟩

/-- Even though the segment immediately before t is a, the necessary
vowel of the base is missing. This holds for every such base. -/
theorem no_num (xs : B163.Stem) (h : B163.endsInA xs = false) :
    (nasalSite xs).word.dropLast.getLast? = some (.listed .a) ∧
    NasalPositions.longI (nasalSite xs) = false := by
  constructor
  · simp [nasalSite,B163.satrStem,h,List.append_assoc]
  · rw [Bool.eq_false_iff]
    intro m
    have n := (NasalPositions.longI_ok _).mp m
    simp [NasalPositions.LongI,nasalSite,h] at n

abbrev Proposal := Striya.Ground × Striya.Base × String

def proposals (s : Feminines.Stem) : List Proposal :=
  if Feminines.run Feminines.suppress ⟨s,s.word,.vetoAll⟩ then []
  else Striya.candidates s .nom .sg

-- connects: Panini.Certified.Feminines | Panini.Whole.StriyaSlot | proposals_iff | Apply the prohibition to the same stem before a licensed feminine suffix supports nominative su.
theorem proposals_iff (s : Feminines.Stem) (k : Striya.Ground)
    (b : Striya.Base) (u : String) :
    (k,b,u) ∈ proposals s ↔
      ¬ (s.sat = true ∨ Feminines.Svasradi s) ∧ Striya.Grounded s k ∧
      b = ⟨s.word,k.basis⟩ ∧ u = "su" := by
  have sub : B063.sup .nom .sg = "su" := rfl
  simp only [proposals,List.mem_ite_nil_left,Feminines.exactSuppression.iff_spec,
    Feminines.suppressionSpec,Feminines.Puts,and_true,Striya.exact,sub]
  exact ⟨fun ⟨n,g,h⟩ => ⟨fun bad => n ⟨g.1,bad⟩,g,h⟩,
    fun ⟨n,g,h⟩ => ⟨fun bad => n bad.2,g,h⟩⟩

theorem names_differ (g : B063.Gender) (a : Affix) (xs : B163.Stem)
    (sat : a.sat = true) :
    proposals {nominal g a xs with sat := a.sat} = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨k,b,u⟩ h
  exact ((proposals_iff _ k b u).mp h).1 (.inl sat)

def iLoss : LexicalChanges.LossSite :=
  ⟨[.p .t],.ii,.ngi,.su,false,.p .s,[],[.p .t,.ii]⟩

/-- Partial domain of the phonological operation is explicit. Only
the ṅīp path where no long-ī nasal rule applies is continued here.
The ṭāp path joins a + ā in Striya.realize before the loss of su. -/
def finish (xs : B163.Stem) (b : Striya.Base) (u : String) : Option String :=
  match b.source with
  | .ngip =>
    if u == "su" && !NasalPositions.longI (nasalSite xs) &&
       AgeStem.audible .ngip == [B008.oral .ii] &&
       EkaCopy.residue .nominative == [.c .s] && LexicalChanges.loss68 iLoss
    then some (b.body ++ String.join ((AgeStem.audible .ngip).map AgeStem.spell))
    else none
  | .tap =>
    if B063.endsIn b.body 'a' && AgeStem.audible .tap == [B008.oral .aa]
    then Striya.realize b.body.toList.dropLast u else none
  | _ => none

theorem finish_marked (xs : B163.Stem) (h : B163.endsInA xs = false) :
    finish xs ⟨Integration.Nasal.spell (B163.satrStem xs),.ngip⟩ "su" =
      some (Integration.Nasal.spell (B163.satrStem xs) ++ "ī") := by
  have d : LexicalChanges.loss68 iLoss = true := by
    apply (LexicalChanges.exactEnding.iff_spec _).mpr
    exact ⟨.inl ⟨rfl,.inr (.inl ⟨rfl,rfl⟩)⟩,by decide,rfl,rfl⟩
  simp only [finish,(no_num xs h).2,d]
  rfl

theorem finish_regular (p : List Char) :
    finish spine ⟨String.mk (p ++ ['a']),.tap⟩ "su" = some (String.mk (p ++ ['ā'])) := by
  have e : B063.endsIn (String.mk (p ++ ['a'])) 'a' = true := by simp [B063.endsIn]
  simp only [finish,e]
  change Striya.realize (p ++ ['a']).dropLast "su" = _
  rw [List.dropLast_concat]
  exact Striya.realized p .subject

def realize (gender : B063.Gender) (a : Affix) : List ((Affix × Striya.Ground) × String) :=
  (frontPhones a).flatMap fun xs =>
    (proposals (nominal gender a xs)).filterMap fun (k,b,u) =>
      (finish xs b u).map fun w => ((a,k),w)

private theorem other (g : B063.Gender) (a : Affix) (xs : B163.Stem)
    (h : g ≠ .feminine) : proposals (nominal g a xs) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨k,b,u⟩ m
  exact h ((proposals_iff _ k b u).mp m).2.1.1.2

private theorem one (s : Feminines.Stem) (k : Striya.Ground)
    (live : Feminines.run Feminines.suppress ⟨s,s.word,.vetoAll⟩ = false)
    (single : Striya.grounds s = [k]) :
    proposals s = [(k,Striya.base s k,"su")] := by
  rw [proposals,if_neg (by simp [live]),Striya.candidates,single,List.flatMap_cons,
    Striya.once _ _ _ (Striya.basis s k)]
  rfl

-- connects: Panini.Derivation.ParticipleChoice | Panini.Whole.StriyaGround | direct_form | The verbal ṛ marker survives iyaṅ as evidence for ṅīp on the t-final stem.
-- connects: Panini.Certified.NasalPositions | Panini.Certified.LexicalChanges | direct_form | The a of śatṛ alone fails the nasal test, then long feminine ī removes su.
theorem direct_form (g : B063.Gender) :
    realize g .satr =
      if g = .feminine then [((.satr,.marked),"adhīyatī")] else [] := by
  rw [realize,decoded,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  by_cases h : g = .feminine
  · subst g
    rw [one (nominal .feminine .satr spine) .marked rfl rfl]
    change ((finish spine ⟨Integration.Nasal.spell (B163.satrStem spine),.ngip⟩ "su").map
      (fun w => ((Affix.satr,Striya.Ground.marked),w))).toList = _
    rw [finish_marked spine rfl]
    rfl
  · rw [other g _ _ h,if_neg h]
    rfl

-- connects: Panini.Derivation.ParticipleChoice | Panini.Whole.StriyaSurface | middle_form | The actual āna stem takes ṭāp and reaches long ā after contact and loss of nominative su.
theorem middle_form (g : B063.Gender) :
    realize g .sanac =
      if g = .feminine then [((.sanac,.aOrList),"adhīyānā")] else [] := by
  rw [realize,decoded,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  by_cases h : g = .feminine
  · subst g
    rw [one (nominal .feminine .sanac spine) .aOrList rfl rfl]
    change ((finish spine ⟨String.mk ("adhīyān".toList ++ ['a']),.tap⟩ "su").map
      (fun w => ((Affix.sanac,Striya.Ground.aOrList),w))).toList = _
    rw [finish_regular "adhīyān".toList]
    rfl
  · rw [other g _ _ h,if_neg h]
    rfl

abbrev Path := Affix × Striya.Ground

def derive (i : Input) : List (Path × String) :=
  (histories i).flatMap (realize i.gender)

def Domain (i : Input) := Present i ∧ i.gender = .feminine

instance (i : Input) : Decidable (Domain i) := by unfold Domain; infer_instance

/-- Describe the allowed endpoints directly from agent, time, effort
and gender. Neither an affix history nor a feminine base is supplied. -/
def Reading (i : Input) (path : Path) (w : String) :=
  Domain i ∧
    ((i.arduous = false ∧ path = (.satr,.marked) ∧ w = "adhīyatī") ∨
    (path = (.sanac,.aOrList) ∧ w = "adhīyānā"))

def active : Path := (.satr,.marked)
def middle : Path := (.sanac,.aOrList)

theorem derive_eq (i : Input) :
    derive i = if Domain i then
      (if i.arduous then [] else [(active,"adhīyatī")]) ++ [(middle,"adhīyānā")]
      else [] := by
  by_cases p : Present i <;> by_cases f : i.gender = .feminine <;> cases e : i.arduous <;>
    simp [derive,histories_eq,p,e,Domain,direct_form,middle_form,f,active,middle]

-- connects: Panini.Derivation.ParticipleChoice | Panini.Whole.StriyaSlot | derive_iff | The same event supplies two distinct nominative singular feminine paths, and effort disables exactly the ṛ-marked one.
-- connects: Panini.Whole.SatChoice | Panini.Whole.StriyaSurface | derive_iff | The first-case study replacement reaches the long-ā nominative on the same evidence that licenses its middle analysis.
theorem derive_iff (i : Input) (path : Path) (w : String) :
    (path,w) ∈ derive i ↔ Reading i path w := by
  by_cases d : Domain i <;> cases e : i.arduous <;>
    simp [derive_eq,Reading,d,e,active,middle]

theorem progress (i : Input) : Domain i ↔ ∃ p w, Reading i p w := by
  constructor
  · exact fun h => ⟨middle,"adhīyānā",h,.inr ⟨rfl,rfl⟩⟩
  · rintro ⟨_,_,d,_⟩
    exact d

def grammar : Pass Input Path String :=
  ⟨Domain,Reading,derive,derive_iff,progress⟩

theorem productive (i : Input) : Domain i ↔ derive i ≠ [] := grammar.productive i

theorem rejected (i : Input) : derive i = [] ↔ ¬ Domain i := by
  by_cases d : Domain i <;> cases e : i.arduous <;> simp [derive_eq,d,e]

/-- No search fuel. There are two possible histories, one decoded base
per history, a three-ground scan, and the finite suP recital. The
endpoint list preserves exactly the surviving histories. -/
theorem bounded (i : Input) : (derive i).length ≤ 2 := by
  by_cases d : Domain i <;> cases e : i.arduous <;> simp [derive_eq,d,e]

theorem identified (i j : Input) (p q : Path) (w : String)
    (hi : (p,w) ∈ derive i) (hj : (q,w) ∈ derive j) : p = q := by
  rcases ((derive_iff ..).mp hi).2 with ⟨_,rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases ((derive_iff ..).mp hj).2 with ⟨_,rfl,h⟩ | ⟨rfl,h⟩ <;>
      first | rfl | contradiction

/-- The earlier masculine and new feminine analyses are alternatives
over a shared event. A change of grammatical gender does not create
a new easy-agent reading. -/
theorem transfer (i : Input) :
    (active,"adhīyatī") ∈ derive i ↔ i.gender = .feminine ∧
      (.satr,"adhīyan") ∈ results .study (scene i) .sg := by
  simp [derive_iff,Reading,Domain,active,previous,List.mem_ite_nil_right,
    and_assoc,and_left_comm,and_comm]

/-- The old first-case gate filters out a form its own inflector can
realize. The present extension supplies it under the attested reading. -/
theorem first_case (i : Input) :
    (.sanac,"adhīyānaḥ") ∉ results .study (scene i) .sg ∧
    ((middle,"adhīyānā") ∈ derive i ↔
      i.gender = .feminine ∧ .sanac ∈ histories i ∧
        "adhīyānaḥ" ∈ inflect .study .sanac .nom .sg) := by
  have m : inflect .study .sanac .nom .sg = ["adhīyānaḥ"] :=
    middle_cells .study .nom .sg rfl
  simp [previous,List.mem_ite_nil_right,derive_iff,Reading,middle,Domain,
    histories_eq,m,and_comm]

def exampleScene : Input :=
  {event := ⟨2,7⟩,now := 2,agent := 4,head := 4}

theorem worked (objectId : Nat) :
    phrases .recitation (scene exampleScene) .sg objectId = [("pārāyaṇam","adhīyan")] ∧
    Participle.options (trial exampleScene) = [.shanac,.lat] ∧
    derive exampleScene = [(active,"adhīyatī"),(middle,"adhīyānā")] := by
  refine ⟨?_,?_,?_⟩
  · change (results .study (scene exampleScene) .sg).flatMap
      (fun (a,y) => (objectForms .recitation a objectId).map (·,y)) = _
    rw [previous]
    rfl
  · rw [options]
    rfl
  · rw [derive_eq]
    rfl

/-- The first control changes only effort. No finite form is rejected.
The second tests the tempting analogy with thematic pacantī. -/
theorem controls :
    derive {exampleScene with arduous := true} = [(middle,"adhīyānā")] ∧
    (active,"adhīyantī") ∉ derive exampleScene ∧
    derive {exampleScene with head := 5} = [] ∧
    derive {exampleScene with now := 7} = [] ∧
    derive {exampleScene with denotes := .object} = [] ∧
    derive {exampleScene with gender := .masculine} = [] := by
  simp [derive_eq,Domain,Present,exampleScene,active,middle]

end Panini.Whole.PresentWitness
