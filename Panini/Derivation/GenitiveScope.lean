import Panini.Derivation.PreverbRoles
import Panini.Batch.B022
import Panini.Batch.B072
import Panini.Batch.B126
import Panini.Batch.B132
import Panini.Batch.B182

/-!
# Case, construction and the information lost in a spelling

A single dependent with a supplied semantic analysis is inflected and
retains its case and number. For comparison we count distinct members
of the standard. For a simple possessor we take the same individuals as
owners. In both cases we ask whether the dependency can also be expressed
by a genitive tatpuruṣa. Only that route is tested.

The adjective, time and address constructions below are separate ways of
giving the same inflection engine its input. Apart from the explicit
singular address operation, surface forms use the ordinary short-a stem
model in Paradigm, with its guard, ṇatva and pause variants. We assume
compatible lexical senses and relations still to be marked. Empty output
rejects a local analysis. There is no parse of arbitrary strings, external
sandhi, or claim that these are the only constructions of a word.

Readings and examples follow the Kāśikā ad 2.3.41–50 and 2.2.10.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.10.htm
-/

namespace Panini.Derivation.GenitiveScope

open Batch Grammar Integration
open B063 (Case Count)
open Paradigm (Gender Cell)
open CaseRealization (generate fixed analyze)

abbrev Spellings := List (Cell × String)

/-- Notice that the same stem can be the genitive standard in one
reading and a possessor in another. The head and dependent have
different referents and the head is a simple, ordinary noun. -/
inductive Sense where
  | owner
  | comparison (selected : List Nat) (byWhat : B022.Criterion)
  deriving DecidableEq, Repr

def Sense.rows (s : Sense) (group : List Nat) : Roles.Choices :=
  match s with
  | .owner => fun n =>
    (B026.nominal [.extra .owner] n).toList.map (fun w => Roles.nominalRow w.ending.row)
  | .comparison p _ => CaseRealization.comparison p group

def Sense.relation : Sense → B022.Relation
  | .owner => .possession
  | .comparison _ k => .fromGroup k

def attachments (s : Sense) (dep head : String) (c : Case) : List (Option B022.Members) :=
  if c = .gen then B022.pairReadings dep head .simple .ordinary s.relation
  else [none]

/-- Retain the source cell and its free spelling even alongside an
alternative pair of compound members. This is a record of the derivation,
not a claim that a genitive ending remains inside the compound. -/
def alternatives (s : Sense) (group : List Nat) (dep head : String) (g : Gender) :=
  (generate (s.rows group) dep g group.eraseDups.length).flatMap fun z =>
    (attachments s dep head z.1.1).map fun pair => (z, pair)

theorem attachment_iff (s : Sense) (dep head : String) (c : Case)
    (o : Option B022.Members) :
    o ∈ attachments s dep head c ↔
      o = none ∨ (s = .owner ∧ c = .gen ∧ o = some (dep,head)) := by
  cases s <;> cases c <;> simp [attachments, Sense.relation, (B022.group_selection _ _ _).1,
    (B022.group_selection _ _ .kind).2]

-- connects: Panini.Batch.B022 | Panini.Derivation.CaseRealization | recover | Inflectional analysis, number, relation and member order together characterize every generated record.
theorem recover (s : Sense) (group : List Nat) (dep head word : String) (g : Gender)
    (c : Case) (n : Count) (o : Option B022.Members) :
    (((c,n),word),o) ∈ alternatives s group dep head g ↔
      NumberCase.number? group.eraseDups.length = some n ∧
      (c,n) ∈ Paradigm.analyze dep g word ∧ c ∈ s.rows group (Roles.nominalCount n) ∧
      (o = none ∨ (s = .owner ∧ c = .gen ∧ o = some (dep,head))) := by
  simp only [alternatives, List.mem_flatMap, List.mem_map, Prod.mk.injEq, exists_eq_right_right,
    CaseRealization.generate_iff, CaseRealization.mem_analyze, attachment_iff]
  simp only [and_assoc]

-- coverage: 2.3.41 | same_genitive | Proper selection licenses the same genitive spellings as possession, irrespective of the criterion of selection.
-- coverage: 2.3.50 | same_genitive | A simple residual possessor has a genitive row at the number of distinct owners.
-- coverage: 2.2.10 | same_genitive | Only the possessive reading has a joined alternative for that very same genitive form.
-- connects: Panini.Batch.B026 | Panini.Batch.B022 | same_genitive | Evaluate the restriction on compounding after the case has been selected from the group relation.
theorem same_genitive {p group : List Nat} {x y : Nat} (hx : x ∈ p) (hy : y ∈ group)
    (inside : ∀ z ∈ p, z ∈ group) (outside : y ∉ p) (k : B022.Criterion)
    {dep b : String} (hb : Retroflex.base? dep = some b)
    (g : Gender) {n : Count} (hn : NumberCase.number? group.eraseDups.length = some n)
    (head word : String) (hw : word ∈ Paradigm.forms b g .gen n)
    (o : Option B022.Members) :
    ((((.gen,n),word),o) ∈ alternatives (.comparison p k) group dep head g ↔ o = none) ∧
    ((((.gen,n),word),o) ∈ alternatives .owner group dep head g ↔
      o = none ∨ o = some (dep,head)) := by
  simp [recover, hn, Paradigm.analyze, hb, Paradigm.mem_search_iff, hw,
    Sense.rows, CaseRealization.comparison, B026.partOfWhole hx hy inside outside,
    fixed, B026.nominal, B026.links, B026.inflect, Roles.nominalRow]

/-- Forget the source cell. A shared surface between two readings
requires the second cell to be in the first cell's syncretism class. -/
theorem shared {stem b : String} (hb : Retroflex.base? stem = some b)
    {g : Gender} {q r : Roles.Choices} {k l : Nat} {c d : Case} {n m : Count} {w : String}
    (h : ((c,n),w) ∈ generate q stem g k) (j : ((d,m),w) ∈ generate r stem g l) :
    (d,m) ∈ Paradigm.readings g c n := by
  have h₁ := (CaseRealization.mem_analyze ..).mp ((CaseRealization.generate_iff ..).mp h).2
  have h₂ := (CaseRealization.mem_analyze ..).mp ((CaseRealization.generate_iff ..).mp j).2
  rw [← Paradigm.syncretism_iff b]
  simp only [Paradigm.analyze, hb, Paradigm.mem_search_iff] at h₁ h₂
  exact ⟨w,h₁.1,h₂.1⟩

-- coverage: 2.3.42 | separated | An external comparison can never have the same standard spelling as a proper selection for a fixed short-a stem, even with different counts.
-- connects: Panini.Batch.B026 | Panini.Grammar.Paradigm | separated | The ablative cannot coincide with either partitive case, including across different group sizes and pause variants.
theorem separated {p s q t : List Nat} {x y i j : Nat}
    (hx : x ∈ p) (hy : y ∈ s) (inside : ∀ z ∈ p, z ∈ s) (outside : y ∉ p)
    (hi : i ∈ q) (hj : j ∈ t) (apart : ∀ z ∈ q, z ∉ t)
    {stem b : String} (hb : Retroflex.base? stem = some b)
    {g : Gender} {c d : Case} {n m : Count} {w : String}
    (a : ((c,n),w) ∈ CaseRealization.compareForms p s stem g)
    (e : ((d,m),w) ∈ CaseRealization.compareForms q t stem g) : False := by
  have collision := shared hb a e
  have ha := (CaseRealization.mem_analyze ..).mp ((CaseRealization.generate_iff ..).mp a).2
  have he := (CaseRealization.mem_analyze ..).mp ((CaseRealization.generate_iff ..).mp e).2
  have hc := ha.2
  have hd := he.2
  simp [CaseRealization.comparison, B026.partOfWhole hx hy inside outside,
    B026.twoSeparateGroups hi hj apart, fixed, Roles.nominalRow] at hc hd
  subst d
  rcases hc with rfl | rfl <;> cases g <;> cases n <;> simp [Paradigm.readings] at collision

/-! ## How a particle changes praise

For praise, the target is a landmark if an associated prati is given.
The Kāśikā's extension to pari and anu is included. With any marked
input we require an actual particle analysis on that particular target.
We do not infer a fallback reading for a stray marker.
On a bare reading there is no particle dependency to check. The input
already supplies the target of praise or attachment.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.43.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/2/2.3.8.htm
-/

def adjective (a : B026.Adjective) (s : B026.Reading)
    (marked : Option B024.Particle) (target query : Nat) : List Case :=
  let bare := (B026.adjectiveCases a s marked.isSome).map Roles.nominalRow
  match marked with
  | none => bare
  | some p =>
    if (a = .sadhu ∨ a = .nipuna) ∧ s = .praise then
      bare ++ PreverbRoles.casesFor p .landmark target query
    else []

-- coverage: 2.3.43 | marked_praise | Praising with sādhu or nipuṇa gives a bare locative, displaced by accusative for the marked target, including pari and anu.
-- coverage: 2.3.8 | marked_praise | On this construction the associated landmark alone receives the particle's accusative.
-- connects: Panini.Batch.B026 | Panini.Derivation.PreverbRoles | marked_praise | The particle blocks the original locative and supplies the replacement case through its own dependency.
theorem marked_praise (a : B026.Adjective) (s : B026.Reading) (p : B024.Particle)
    (target query : Nat) :
    (adjective a s none target query = [.loc] ↔
      (a = .sadhu ∨ a = .nipuna) ∧ s = .praise) ∧
    adjective a s (some p) target query =
      if (a = .sadhu ∨ a = .nipuna) ∧ s = .praise ∧
        target = query ∧ p ∈ [.prati,.pari,.anu] then [.acc] else [] := by
  constructor
  · simp only [adjective]; cases a <;> cases s <;> decide
  · by_cases eligible : (a = .sadhu ∨ a = .nipuna) ∧ s = .praise
    · rw [adjective]
      simp only [eligible, if_true, Option.isSome_some, B026.adjectiveCases, List.map_nil,
        List.nil_append, ← and_assoc]
      cases p <;> by_cases eq : target = query <;>
        simp [-List.filterMap_eq_nil_iff, PreverbRoles.casesFor, eq, eligible.1, eligible.2] <;> rfl
    · simp [adjective, eligible, ← and_assoc]

def adjForms (a : B026.Adjective) (s : B026.Reading)
    (marked : Option B024.Particle) (t x : Nat) (stem : String) (g : Gender) (k : Nat) :=
  generate (fixed (adjective a s marked t x)) stem g k

/-- A changed case here need not change the audible form if the count
is also unknown. Only neuter locative singular and accusative dual can
coincide. The gender and stem are fixed across readings. -/
-- connects: Panini.Derivation.PreverbRoles | Panini.Grammar.Paradigm | praise_collision | Recover which unmarked and marked praise constructions can share a spelling at distinct counts.
theorem praise_collision {stem b : String} (hb : Retroflex.base? stem = some b)
    (a : B026.Adjective) (ha : a = .sadhu ∨ a = .nipuna)
    (p : B024.Particle) (hp : p ∈ [.prati,.pari,.anu]) (t : Nat)
    (g : Gender) (k l : Nat) (n m : Count) :
    (∃ w, ((.loc,n),w) ∈ adjForms a .praise none t t stem g k ∧
      ((.acc,m),w) ∈ adjForms a .praise (some p) t t stem g l) ↔
    k = 1 ∧ l = 2 ∧ g = .neuter ∧ n = .sg ∧ m = .du := by
  obtain ⟨bare, marked⟩ := marked_praise a .praise p t t
  rw [if_pos ⟨ha,rfl,rfl,hp⟩] at marked
  have only : (.acc,m) ∈ Paradigm.readings g .loc n ↔
      g = .neuter ∧ n = .sg ∧ m = .du := by
    cases g <;> cases n <;> cases m <;> decide
  constructor
  · rintro ⟨w,h,j⟩
    obtain ⟨rfl,rfl,rfl⟩ := only.mp (shared hb h j)
    exact ⟨(NumberCase.count_iff k).2.1.mp ((CaseRealization.generate_iff ..).mp h).1,
      (NumberCase.count_iff l).2.2.1.mp ((CaseRealization.generate_iff ..).mp j).1,
      rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,hg,hn,hm⟩
    obtain ⟨w,h,j⟩ := (Paradigm.syncretism_iff b ..).mpr (only.mpr ⟨hg,hn,hm⟩)
    subst n m
    refine ⟨w, ?_, ?_⟩ <;>
      simp [adjForms, marked, bare.mpr ⟨ha,rfl⟩, CaseRealization.generate_iff,
        CaseRealization.mem_analyze, Paradigm.analyze, hb, Paradigm.mem_search_iff,
        fixed, h, j, NumberCase.number?] <;> rfl

-- coverage: 2.3.44 | eager_exact | The two cases of attachment with prasita and utsuka remain distinct at every number, even across different counts.
-- connects: Panini.Batch.B026 | Panini.Grammar.Paradigm | eager_exact | The two adjective rows are both available but never sound alike on either supported short-a paradigm.
theorem eager_exact (a : B026.Adjective) (s : B026.Reading) (t : Nat)
    {stem b : String} (hb : Retroflex.base? stem = some b)
    (g : Gender) (k l : Nat) (n m : Count) :
    (adjective a s none t t = [.instr,.loc] ↔
      (a = .prasita ∨ a = .utsuka) ∧ s = .attachment) ∧
    ¬ (∃ w, ((.instr,n),w) ∈ adjForms a s none t t stem g k ∧
      ((.loc,m),w) ∈ adjForms a s none t t stem g l) := by
  constructor
  · simp only [adjective]; cases a <;> cases s <;> decide
  · rintro ⟨w,h,j⟩
    have contra := shared hb h j
    cases n <;> cases g <;> simp [Paradigm.readings] at contra

theorem adjective_examples :
    adjForms .utsuka .attachment none 0 0 "keśa" .masc 4 =
      [((.instr,.pl),"keśaiḥ"), ((.loc,.pl),"keśeṣu")] ∧
    adjForms .nipuna .praise none 2 2 "deva" .masc 1 = [((.loc,.sg),"deve")] ∧
    adjForms .nipuna .praise (some .prati) 2 2 "deva" .masc 1 = [((.acc,.sg),"devam")] ∧
    adjForms .nipuna .praise (some .prati) 2 1 "deva" .masc 1 = [] ∧
    adjForms .nipuna .factual none 2 2 "deva" .masc 1 = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-! ## A time associated with a nakṣatra

A designation of a time is different from the case of the resulting
time word in a sentence. Start with the stellar instrumental in B072.
Retain the derivation when choosing the outer case. Only the lup branch
is inflected on the original star stem. There is no assumption that a
derivative with a visible suffix still has that stem or gender.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.4.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.45.htm
-/

def formation : B072.Result → B026.Derivation
  | .keep _ => .overt
  | .lup _ => .lup
  | .luk _ => .luk

def stellar (s : B072.Star) (i : B072.Interval) (u : B072.Use) (r : B026.Role) :=
  (B072.timeOf (.star s) i u).flatMap fun d =>
    (B026.starCases true (formation d) r).map fun c => (d, Roles.nominalRow c)

def elides (s : B072.Star) (i : B072.Interval) (u : B072.Use) : Bool :=
  decide (i = .whole ∨ (u = .name ∧ (s = .sravana ∨ s = .asvattha)))

-- coverage: 4.2.3 | stellar_exact | The instrumental relation generates aṇ for an interval associated with one of the five sampled stars.
-- coverage: 4.2.4 | stellar_exact | An undivided time forces lup and opens the two-case locus reading.
-- coverage: 4.2.5 | stellar_exact | For specified intervals naming permits this extension only with Śravaṇa and Aśvattha.
-- coverage: 2.3.45 | stellar_exact | In the locus role the extra instrumental appears precisely when the actual derivation has lup.
-- connects: Panini.Batch.B072 | Panini.Batch.B026 | stellar_exact | Derive the suffix history and keep it on every alternative in the outer case decision.
theorem stellar_exact (s : B072.Star) (i : B072.Interval) (u : B072.Use) :
    stellar s i u .locus =
      if elides s i u then [(.lup .«aṇ», .instr),(.lup .«aṇ», .loc)]
      else [(.keep .«aṇ», .loc)] := by
  cases s <;> cases i <;> cases u <;> rfl

theorem stellar_both (s : B072.Star) (i : B072.Interval) (u : B072.Use)
    (r : B026.Role) :
    (∃ d, (d, Case.instr) ∈ stellar s i u r ∧ (d, Case.loc) ∈ stellar s i u r) ↔
      elides s i u = true ∧ r = .locus := by
  cases r with
  | locus => rw [stellar_exact]; cases elides s i u <;> simp
  | object | instrument =>
    simp [stellar, B026.starCases, B026.ordinary, Roles.nominalRow]

def pusya (i : B072.Interval) : Spellings :=
  let cs := (stellar .pusya i .descriptive .locus).filterMap fun
    | (.lup _, c) => some c
    | _ => none
  generate (fixed cs) "puṣya" .masc 1

-- connects: Panini.Batch.B072 | Panini.Grammar.Paradigm | pusya_exact | Puṣya in temporal locus use after lup gives puṣyeṇa with ṇatva and puṣye, while the original stem is not reused after overt aṇ.
theorem pusya_exact (i : B072.Interval) :
    pusya i = if i = .whole then [((.instr,.sg),"puṣyeṇa"), ((.loc,.sg),"puṣye")]
      else [] := by
  cases i <;> rfl

/-! ## What changes in address?

Masculine ordinary short-a stems only, e.g. devadatta. The formal
singular s of su disappears in address. Other forms use the paradigm
at the case and number selected by B026. We retain the word and ending
designations for the subsequent accent decision. Long-distance calls,
repetition, special lexical accents, and Vedic inflection are excluded.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.69.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.198.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/01/
-/

def column : B026.Count → Count
  | .singular => .sg | .dual => .du | .plural => .pl

/-- Probe the adjacent s only on the su slot. -/
def loss (w : B026.Word) :=
  w.ending.row == .nom && w.ending.number == .singular &&
    (B126.vocativeResidue w.ending.sambuddhi (.p .a) (.p .s) []).isEmpty

def spell (base : String) (w : B026.Word) :=
  if loss w then [base ++ "a"]
  else Paradigm.forms base .masc (Roles.nominalRow w.ending.row) (column w.ending.number)

def nominal (parts : List B026.Content) (stem : String) (k : Nat) :
    List (B026.Word × String) :=
  match Retroflex.base? stem, NumberCase.number? k with
  | some b, some n =>
    (B026.nominal parts (Roles.nominalCount n)).toList.flatMap fun w =>
      (spell b w).map (fun x => (w,x))
  | _, _ => []

-- coverage: 2.3.49 | loss_iff | Sambuddhi, hence singular su loss in this paradigm, can be recovered exactly from the extracted address link and number.
-- coverage: 6.1.69 | loss_iff | After short a only the designated singular address loses its s.
-- connects: Panini.Batch.B026 | Panini.Batch.B126 | loss_iff | The operational deletion condition is equivalent to a singleton address link and singular number.
theorem loss_iff (parts : List B026.Content) (n : B026.Count) :
    (∃ w, B026.nominal parts n = some w ∧ loss w = true) ↔
      B026.links parts = [.address] ∧ n = .singular := by
  unfold B026.nominal
  cases B026.links parts with
  | nil => cases n <;> simp [B026.inflect, loss, B126.vocativeResidue]
  | cons a tail =>
    cases tail with
    | nil =>
      cases a with
      | argument r => cases r <;> cases n <;> simp [B026.ordinary, B026.inflect, loss]
      | _ => cases n <;> simp [B026.inflect, loss, B126.vocativeResidue] <;> decide
    | cons b bs => cases a <;> simp

def plain (parts : List B026.Content) : Roles.Choices :=
  fun n => (B026.nominal parts n).toList.map (fun w => Roles.nominalRow w.ending.row)

def asCell (z : B026.Word × String) : Cell × String :=
  ((Roles.nominalRow z.1.ending.row, column z.1.ending.number), z.2)

/-- All ordinary rows, including every rejection, agree with the existing
non-address case generator. Address is also compatible with that engine
in the dual and plural. -/
-- connects: Panini.Batch.B026 | Panini.Derivation.CaseRealization | ordinary_agreement | Agreement for every input list and count away from singular address, including failed stem parses and competing links.
theorem ordinary_agreement (parts : List B026.Content) (stem : String) (k : Nat)
    (h : B026.links parts ≠ [.address] ∨ k ≠ 1) :
    (nominal parts stem k).map asCell = generate (plain parts) stem .masc k := by
  cases hb : Retroflex.base? stem with
  | none => simp [nominal, generate, hb]
  | some b =>
    cases hn : NumberCase.number? k with
    | none => simp [nominal, generate, hb, hn]
    | some n =>
      cases hw : B026.nominal parts (Roles.nominalCount n) with
      | none => simp [nominal, generate, hb, hn, plain, hw]
      | some w =>
        have hl : loss w = false := by
          apply Bool.eq_false_iff.mpr
          intro hl
          obtain ⟨h₁,h₂⟩ := (loss_iff ..).mp ⟨w,hw,hl⟩
          have h₃ : n = .sg := by cases n <;> first | rfl | contradiction
          rcases h with h | h
          · exact h h₁
          · exact h ((NumberCase.count_iff k).2.1.mp (h₃ ▸ hn))
        have cn : column w.ending.number = n := by
          unfold B026.nominal at hw
          split at hw <;> cases n <;> cases hw <;> rfl
        simp [nominal, generate, hb, hn, plain, hw, spell, hl, cn, asCell, Function.comp_def]

theorem address_forms {stem b : String} (hb : Retroflex.base? stem = some b)
    {k : Nat} {n : Count} (hn : NumberCase.number? k = some n)
    (parts : List B026.Content) (ha : B026.links parts = [.address]) :
    nominal parts stem k =
      (if n = .sg then [b ++ "a"] else Paradigm.forms b .masc .nom n).map
        (fun x => (B026.inflect .nom (Roles.nominalCount n) true, x)) := by
  simp only [nominal, hb, hn, B026.nominal, ha]
  cases n <;> simp [spell, loss, B026.inflect, Roles.nominalCount, (show B126.vocativeResidue true (.p .a) (.p .s) [] = [] from rfl),
    column, Roles.nominalRow] <;> rfl

-- coverage: 2.3.47 | address_sound | The nominative in address has the same spelling as plain first case in dual and plural alone, retaining the word designation in all numbers.
-- connects: Panini.Batch.B126 | Panini.Grammar.Paradigm | address_sound | Compare the loss branch to the standard first-case output, including the two unchanged non-singular endings.
theorem address_sound {stem b : String} (hb : Retroflex.base? stem = some b)
    {k : Nat} {n : Count} (hn : NumberCase.number? k = some n)
    (bare called : List B026.Content) (hb₀ : B026.links bare = [])
    (ha : B026.links called = [.address]) :
    (nominal called stem k).map Prod.snd = (nominal bare stem k).map Prod.snd ↔
      n ≠ .sg := by
  rw [address_forms hb hn called ha]
  have hm : (nominal bare stem k).map Prod.snd = Paradigm.forms b .masc .nom n := by
    simp only [nominal, hb, hn, B026.nominal, hb₀]
    cases n <;> simp [spell, loss, B126.vocativeResidue, Roles.nominalRow, column, B026.inflect,
      Roles.nominalCount, Function.comp_def]
  rw [hm]
  cases n with
  | sg =>
    have single : Paradigm.forms b .masc .nom .sg = [b ++ "aḥ"] := by
      unfold Paradigm.forms
      cases (Retroflex.nasalAfter b == 'R') <;> rfl
    simp [single]
    intro e
    have he := congrArg String.length e
    simp at he
    exact (by decide : "a".length ≠ "aḥ".length) he
  | du | pl => simp [Function.comp_def]

/-! ## A second way to recover a call

Word designation controls initial accent even when a dual or plural
ending does not change. Test that word in isolation and after another
word away from the start of a metrical foot. A prior pitch pattern
belongs to the completed form, with one entry per vowel. We assume
ordinary nonpronominal nouns and the simple non-repeated address
construction. No prior lexical accent is inferred from the spelling.
-/

def vocNumber : B026.Count → B132.Number
  | .singular => .sg | .dual => .du | .plural => .pl

def accentRow : B026.Vibhakti → B132.CaseRow
  | .nom => .nom | .acc => .acc | _ => .oblique

def accent (w : B026.Word) (prior : B132.Pattern) :=
  let n := vocNumber w.ending.number
  B132.nominal .other (if w.amantrita then .address n (!loss w)
    else .sup (accentRow w.ending.row) n true) prior

def pitch : B132.Tone → B182.Pitch
  | .udatta => .high | .low => .low | .svarita => .falling

def recite (w : B026.Word) (x : String) (prior : B132.Pattern)
    (left : List B182.Prior) (footStart : Bool) : List B182.Word :=
  if B182.slots x.toList = prior.length then
    B182.realize ⟨left,footStart,[]⟩ .whole (if w.amantrita then .vocative else .other)
      ⟨x, some ((accent w prior).map pitch)⟩
  else []

def spoken (parts : List B026.Content) (stem : String) (k : Nat) (prior : B132.Pattern)
    (left : List B182.Prior) (footStart : Bool) :=
  (nominal parts stem k).flatMap fun z => recite z.1 z.2 prior left footStart

-- coverage: 2.3.48 | recover_address | For every supported word, a change under the two positional accent tests recovers its address link at all three numbers.
-- coverage: 6.1.198 | recover_address | In isolation every address resets the first vowel to high even after loss of the singular ending.
-- coverage: 8.1.19 | recover_address | After another word away from foot onset all address pitches become low without changing the spelling.
-- connects: Panini.Batch.B026 | Panini.Batch.B132 | recover_address | Use the word designation to set the initial peak irrespective of the ending designation.
-- connects: Panini.Batch.B132 | Panini.Batch.B182 | recover_address | The word-level reset becomes observable by comparing an isolated reading with the same word after a pada.
theorem recover_address (parts : List B026.Content) (n : B026.Count) (w : B026.Word)
    (hw : B026.nominal parts n = some w) (x : String) (t : B132.Tone) (ts : B132.Pattern)
    (fit : B182.slots x.toList = ts.length + 1) (prev : B182.Prior) (ps : List B182.Prior) :
    (recite w x (t::ts) [] false ≠ recite w x (t::ts) (prev::ps) false ↔
      B026.links parts = [.address]) ∧
    (B026.links parts = [.address] →
      recite w x (t::ts) [] false =
        [⟨x, some (.high :: List.replicate ts.length .low)⟩] ∧
      recite w x (t::ts) (prev::ps) false = [B182.unaccented x]) := by
  change B182.slots x.data = ts.length + 1 at fit
  have ha := B026.calledWord parts n
  simp only [hw, Option.some.injEq, exists_eq_left'] at ha
  rw [← ha]
  cases flag : w.amantrita with
  | false =>
    simp [recite, fit, flag, B182.realize, B182.request]
  | true =>
    have h : recite w x (t::ts) [] false =
        [⟨x, some (.high :: List.replicate ts.length .low)⟩] := by
      simp [recite, fit, flag, B182.realize, B182.request, accent,
        B132.vocative_resets, B132.lows, pitch]
    have l : recite w x (t::ts) (prev::ps) false = [B182.unaccented x] := by
      simp [recite, fit, flag, B182.addressAfterWord, B182.unaccented]
    rw [h,l]
    simp [B182.unaccented, fit, List.replicate_succ]

/-- Prescribed input pitch is an illustrative prior. The position of
that prior has no effect in the three addresses. -/
theorem devadatta :
    let call := [B026.Content.extra .address]
    let prior := B132.acute 2 1
    spoken call "devadatta" 1 prior [] false =
      [⟨"devadatta",some [.high,.low,.low,.low]⟩] ∧
    spoken call "devadatta" 2 prior [] false =
      [⟨"devadattau",some [.high,.low,.low,.low]⟩] ∧
    spoken call "devadatta" 4 prior [.other] false =
      [⟨"devadattāḥ",some [.low,.low,.low,.low]⟩] ∧
    spoken [] "devadatta" 4 prior [.other] false =
      [⟨"devadattāḥ",some [.low,.low,.high,.low]⟩] ∧
    spoken call "devadatta" 1 prior [.other] true =
      [⟨"devadatta",some [.high,.low,.low,.low]⟩] ∧
    spoken call "devadatta" 1 [.udatta] [] false = [] ∧
    spoken (.extra .owner :: call) "devadatta" 1 prior [] false = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-! ## Reading a genitive or an unaddressed nominative -/

def uncalled (parts : List B026.Content) (stem : String) (k : Nat) (c : B026.Vibhakti) :=
  (nominal parts stem k).filterMap fun z =>
    if z.1.ending.row = c ∧ z.1.amantrita = false then some z.2 else none

-- coverage: 2.3.46 | plain_scope | The entire first-case paradigm survives the non-address filter exactly on intrinsic content, with no mark for a missing or unsupported analysis.
-- coverage: 2.3.50 | plain_scope | In the local links fragment, only possessor, whole or parent alone yields the genitive forms, excluding even a pair of such links.
-- connects: Panini.Batch.B026 | Panini.Grammar.Paradigm | plain_scope | Determine both surface rows directly from the extracted links at every count, including the genitive dual shared with locative.
theorem plain_scope {stem b : String} (hb : Retroflex.base? stem = some b)
    {k : Nat} {n : Count} (hn : NumberCase.number? k = some n)
    (parts : List B026.Content) :
    uncalled parts stem k .nom =
      (if B026.links parts = [] then Paradigm.forms b .masc .nom n else []) ∧
    uncalled parts stem k .gen =
      (if B026.links parts ∈ [[.owner],[.whole],[.parent]]
       then Paradigm.forms b .masc .gen n else []) := by
  simp only [uncalled, nominal, hb, hn, B026.nominal]
  cases B026.links parts with
  | nil =>
    cases n <;> simp [B026.inflect, spell, loss, B126.vocativeResidue, column,
      Roles.nominalCount, Roles.nominalRow, Function.comp_def]
  | cons a xs =>
    cases xs with
    | cons l rest => cases a <;> simp
    | nil =>
      cases a with
      | argument r =>
        cases r <;> simp [B026.inflect, B026.ordinary]
      | _ =>
        cases n <;> simp [B026.inflect, spell, loss, column, Roles.nominalCount,
          Roles.nominalRow, Function.comp_def]

/-- The same surface dual can have a selected standard in either
row. With a different relation the genitive even has two realizations.
Repeating one member in the list changes neither count nor case. -/
theorem group_controls :
    alternatives (.comparison [1] .kind) [1,2,2] "manuṣya" "kṣatriya" .masc =
      [(((.gen,.du),"manuṣyayoḥ"),none), (((.loc,.du),"manuṣyayoḥ"),none)] ∧
    alternatives .owner [1,2,2] "manuṣya" "dhana" .masc =
      [(((.gen,.du),"manuṣyayoḥ"),none),
       (((.gen,.du),"manuṣyayoḥ"),some ("manuṣya","dhana"))] ∧
    alternatives (.comparison [3] .quality) [1,2,2] "manuṣya" "deva" .masc =
      [(((.abl,.du),"manuṣyābhyām"),none)] ∧
    alternatives (.comparison [2,3] .quality) [1,2,2] "manuṣya" "deva" .masc = [] ∧
    uncalled [.gender, .extra .whole] "vṛkṣa" 4 .gen = ["vṛkṣāṇām"] ∧
    uncalled [.stem,.gender,.measure,.number] "vṛkṣa" 1 .nom = ["vṛkṣaḥ"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Derivation.GenitiveScope
