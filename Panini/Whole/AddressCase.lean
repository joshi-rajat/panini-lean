import Panini.Whole.ParticlePriority
import Panini.Whole.Nominal

/-!
# The dependent of svasti and the alternatives in a blessing

Kāśikā and Nyāsa on 2.3.16 explicitly remove the genitive even in
a blessing with svasti. Bālamanoramā explains the well-being sense
with kuśala. Kāśikā on 2.3.73 gives both endings with kuśala,
nirāmaya and āyuṣya. Its last example distinguishes an assertion.
The genitive of the subordinate relation is the default of 2.3.50.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.16.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.73.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.50.htm

The four normalized head lemmas below are a closed sample. The input
supplies meaning, speech act and the dependent's word-level demands.
The links are alternative analyses, each independently resolved before
taking their union for one target. No vocative, direct kāraka, other
special case trigger or simultaneous government is considered. We
derive only the dependent, an ordinary masculine or neuter short-a
stem at pause with a cardinal reading. Lexical membership of that stem
is assumed. The complete nominal pass checks the spelling interface.
-/

namespace Panini.Whole.AddressCase

open Batch Certified.CaseAssignment Cases Integration
open Certified.CaseOptions hiding Gender
open B063 (Case Count)
open Grammar.Paradigm (Gender)

abbrev Edge := Dependency Utterance
abbrev Input := Construction.Input (Graph Edge)

def Known (e : Edge) :=
  ((e.head.lemma = "svasti" ∨ e.head.lemma = "kuśala" ∨ e.head.lemma = "nirāmaya") ∧
    e.head.sense = .kusala) ∨
  (e.head.lemma = "āyuṣya" ∧ e.head.sense = .ayusya)

def listed (e : Edge) :=
  (["svasti","kuśala","nirāmaya"].contains e.head.lemma && e.head.sense == .kusala) ||
  (e.head.lemma == "āyuṣya" && e.head.sense == .ayusya)

theorem listed_iff (e : Edge) : listed e = true ↔ Known e := by
  simp [listed,Known]

def Live (e : Edge) := Known e ∧ Relational e

/-- An independent prediction from lexical meaning, the current relation
and the utterance. A wish adds the dative. Only svasti excludes the genitive. -/
def Supports (e : Edge) (c : Case) :=
  Live e ∧ ((c = .dat ∧ (e.head.lemma = "svasti" ∨ e.head.blessing = true)) ∨
    (c = .gen ∧ e.head.lemma ≠ "svasti"))

def Row (g : Graph Edge) (c : Case) := Related g (fun e => Supports e c)

/-- Once the outer link has been chosen, give all three local tests that
same dependent. The inner token numbers are local to the chosen link. -/
def one {α : Type} (x : α) : Graph α := ⟨1,[(x,1)]⟩

theorem one_iff {α : Type} (x : α) (p : α → Prop) : Related (one x) p ↔ p x := by
  simp [Related,one]

def headTerm (e : Edge) : Term :=
  ⟨e.head.lemma,if e.head.lemma == "svasti" then .particle else .nominal,
    if e.head.sense == .kusala then .wellbeing else .other⟩

def residual (q : Query Edge) :=
  residue ⟨one (Dependency.mk 0 q.input.demands),q.number,q.row,q.affix⟩

def invoke (q : Query Edge) :=
  addressCase ⟨one (headTerm q.input),q.number,q.row,q.affix⟩

def optional (q : Query Edge) :=
  blessingCase ⟨one q.input,q.number,q.row,q.affix⟩

theorem residual_iff (q : Query Edge) :
    residual q = true ↔ Relational q.input ∧ Reads q .gen := by
  rw [residual,exactResidue.iff_spec,residueSpec,one_iff]
  rfl

theorem invoke_iff (q : Query Edge) (h : Known q.input) :
    invoke q = true ↔ q.input.head.lemma = "svasti" ∧ Reads q .dat := by
  rw [invoke,exactAddress.iff_spec,addressSpec,one_iff]
  rcases h with ⟨_,k⟩|⟨l,k⟩
  · simp [headTerm,k,Reads]
  · simp [headTerm,k,l,Reads]

theorem optional_iff (q : Query Edge) (h : Known q.input) :
    optional q = true ↔ Relational q.input ∧ q.input.head.blessing = true ∧
      q.input.head.lemma ≠ "svasti" ∧ (Reads q .dat ∨ Reads q .gen) := by
  have k : q.input.head.sense ≠ .other := by
    rcases h with ⟨_,e⟩|⟨_,e⟩ <;> simp [e]
  rw [optional,exactBlessing.iff_spec,blessingSpec,one_iff]
  simp [k,Reads,and_assoc]

/-- Test the unopposed genitive to check that the dependent expresses
only a relation. Look for a dative on the entire edge before considering
the caller's particular proposal. This can suppress a *different* row. -/
def settle (q : Query Edge) :=
  listed q.input && residual (canonical q.input q.number .gen) &&
    (if invoke (canonical q.input q.number .dat) then invoke q
     else optional q || residual q)

def Proposal (q : Query Edge) :=
  Live q.input ∧
    ((Reads q .dat ∧ (q.input.head.lemma = "svasti" ∨ q.input.head.blessing = true)) ∨
     (Reads q .gen ∧ q.input.head.lemma ≠ "svasti"))

-- connects: Panini.Certified.CaseAssignment | Panini.Certified.CaseOptions | settle_iff | On one residual dependency the svasti dative blocks the default genitive even in a blessing. Ordinary wishes keep both rows.
theorem settle_iff (q : Query Edge) : settle q = true ↔ Proposal q := by
  by_cases h : Known q.input
  · have a := invoke_iff (canonical q.input q.number .dat) h
    simp only [reads_iff,eq_self,and_true] at a
    change _ ↔ q.input.head.lemma = "svasti" at a
    have r := residual_iff (canonical q.input q.number .gen)
    simp only [reads_iff,eq_self,and_true] at r
    change _ ↔ Relational q.input at r
    simp only [settle,Bool.and_eq_true,listed_iff,r,a,Bool.or_eq_true,
      invoke_iff q h,optional_iff q h,residual_iff,Proposal,Live]
    by_cases v : Relational q.input <;> by_cases s : q.input.head.lemma = "svasti" <;>
      cases t : q.input.head.blessing <;>
        simp [h,v,s,t,invoke_iff q h,optional_iff q h,residual_iff]
  · simp [settle,listed_iff,h,Proposal,Live]

def test : Test (Graph Edge) := (Test.mk settle Proposal settle_iff).each

theorem effective (g : Graph Edge) (n : Count) (c : Case) :
    test.plan.permits g n c ↔ Row g c := by
  change Related g (fun e => Proposal (canonical e n c)) ↔ _
  simp only [Proposal,reads_iff,Row,Supports]
  rfl

def mark (g : Graph Edge) (n : Count) (c : Case) := test.accept (canonical g n c)

theorem mark_iff (g : Graph Edge) (n : Count) (c : Case) :
    mark g n c = true ↔ Row g c :=
  (test.agrees _).trans (effective g n c)

def Domain (i : Input) :=
  (∃ b, Nominal.BaseOf i.stem b) ∧ 0 < i.count ∧ Related i.context Live

def grammar := test.plan.derive false

-- connects: Panini.Whole.Construction | Panini.Whole.Nominal | sound_complete | Every history records the selected numbered cell of a supported edge and its actual nominal continuation.
theorem sound_complete (i : Input) (c : Case) (n : Count) (m : Nominal.Request)
    (h : Nominal.History) (w : String) :
    (((c,n),m,h),w) ∈ grammar.run i ↔
      (∃ b, Nominal.BaseOf i.stem b) ∧ Nominal.Numbered i.count n ∧ Row i.context c ∧
      m = i.request c ∧ Nominal.Licenses m h w := by
  rw [grammar,Construction.history_iff]
  simp only [Construction.Selects,effective,and_assoc]

theorem some_row (g : Graph Edge) : (∃ c, Row g c) ↔ Related g Live := by
  constructor
  · rintro ⟨_,e,m,h,_⟩
    exact ⟨e,m,h⟩
  · rintro ⟨e,m,h⟩
    by_cases s : e.head.lemma = "svasti"
    · exact ⟨.dat,e,m,h,.inl ⟨rfl,.inl s⟩⟩
    · exact ⟨.gen,e,m,h,.inr ⟨rfl,s⟩⟩

theorem progress (i : Input) : grammar.run i ≠ [] ↔ Domain i := by
  rw [grammar,Construction.domain_iff,Construction.Valid,Domain,
    Alternating.has_number,← some_row]
  simp only [effective]
  exact and_congr_right' ⟨fun ⟨n,c,k,r⟩ => ⟨⟨n,k⟩,c,r⟩,
    fun ⟨⟨n,k⟩,c,r⟩ => ⟨n,c,k,r⟩⟩

/-- The history must retain the actual technical ending even if its
spelling occurs elsewhere in the sup inventory. -/
theorem continues (i : Input) {b : String} {n : Count} {c : Case}
    (s : Nominal.BaseOf i.stem b) (k : Nominal.Numbered i.count n) (r : Row i.context c) :
    ∃ h w, (((c,n),i.request c,h),w) ∈ grammar.run i ∧ h.2.1.suffix = B063.sup c n :=
  test.extend s k ((effective i.context n c).mpr r)

-- connects: Panini.Whole.ParticlePriority | Panini.Whole.Cases | readback | A surface analysis must come from a single linked hypothesis at this target. Resolution precedes the union of choices.
theorem readback (i : Input) (c : Case) (n : Count) (w : String) :
    (∃ m h, (((c,n),m,h),w) ∈ grammar.run i) ↔ Nominal.Numbered i.count n ∧
      Row i.context c ∧ (c,n) ∈ Grammar.Paradigm.analyze i.stem i.gender w := by
  rw [grammar,Test.full]
  exact and_congr_right' (and_congr_left' (effective i.context n c))

/-! ## Exact spellings and branch count -/

def datTail : Count → String
  | .sg => "āya"
  | .du => "ābhyām"
  | .pl => "ebhyaḥ"

def genTail (b : String) : Count → String
  | .sg => "asya"
  | .du => "ayoḥ"
  | .pl => if Retroflex.nasalAfter b == 'R' then "āṇām" else "ānām"

theorem endings (b : String) (g : Gender) (n : Count) :
    Grammar.Paradigm.forms b g .dat n = [b ++ datTail n] ∧
    Grammar.Paradigm.forms b g .gen n = [b ++ genTail b n] := by
  unfold Grammar.Paradigm.forms genTail
  cases Retroflex.nasalAfter b == 'R' <;> cases n <;> cases g <;> exact ⟨rfl,rfl⟩

/-- Even if the raw cardinal changes, a dative can never masquerade
as one of these genitives for the same base. -/
theorem distinct (b : String) (n m : Count) : b ++ datTail n ≠ b ++ genTail b m := by
  intro e
  have h := (Grammar.Paradigm.syncretism_iff b .masc .dat .gen n m).mp
    ⟨b ++ datTail n, by rw [(endings b .masc n).1]; simp,
      by rw [(endings b .masc m).2,e]; simp⟩
  cases n <;> cases m <;> simp [Grammar.Paradigm.readings] at h

theorem two_rows (g : Graph Edge) (n : Count) :
    test.plan.rows g (Grammar.Roles.nominalCount n) =
      (if mark g n .dat then [Case.dat] else []) ++
      (if mark g n .gen then [Case.gen] else []) := by
  have no (c : Case) (d : c ≠ .dat) (j : c ≠ .gen) : mark g n c = false := by
    rw [← Bool.not_eq_true,mark_iff]
    rintro ⟨_,_,_,⟨e,_⟩|⟨e,_⟩⟩
    · exact d e
    · exact j e
  simp only [Test.plan,Cases.back]
  change (allCases.filter (mark g n)) = _
  simp only [allCases,List.filter_cons,List.filter_nil,no .nom (by decide) (by decide),
    no .acc (by decide) (by decide),no .instr (by decide) (by decide),
    no .abl (by decide) (by decide),no .loc (by decide) (by decide)]
  cases mark g n .dat <;> cases mark g n .gen <;> rfl

-- connects: Panini.Whole.Nominal | Panini.Grammar.Paradigm | spellings | The selected cells determine the entire list at pause including genitive plural retroflexion. Repeated edges cannot duplicate a cell.
theorem spellings (i : Input) {b : String} {n : Count}
    (s : Nominal.BaseOf i.stem b) (k : Nominal.Numbered i.count n) :
    grammar.outputs i =
      (if mark i.context n .dat then [b ++ datTail n] else []) ++
      (if mark i.context n .gen then [b ++ genTail b n] else []) := by
  have f (c : Case) : (Nominal.grammar false).outputs (i.request c) =
      Grammar.Paradigm.forms b i.gender c n := by
    rw [Nominal.agreement]
    simp [Grammar.Paradigm.derive?,Construction.Input.request,
      (Nominal.parse_iff _ _).mpr s,(Nominal.column _ _).mpr k]
  rw [grammar,Construction.derive,Pass.outputs_chain]
  change ((test.plan.select i).map Prod.snd).flatMap (Nominal.grammar false).outputs = _
  simp only [Construction.select,(Nominal.parse_iff _ _).mpr s,(Nominal.column _ _).mpr k,
    Option.isSome_some,if_true,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,two_rows]
  cases mark i.context n .dat <;> cases mark i.context n .gen <;>
    simp [f,(endings b i.gender n).1,(endings b i.gender n).2]

/-- All searches are structural on finite link and demand lists, the
seven cases and the finite stem. The two acyclic passes together produce
at most two histories, with no duplicate spellings, even on ambiguous input. -/
theorem bound (i : Input) : (grammar.run i).length ≤ 2 ∧ (grammar.outputs i).Nodup := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs]
  by_cases d : grammar.run i = []
  · simp [Pass.outputs,d]
  obtain ⟨⟨b,s⟩,p,_⟩ := (progress i).mp d
  obtain ⟨n,k⟩ := (Alternating.has_number _).mp p
  rw [spellings i s k]
  cases mark i.context n .dat <;> cases mark i.context n .gen <;> simp [distinct]

def well (w : String) (a : Bool) : Edge := ⟨⟨w,.kusala,a⟩,[.connection]⟩

def dependent (w : String) (a : Bool) (stem : String) (g : Gender) (k : Nat) : Input :=
  ⟨one (well w a),stem,g,k⟩

/-- Holding the dependent and count fixed, switching the head changes
the number of *different words*. Dropping the wish removes just the
ordinary dative. No length bound on the input stem or count is used. -/
theorem contrast {stem b : String} {k : Nat} {n : Count} (g : Gender)
    (s : Nominal.BaseOf stem b) (p : Nominal.Numbered k n) :
    grammar.outputs (dependent "svasti" true stem g k) = [b ++ datTail n] ∧
    grammar.outputs (dependent "kuśala" true stem g k) = [b ++ datTail n,b ++ genTail b n] ∧
    grammar.outputs (dependent "kuśala" false stem g k) = [b ++ genTail b n] ∧
    b ++ datTail n ≠ b ++ genTail b n := by
  have out (w : String) (a : Bool) :=
    spellings (dependent w a stem g k) (b := b) (n := n) s p
  rw [out,out,out]
  simp [dependent,mark_iff,Row,one_iff,Supports,Live,Known,Relational,well,distinct]

theorem samples :
    grammar.outputs (dependent "svasti" true "brāhmaṇa" .masc 5) = ["brāhmaṇebhyaḥ"] ∧
    grammar.outputs (dependent "kuśala" true "devadatta" .masc 1) =
      ["devadattāya","devadattasya"] ∧
    grammar.outputs (dependent "nirāmaya" true "devadatta" .masc 2) =
      ["devadattābhyām","devadattayoḥ"] ∧
    grammar.outputs (dependent "kuśala" true "kumāra" .masc 3) =
      ["kumārebhyaḥ","kumārāṇām"] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs ⟨one ⟨⟨"āyuṣya",.ayusya,false⟩,[.connection]⟩,
      "devadatta",.masc,1⟩ = ["devadattasya"] ∧
    grammar.outputs ⟨one ⟨⟨"svasti",.other,true⟩,[.connection]⟩,
      "devadatta",.masc,1⟩ = [] ∧
    grammar.outputs ⟨one ⟨⟨"svasti",.kusala,true⟩,[.connection,.direct .object]⟩,
      "devadatta",.masc,1⟩ = [] ∧
    grammar.outputs (dependent "kuśala" true "devadatta" .masc 0) = [] ∧
    grammar.outputs (dependent "kuśala" true "hari" .masc 1) = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def mixed (t : Nat) : Input :=
  ⟨⟨7,[(well "svasti" true,7),(well "svasti" true,7),(well "kuśala" false,t)]⟩,
    "devadatta",.masc,1⟩

theorem target_controls :
    grammar.outputs (mixed 7) = ["devadattāya","devadattasya"] ∧
    grammar.outputs (mixed 8) = ["devadattāya"] :=
  ⟨rfl,rfl⟩

end Panini.Whole.AddressCase
