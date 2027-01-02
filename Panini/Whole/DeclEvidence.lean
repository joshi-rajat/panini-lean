import Panini.Whole.DeclContact
import Panini.Whole.DeclFixed
import Panini.Whole.CellEvidenceExamples

/-!
# Case evidence before atra and adhunā with unknown count

One of the fifteen analyzed grounds in CellEvidenceGate is supplied,
together with the ordinary short-a headword, gender and adverb
request. The headword must be the nominal associated with that
evidence. As in CellEvidenceGate the lexical association is supplied,
and the morphology test is restricted here to the ordinary paradigm.
There are no other case grounds, address readings or lexical overrides.

Use the case readings of Certified.CaseAssignment, CaseOptions and
Genitives and the contact assumptions of DeclContact. Compare any
licensed contact spelling to *any* pause spelling of the same admitted
cell. The comparison would be false without the case context, as
DeclFixed.changed_iff shows for the neuter. We count distinct cells,
even if different case prescriptions support the same cell.
-/

namespace Panini.Whole.DeclEvidence
open Batch Grammar Integration
open B063 (Case Count)
open Paradigm (Cell Gender)
open CellEvidence (Ground plan row Permits)
open FordAdverb (Request Suitable)
open Nominal (BaseOf Numbered)

def read (g : Ground) (s : String) (d : Gender) (a : Request) (w : String) : List Cell :=
  if Suitable a then
    match Retroflex.base? s with
    | none => []
    | some b => (DeclFixed.search b d a.cue w).filter fun z => (CellEvidence.rows g z.2).contains z.1
  else []

def generate (g : Ground) (s : String) (d : Gender) (a : Request) (k : Nat) :=
  DeclContact.derive plan ⟨g,s,d,k⟩ a

theorem membership (g : Ground) (s : String) (d : Gender) (a : Request)
    (w : String) (c : Case) (n : Count) :
    (c,n) ∈ read g s d a w ↔ Suitable a ∧ Permits g n c ∧
      ∃ b, BaseOf s b ∧ w ∈ DeclCode.forms b d c n a.cue := by
  simp only [read,List.mem_ite_nil_right,← Nominal.parse_iff]
  cases e : Retroflex.base? s <;> simp [DeclFixed.mem_search,row,and_comm]

theorem at_count (g : Ground) (s : String) (d : Gender) (a : Request)
    (k : Nat) (w : String) (c : Case) (n : Count) :
    ((c,n),w) ∈ generate g s d a k ↔ Numbered k n ∧ (c,n) ∈ read g s d a w := by
  rw [generate,DeclContact.derive_iff,membership]
  exact ⟨fun ⟨r,j,h⟩ => ⟨j,r,h⟩,fun ⟨j,r,h⟩ => ⟨r,j,h⟩⟩

/-- The inverse never enumerates populations. A representative
population suffices in the forward direction, including for plural. -/
-- connects: Panini.Whole.DeclContact | Panini.Whole.CellEvidenceGate | exact | Infer the number from a joined spelling while testing each candidate case against its own evidence.
theorem exact (g : Ground) (s : String) (d : Gender) (a : Request) (w : String) (z : Cell) :
    z ∈ read g s d a w ↔ ∃ k, (z,w) ∈ generate g s d a k := by
  obtain ⟨c,n⟩ := z
  simp only [at_count]
  exact ⟨fun h => ⟨_,CellEvidence.supplies n,h⟩,fun ⟨_,_,h⟩ => h⟩

variable {g : Ground} {s b w v : String} {d : Gender} {a : Request}
  {c : Case} {n : Count}

/-! ## Does hearing the contact remove a pause ambiguity? -/

theorem compare (hb : BaseOf s b) (ha : Suitable a)
    (hw : w ∈ DeclCode.forms b d c n a.cue) (hv : v ∈ Paradigm.forms b d c n) :
    read g s d a w =
      (CellEvidence.read g (.ordinary s d) v).filter fun z => decide (n = z.2) := by
  have p := (Nominal.parse_iff ..).mpr hb
  simp only [read,if_pos ha,p,DeclFixed.pause hw hv,CellEvidence.read,Nouns.readings,
    Nouns.analyze,Paradigm.analyze,List.filter_filter]
  apply List.filter_congr
  intro z _
  exact Bool.and_comm _ _

/-- The number restriction is redundant once one reading has passed
the contextual evidence. This holds for *every* variant of that cell. -/
theorem same (hb : BaseOf s b) (ha : Suitable a) (hp : Permits g n c)
    (hw : w ∈ DeclCode.forms b d c n a.cue) (hv : v ∈ Paradigm.forms b d c n) :
    read g s d a w = CellEvidence.read g (.ordinary s d) v := by
  rw [compare hb ha hw hv]
  have m : (c,n) ∈ CellEvidence.read g (.ordinary s d) v := by
    rw [CellEvidence.read,Nouns.read_iff]
    refine ⟨?_,hp⟩
    rw [Nouns.analyze,Paradigm.analyze,(Nominal.parse_iff ..).mpr hb]
    exact (Paradigm.mem_search_iff ..).mpr hv
  apply List.filter_eq_self.mpr
  intro z k
  rw [decide_eq_true_eq]
  exact CellEvidence.number g (.ordinary s d) v (fun h => h.2)
    ((CellEvidence.exact ..).mp m) ((CellEvidence.exact ..).mp k)

theorem pause_of_contact (h : (c,n) ∈ read g s d a w) :
    ∃ v, (c,n) ∈ CellEvidence.read g (.ordinary s d) v ∧
      read g s d a w = CellEvidence.read g (.ordinary s d) v := by
  obtain ⟨ha,p,b,hb,j⟩ := (membership ..).mp h
  have e := same hb ha p j (Paradigm.form_mem b d c n)
  exact ⟨_,e ▸ h,e⟩

/-- Start instead with a compatible cell at pause. A valid adverb
always permits at least one continuation and none splits its readings. -/
-- connects: Panini.Whole.DeclFixed | Panini.Whole.CellEvidenceRead | continue_pause | Every admitted pause reading has a continuation and all of its joined variants preserve the entire contextual list.
theorem continue_pause (ha : Suitable a) (h : (c,n) ∈ CellEvidence.read g (.ordinary s d) v) :
    (∃ w, ((c,n),w) ∈ generate g s d a (CellEvidence.supply n)) ∧
    ∀ w k, ((c,n),w) ∈ generate g s d a k →
      read g s d a w = CellEvidence.read g (.ordinary s d) v := by
  rw [CellEvidence.read,Nouns.read_iff] at h
  obtain ⟨j,p⟩ := h
  rw [Nouns.analyze,Paradigm.analyze] at j
  cases t : Retroflex.base? s with
  | none => simp [t] at j
  | some b =>
    rw [t] at j
    have hv := (Paradigm.mem_search_iff ..).mp j
    have hb := (Nominal.parse_iff ..).mp t
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp
      (DeclCode.sizes b d c n a.cue).2.1)
    refine ⟨⟨w,(at_count ..).mpr ⟨CellEvidence.supplies n,
      (membership ..).mpr ⟨ha,p,b,hb,hw⟩⟩⟩,?_⟩
    intro u k y
    obtain ⟨_,_,b',g',h'⟩ := (membership ..).mp ((at_count ..).mp y).2
    have e : b = b' := Option.some.inj (t.symm.trans ((Nominal.parse_iff ..).mpr g'))
    subst b'
    exact same hb ha p h' hv

theorem bound (g : Ground) (s : String) (d : Gender) (a : Request) (w : String) :
    (read g s d a w).length ≤ 2 ∧ (read g s d a w).Nodup := by
  by_cases h : read g s d a w = []
  · simp [h]
  obtain ⟨⟨c,n⟩,m⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨v,_,e⟩ := pause_of_contact m
  rw [e]
  exact CellEvidence.bound ..

/-! ## Exact conditions for two readings

The two possible rows of a surviving pair can be read directly from
the evidence. The directed time relation needs the matching disregard
edge. The mere presence of a quality does not establish causation.
-/

open Certified

def InstrumentalAblative : Ground → Prop
  | .cause x => CaseOptions.Cause x ∧ x.kind = .quality ∧
      (x.gender = .masculine ∨ x.gender = .neuter)
  | .extent x => CaseAssignment.Distance x
  | _ => False

def GenitiveLocative : Ground → Prop
  | .time x => ∃ i j, CaseAssignment.Indicates x i j ∧ (j,x.target) ∈ x.disregards
  | .owner x => CaseAssignment.Related x Genitives.seven
  | .dedication x => CaseAssignment.Related x fun t =>
      (t.head = .ayukta ∨ t.head = .kusala) ∧ t.concentrated = true
  | _ => False

theorem grounds (g : Ground) :
    ((Permits g .du .instr ∧ Permits g .du .abl) ↔ InstrumentalAblative g) ∧
    ((Permits g .du .gen ∧ Permits g .du .loc) ↔ GenitiveLocative g) := by
  cases g <;>
    simp [InstrumentalAblative,GenitiveLocative,Permits,CellEvidence.gate,
      Cases.Test.along,Cases.Test.either,Cases.localRule,Alternatives.indication,
      CaseAssignment.betweenSpec,CaseOptions.goalSpec,CaseOptions.slightSpec,
      CaseOptions.indicationSpec,CaseOptions.recognizeSpec,CaseOptions.causalSpec,
      CaseOptions.qualitySpec,CellEvidence.overt,CaseOptions.explicitSpec,
      CaseOptions.pronominalSpec,CaseOptions.distanceSpec,CaseAssignment.distanceSpec,
      CaseAssignment.timeSignSpec,CaseAssignment.disregardSpec,Genitives.ownershipSpec,
      Genitives.engagedSpec,Genitives.externalSpec,Genitives.esteemSpec,
      Genitives.eagernessSpec,CaseOptions.Together,CellEvidence.Apposed.join,
      CaseAssignment.Reads,Cases.canonical,B063.readSupIff]
  · exact fun h _ _ => .inl h
  · exact fun i j h _ => .inl ⟨i,j,h⟩

def first : Cell × Cell := ((.instr,.du),(.abl,.du))
def second : Cell × Cell := ((.gen,.du),(.loc,.du))

theorem residual {x y : Cell} (h : read g s d a w = [x,y]) :
    (x,y) = first ∨ (x,y) = second := by
  obtain ⟨c,n⟩ := x
  obtain ⟨c',n'⟩ := y
  have left : (c,n) ∈ read g s d a w := by rw [h]; simp
  have right : (c',n') ∈ read g s d a w := by rw [h]; simp
  obtain ⟨v,l,e⟩ := pause_of_contact left
  rw [e] at h right
  have m := CellEvidence.two g _ v _ _ h
  have k : (c',n') ∈ Paradigm.readings d c n := by
    obtain ⟨_,_,b,hb,_⟩ := (membership ..).mp left
    rw [CellEvidence.read,Nouns.read_iff,Nouns.analyze] at l right
    rw [← Paradigm.analyze_exact ((Nominal.parse_iff ..).mpr hb)
      (show v ∈ Paradigm.forms b d c n from by
        have j := l.1
        rw [Paradigm.analyze,(Nominal.parse_iff ..).mpr hb] at j
        exact (Paradigm.mem_search_iff ..).mp j)]
    exact right.1
  have good : ∀ pair ∈ CellEvidence.collisions,
      pair.2 ∈ Paradigm.readings d pair.1.1 pair.1.2 →
      pair = first ∨ pair = second := by cases d <;> decide
  exact good _ m k

private theorem no_dative (p : Permits g .du .instr) : ¬Permits g .du .dat := by
  intro d
  have l := CellEvidence.applies _ _ _ p
  have r := CellEvidence.applies _ _ _ d
  generalize CellEvidence.group g = k at l r
  cases k <;> simp [CellEvidence.choices] at l r

theorem bhyam (g : Ground) (s : String) (d : Gender) (a : Request) (w : String) :
    read g s d a w = [(.instr,.du),(.abl,.du)] ↔
      Suitable a ∧ InstrumentalAblative g ∧
        ∃ b, BaseOf s b ∧ w = b ++ "ābhyāma" ++ DrinkGrade.tail a.cue := by
  constructor
  · intro e
    obtain ⟨ha,p,b,hb,m⟩ := (membership g s d a w .instr .du).mp (by rw [e]; simp)
    have r := (membership g s d a w .abl .du).mp (by rw [e]; simp)
    exact ⟨ha,(grounds g).1.mp ⟨p,r.2.1⟩,b,hb,List.mem_singleton.mp m⟩
  · rintro ⟨ha,h,b,hb,rfl⟩
    obtain ⟨l,r⟩ := (grounds g).1.mpr h
    have m : b ++ "ābhyāma" ++ DrinkGrade.tail a.cue ∈
        DeclCode.forms b d .instr .du a.cue := List.mem_cons_self
    have t : DeclFixed.restricted d .instr .du =
        [(.instr,.du),(.dat,.du),(.abl,.du)] := by cases d <;> rfl
    simp [read,ha,(Nominal.parse_iff ..).mpr hb,DeclFixed.search_exact m,t,
      row,l,r,no_dative l]

theorem os (g : Ground) (s : String) (d : Gender) (a : Request) (w : String) :
    read g s d a w = [(.gen,.du),(.loc,.du)] ↔
      Suitable a ∧ GenitiveLocative g ∧
        ∃ b, BaseOf s b ∧ w = b ++ "ayora" ++ DrinkGrade.tail a.cue := by
  constructor
  · intro e
    obtain ⟨ha,p,b,hb,m⟩ := (membership g s d a w .gen .du).mp (by rw [e]; simp)
    have r := (membership g s d a w .loc .du).mp (by rw [e]; simp)
    exact ⟨ha,(grounds g).2.mp ⟨p,r.2.1⟩,b,hb,List.mem_singleton.mp m⟩
  · rintro ⟨ha,h,b,hb,rfl⟩
    obtain ⟨l,r⟩ := (grounds g).2.mpr h
    have m : b ++ "ayora" ++ DrinkGrade.tail a.cue ∈
        DeclCode.forms b d .gen .du a.cue := List.mem_cons_self
    have t : DeclFixed.restricted d .gen .du =
        [(.gen,.du),(.loc,.du)] := by cases d <;> rfl
    simp [read,ha,(Nominal.parse_iff ..).mpr hb,DeclFixed.search_exact m,t,row,l,r]

def Ambiguous (g : Ground) (s : String) (a : Request) (w : String) :=
  Suitable a ∧ ∃ b, BaseOf s b ∧
    ((InstrumentalAblative g ∧ w = b ++ "ābhyāma" ++ DrinkGrade.tail a.cue) ∨
     (GenitiveLocative g ∧ w = b ++ "ayora" ++ DrinkGrade.tail a.cue))

private theorem pair_length {xs : List Cell} (h : xs.length = 2) :
    ∃ x y, xs = [x,y] := by
  rcases xs with _ | ⟨x,_ | ⟨y,_|⟨z,t⟩⟩⟩
  · simp at h
  · simp at h
  · exact ⟨x,y,rfl⟩
  · simp at h

theorem two_iff (g : Ground) (s : String) (d : Gender) (a : Request) (w : String) :
    (read g s d a w).length = 2 ↔ Ambiguous g s a w := by
  constructor
  · intro h
    obtain ⟨x,y,e⟩ := pair_length h
    rcases residual e with r | r
    · cases r
      obtain ⟨ha,hg,b,hb,z⟩ := (bhyam ..).mp e
      exact ⟨ha,b,hb,.inl ⟨hg,z⟩⟩
    · cases r
      obtain ⟨ha,hg,b,hb,z⟩ := (os ..).mp e
      exact ⟨ha,b,hb,.inr ⟨hg,z⟩⟩
  · rintro ⟨ha,b,hb,⟨hg,z⟩ | ⟨hg,z⟩⟩
    · rw [(bhyam g s d a w).mpr ⟨ha,hg,b,hb,z⟩]
      rfl
    · rw [(os g s d a w).mpr ⟨ha,hg,b,hb,z⟩]
      rfl

/-- With one actual derivation in hand there is exactly one reading
unless one of the two joint evidence-and-sound tests holds. -/
theorem size_of_output {k : Nat} {x : Cell} (m : (x,w) ∈ generate g s d a k) :
    ((read g s d a w).length = 2 ∧ Ambiguous g s a w) ∨
    ((read g s d a w).length = 1 ∧ ¬Ambiguous g s a w) := by
  have h : x ∈ read g s d a w := (exact ..).mpr ⟨k,m⟩
  have u := (bound g s d a w).1
  have l := List.length_pos_of_mem h
  rw [← two_iff g s d a w]
  omega

/-- The count of the two possible ambiguous pairs must actually be
two. This excludes two different populations in the plural column. -/
theorem actual_dual {k : Nat} {x : Cell} (m : (x,w) ∈ generate g s d a k)
    (h : (read g s d a w).length = 2) : k = 2 := by
  obtain ⟨u,v,e⟩ := pair_length h
  obtain ⟨c,n⟩ := x
  obtain ⟨num,r⟩ := (at_count ..).mp m
  rw [e] at r
  rcases residual e with z | z <;> cases z <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at r <;>
    rcases r with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact num

/-! ## The causal-quality and ownership examples from CellEvidenceExamples -/

open CellEvidence (quality master)
open FordAdverb (here now)

theorem sharp :
    read quality "śuklatva" .neuter here "śuklatvābhyāmatra" =
      [(.instr,.du),(.abl,.du)] ∧
    read master "deva" .masc now "devayoradhunā" =
      [(.gen,.du),(.loc,.du)] := by
  decide +kernel

theorem produced :
    ((.instr,.du),"śuklatvābhyāmatra") ∈ generate quality "śuklatva" .neuter here 2 ∧
    ((.abl,.du),"śuklatvābhyāmatra") ∈ generate quality "śuklatva" .neuter here 2 ∧
    ((.gen,.du),"devayoradhunā") ∈ generate master "deva" .masc now 2 ∧
    ((.loc,.du),"devayoradhunā") ∈ generate master "deva" .masc now 2 := by
  simp [at_count,sharp.1,sharp.2,Numbered]

theorem controls :
    ((.dat,.du),"śuklatvābhyāmatra") ∉ generate quality "śuklatva" .neuter here 2 ∧
    ((.gen,.du),"devayoradhunā") ∉ generate master "deva" .masc now 3 ∧
    read (.owner ⟨1,[("स्वामिन्",2)]⟩) "deva" .masc now "devayoradhunā" = [] ∧
    read master "deva" .masc {now with host := .named .etad} "devayoradhunā" = [] ∧
    read master "deva" .masc now "devayoḥadhunā" = [] ∧
    read master "hari" .masc now "harayoradhunā" = [] := by
  rw [at_count,at_count,sharp.1,sharp.2]
  simp only [Numbered]
  decide +kernel

end Panini.Whole.DeclEvidence
