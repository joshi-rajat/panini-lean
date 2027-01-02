import Panini.Whole.FordSight

/-!
# One possessor sees one, two or more objects

Use FordSight's event, evidence and naming alternatives. The feminine
matup subject remains a singular third-person agent. The same tiṅ
expression leaves the object role open, whatever the derivational role
of the masculine name. Give this object an ordinary positive cardinal
count. The grammatical number is recoverable even when several counts
or several lexical derivations yield one observation.

The case and number interpretation follows the readings at
Certified.CaseAssignment.exactScope and exactObject, Certified.Bases.exactFew
and exactMany. For the two masculine short-a direct rows use
Grammar.Paradigm.readings, including the shared dual and the dental n
of the accusative plural. Both roles are supplied by the scene.
The outputs are three separate citation words in precomposed IAST.
No accent or contact between words is modeled.
-/
namespace Panini.Whole.FordPlural

open Batch Certified Grammar Integration
open B063 (Case Count)
open ToolRivals (Input)
open FordSight (Event owner target verb)

/-! ## A case and a number from the same argument -/

def argument (e : Event) (s : String) : Construction.Input CaseAssignment.Argument :=
  ⟨target e,s,.masc,e.patient.count⟩

def objects (e : Event) (s : String) :=
  (Arguments.simple.plan.derive false).outputs (argument e s)

theorem row (e : Event) (n : Count) (c : Case) :
    Arguments.ordinary (Cases.canonical (target e) n c) ↔ c = .acc := by
  rw [Arguments.ordinary_exact,Arguments.Prescribed,Cases.reads_iff,Cases.reads_iff]
  simp [CaseAssignment.Unexpressed,target,Arguments.row,Cases.canonical]

theorem selected (e : Event) (s : String) (c : Case) (n : Count) (q : Nominal.Request) :
    ((c,n),q) ∈ Arguments.simple.plan.select (argument e s) ↔
    (∃ p, Nominal.BaseOf s p) ∧ Nominal.Numbered e.patient.count n ∧ c = .acc ∧
      q = ⟨s,.masc,.acc,e.patient.count⟩ := by
  rw [Construction.select_exact]
  change ((∃ p, Nominal.BaseOf s p) ∧ Nominal.Numbered e.patient.count n ∧
    Arguments.Prescribed (Cases.canonical (target e) n c) ∧
    q = ⟨s,.masc,c,e.patient.count⟩) ↔ _
  rw [← Arguments.ordinary_exact,row]
  by_cases h : c = .acc <;> simp [h]

/-- Check the actual case, number and affix in a completed path.
The nominal history supplies the stem independently of case assignment. -/
-- connects: Panini.Whole.Arguments | Panini.Whole.Nominal | cell | The agent expression leaves the object slot open and its cardinal count selects the citation taken to the surface.
theorem cell {e : Event} {s : String} {c : Case} {n : Count}
    {q : Nominal.Request} {h : Nominal.History} {w : String}
    (a : (((c,n),q,h),w) ∈ (Arguments.simple.plan.derive false).run (argument e s)) :
    c = .acc ∧ Nominal.Numbered e.patient.count n ∧ h.2.1.cas = .acc ∧
      h.2.1.num = n ∧ h.2.1.suffix = B063.sup .acc n := by
  obtain ⟨k,_⟩ := (Construction.history_iff ..).mp a
  obtain ⟨_,m,rfl,_⟩ := (selected e s c n q).mp ((Construction.select_exact ..).mpr k)
  obtain ⟨u,v,t,_⟩ := Arguments.simple.citation a
  exact ⟨rfl,m,u,v,t⟩

/-- A proposed technical citation is checked before the realization
that makes nominative au and accusative auṭ sound alike. -/
def citation (e : Event) (c : Case) (n : Count) (u : String) :=
  CaseAssignment.assign [.object] .acc ⟨target e,n,c,u⟩ &&
    Nominal.acceptsNumber c e.patient.count n

/-- Every accepted citation continues through an entire nominal path
for every lexical candidate in this pool, and conversely. -/
-- connects: Panini.Certified.CaseAssignment | Panini.Whole.FordScene | citation_iff | The case prescription on a proposed citation agrees with the actual suffix history of every admitted object stem.
theorem citation_iff {b xs s} (h : s ∈ FordScene.stems b xs) (e : Event) (c : Case)
    (n : Count) (u : String) :
    citation e c n u ↔ ∃ q t w,
      (((c,n),q,t),w) ∈ (Arguments.simple.plan.derive false).run (argument e s) ∧
      t.2.1.suffix = u := by
  have free : CaseAssignment.Unexpressed (target e) := by
    simp [CaseAssignment.Unexpressed,target]
  have trial : citation e c n u ↔
      (c = .acc ∧ B063.sup .acc n = u) ∧ Nominal.Numbered e.patient.count n := by
    simp [citation,CaseAssignment.exactObject.iff_spec,CaseAssignment.objectSpec,
      CaseAssignment.Reads,free,B063.readSupIff,Nominal.number_iff,
      show (target e).target.role = .object from rfl]
  rw [trial]
  constructor
  · rintro ⟨⟨rfl,rfl⟩,j⟩
    obtain ⟨p,d⟩ := FordScene.ready h
    have permit : Arguments.Prescribed (Cases.canonical (target e) n .acc) :=
      (Arguments.ordinary_exact _).mp ((row e n _).mpr rfl)
    obtain ⟨t,w,r,k⟩ := Arguments.simple.extend (i := argument e s)
      (split := false) (n := n) (c := .acc) d j permit
    exact ⟨_,t,w,r,k⟩
  · rintro ⟨q,t,w,r,rfl⟩
    obtain ⟨a,k,_,_,z⟩ := cell r
    exact ⟨⟨a,z.symm⟩,k⟩

theorem rows (e : Event) (n : Count) :
    Arguments.simple.plan.rows (target e) (Roles.nominalCount n) = [.acc] := by
  change Cases.allCases.filter (fun c => Arguments.ordinary
    (Cases.canonical (target e) (Cases.count (Roles.nominalCount n)) c)) = _
  simp [Cases.allCases,List.filter_cons,row]

/-- The projection preserves order and multiplicities even on a failed
stem parse or count zero. The executable selection considers all rows. -/
theorem objects_eq (e : Event) (s : String) :
    objects e s = NamePool.forms s .masc .acc e.patient.count := by
  rw [objects,Construction.derive,Pass.outputs_chain]
  change ((Arguments.simple.plan.select (argument e s)).map Prod.snd).flatMap _ = _
  cases hb : Retroflex.base? s <;> cases hn : NumberCase.number? e.patient.count <;>
    simp [Construction.select,argument,hb,hn,rows,Construction.Input.request,NamePool.forms,
      Nominal.agreement,Paradigm.derive?]

def ending : Count → String
  | .sg => "am"
  | .du => "au"
  | .pl => "ān"

theorem accusative (p : String) (n : Count) :
    Paradigm.forms p .masc .acc n = [p ++ ending n] := by
  cases n with
  | pl => exact (Paradigm.oblique_nasals p .masc).2.2
  | _ =>
    unfold Paradigm.forms
    cases (Retroflex.nasalAfter p == 'R') <;> rfl

theorem object_iff (e : Event) (s w : String) :
    w ∈ objects e s ↔ ∃ p n, Nominal.BaseOf s p ∧
      Nominal.Numbered e.patient.count n ∧ w = p ++ ending n := by
  rw [objects_eq,NamePool.forms,Nominal.agreement]
  cases hb : Retroflex.base? s <;> cases hn : NumberCase.number? e.patient.count <;>
    simp [Paradigm.derive?,hb,hn,← Nominal.parse_iff,← Nominal.column,accusative]

/-! ## Finite agreement remains with the possessor -/

def Good (e : Event) :=
  e.agent.id ≠ e.patient.id ∧ e.evidence.bearer = e.agent.id ∧ e.agent.count = 1 ∧
    0 < e.patient.count ∧ Gomati.Holds e.evidence ∧ Tense.Present e.time

def spell (e : Event) (p : String) (n : Count) : Sight.Sentence :=
  (e.evidence.item.expected,p ++ ending n,"paśyati")

def clause (e : Event) (s : String) : List Sight.Sentence :=
  if e.agent.id != e.patient.id && FordSight.fits (owner e) e.agent.count .nom then
    (Gomati.words e.evidence).flatMap fun u =>
      (objects e s).flatMap fun w =>
        (PresentGrade.run (verb e)).map fun v => (u,w,v)
  else []

theorem clause_iff (e : Event) (s : String) (w : Sight.Sentence) :
    w ∈ clause e s ↔ Good e ∧ ∃ p n, Nominal.BaseOf s p ∧
      Nominal.Numbered e.patient.count n ∧ w = spell e p n := by
  simp only [clause,List.mem_ite_nil_right,Bool.and_eq_true,bne_iff_ne,
    (FordSight.roles e).1,List.mem_flatMap,List.mem_map,Gomati.exact,object_iff]
  constructor
  · rintro ⟨⟨d,b,k⟩,_,⟨r,rfl⟩,_,⟨p,n,y,j,rfl⟩,v,t,rfl⟩
    obtain ⟨a,rfl⟩ := (FordSight.finite e k v).mp t
    exact ⟨⟨d,b,k,(Alternating.has_number _).mpr ⟨n,j⟩,r,a⟩,p,n,y,j,rfl⟩
  · rintro ⟨⟨d,b,k,_,r,a⟩,p,n,y,j,rfl⟩
    exact ⟨⟨d,b,k⟩,_,⟨r,rfl⟩,_,⟨p,n,y,j,rfl⟩,_,(FordSight.finite e k _).mpr ⟨a,rfl⟩,rfl⟩

def run (b : Bool) (xs : List Input) (e : Event) :=
  (FordScene.stems b xs).flatMap (clause e)

-- connects: Panini.Whole.FordScene | Panini.Whole.FordSight | exact | Lexical candidates feed the object's own cardinal cell while the attested bearer controls paśyati.
theorem exact (b : Bool) (xs : List Input) (e : Event) (w : Sight.Sentence) :
    w ∈ run b xs e ↔ Good e ∧ ∃ x ∈ xs, ∃ s p n, FordScene.Licenses b x s ∧
      Nominal.BaseOf s p ∧ Nominal.Numbered e.patient.count n ∧ w = spell e p n := by
  simp only [run,List.mem_flatMap,FordScene.selection,clause_iff]
  exact ⟨fun ⟨s,⟨x,h,r⟩,g,p,n,t,j,u⟩ => ⟨g,x,h,s,p,n,r,t,j,u⟩,
    fun ⟨g,x,h,s,p,n,r,t,j,u⟩ => ⟨s,⟨x,h,r⟩,g,p,n,t,j,u⟩⟩

theorem progress {b xs e} (g : Good e) {s} (h : s ∈ FordScene.stems b xs) :
    ∃ w, w ∈ clause e s := by
  obtain ⟨p,y⟩ := FordScene.ready h
  obtain ⟨n,j⟩ := (Alternating.has_number _).mp g.2.2.2.1
  exact ⟨_,(clause_iff ..).mpr ⟨g,p,n,y,j,rfl⟩⟩

theorem productive (b : Bool) (xs : List Input) (e : Event) :
    (∃ w, w ∈ run b xs e) ↔ Good e ∧ ∃ x ∈ xs, ∃ s, FordScene.Licenses b x s := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨g,x,a,s,_,_,d,_⟩ := (exact ..).mp h
    exact ⟨g,x,a,s,d⟩
  · rintro ⟨g,x,a,s,d⟩
    have h := (FordScene.selection b xs s).mpr ⟨x,a,d⟩
    obtain ⟨w,t⟩ := progress g h
    exact ⟨w,List.mem_flatMap.mpr ⟨s,h,t⟩⟩

/-- Equality of lists includes duplicate spellings from competing
lexical analyses. No validity hypotheses on any other fields. -/
theorem singular (b : Bool) (xs : List Input) (e : Event) (h : e.patient.count = 1) :
    run b xs e = FordSight.run b xs e := by
  have a := (FordSight.roles e).2.mpr h
  have same : clause e = FordSight.clause e := by
    funext s
    simp only [clause,FordSight.clause,a,Bool.and_true,objects_eq]
  rw [run,same,FordSight.run]

/-! ## Recovering both the base and the number without a count

All six direct endings have width two, and the only shared masculine
direct spelling is dual across the two rows. Restore the stem by one
cut, check its spelling and look for a compatible paradigm reading.
With accOnly false allow both direct rows. With accOnly true use the
case fixed by the event. The triple is the stem, its base without final
a, and the grammatical number. -/

def accept (accOnly : Bool) (cn : Paradigm.Cell) :=
  cn.1 == .acc || (!accOnly && cn.1 == .nom)

def decode (accOnly : Bool) (w : String) : Option (String × String × Count) :=
  let s := Unknown.restore w 2
  (Retroflex.base? s).bind fun p =>
    ((Paradigm.analyze s .masc w).find? (accept accOnly)).map fun cn => (s,p,cn.2)

def Allowed (accOnly : Bool) (c : Case) :=
  c = .acc ∨ accOnly = false ∧ c = .nom

theorem recover_direct {accOnly : Bool} {w s p : String} {c : Case} {n : Count}
    (b : Nominal.BaseOf s p) (a : Allowed accOnly c) (h : w ∈ Paradigm.forms p .masc c n) :
    decode accOnly w = some (s,p,n) := by
  have hb := (Nominal.parse_iff ..).mpr b
  have cut : Unknown.restore w 2 = s := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    have l : NamePool.width .masc c n = 2 := by
      rcases a with rfl|⟨_,rfl⟩ <;> cases n <;> decide +kernel
    rw [← l,← NamePool.uniform _ _ _ _ t ht]
    exact Unknown.restores hb t
  simp only [decode,cut,hb,Paradigm.analyze_exact hb h,Option.bind_some]
  rcases a with rfl|⟨rfl,rfl⟩
  · cases accOnly <;> cases n <;> rfl
  · cases n <;> rfl

-- connects: Panini.Whole.Unknown | Panini.Grammar.Paradigm | decode_iff | Replaying the restored stem permits one number even where two cases are possible.
theorem decode_iff (accOnly : Bool) (w s p : String) (n : Count) :
    decode accOnly w = some (s,p,n) ↔
      Nominal.BaseOf s p ∧ ∃ c, Allowed accOnly c ∧ w ∈ Paradigm.forms p .masc c n := by
  constructor
  · simp only [decode,Option.bind_eq_some,Option.map_eq_some',Prod.mk.injEq]
    rintro ⟨b,h,⟨c,m⟩,t,rfl,rfl,rfl⟩
    have a := List.find?_some (p := accept accOnly) t
    have l := List.mem_of_find?_eq_some t
    simp only [Paradigm.analyze,h,Paradigm.mem_search_iff] at l
    exact ⟨(Nominal.parse_iff ..).mp h,c,by simpa [accept,Allowed] using a,l⟩
  · rintro ⟨b,c,a,h⟩
    exact recover_direct b a h

theorem object_decode (w s p : String) (n : Count) :
    decode true w = some (s,p,n) ↔ Nominal.BaseOf s p ∧ w = p ++ ending n := by
  simp [decode_iff,Allowed,accusative]

/-- The observed second word needs no supplied noun or count. Its
decoded number still has to match the event, and its stem must have a
licensed naming analysis. -/
def Frame (e : Event) (w : Sight.Sentence) :=
  Good e ∧ w.1 = e.evidence.item.expected ∧ w.2.2 = "paśyati"

theorem readback (b : Bool) (xs : List Input) (e : Event) (w : Sight.Sentence) :
    w ∈ run b xs e ↔ Frame e w ∧ ∃ s p n, decode true w.2.1 = some (s,p,n) ∧
      Nominal.Numbered e.patient.count n ∧ s ∈ FordScene.stems b xs := by
  rw [exact]
  constructor
  · rintro ⟨g,x,h,s,p,n,t,r,k,rfl⟩
    exact ⟨⟨g,rfl,rfl⟩,s,p,n,(object_decode ..).mpr ⟨r,rfl⟩,k,
      (FordScene.selection ..).mpr ⟨x,h,t⟩⟩
  · rintro ⟨⟨g,u,v⟩,s,p,n,d,k,h⟩
    obtain ⟨x,a,t⟩ := (FordScene.selection ..).mp h
    obtain ⟨r,o⟩ := (object_decode ..).mp d
    exact ⟨g,x,a,s,p,n,t,r,k,Prod.ext u (Prod.ext o v)⟩

/-- The output determines both spellings and the number category on
any generating path, even if another source also supplied this stem. -/
theorem recover {e : Event} {s : String} {w : Sight.Sentence} (h : w ∈ clause e s) :
    ∃ p n, decode false w.2.1 = some (s,p,n) ∧ decode true w.2.1 = some (s,p,n) ∧
      Nominal.BaseOf s p ∧ Nominal.Numbered e.patient.count n := by
  obtain ⟨_,p,n,hb,hn,rfl⟩ := (clause_iff ..).mp h
  refine ⟨p,n,?_,(object_decode ..).mpr ⟨hb,rfl⟩,hb,hn⟩
  apply recover_direct (c := .acc) hb (.inl rfl)
  rw [accusative]
  exact .head _

/-! ## What changes with the cardinality or naming interpretation? -/

def recount (e : Event) (k : Nat) : Event := {e with patient := ⟨e.patient.id,k⟩}

/-- Once the column agrees, changing the count preserves even the
order and multiplicity of rival names. -/
theorem same_column (b : Bool) (xs : List Input) (e : Event) {k : Nat} {n : Count}
    (old : Nominal.Numbered e.patient.count n) (new : Nominal.Numbered k n) :
    run b xs (recount e k) = run b xs e := by
  have forms (s : String) : objects (recount e k) s = objects e s := by
    simp only [objects_eq,NamePool.forms,Nominal.agreement,Paradigm.derive?,recount,
      (Nominal.column ..).mpr old,(Nominal.column ..).mpr new]
  have same : clause (recount e k) = clause e := by
    funext s
    simp only [clause,forms]
    rfl
  rw [run,same,run]

/-- Given an actual observation, the converse holds even if only that
one triple is preserved. A plural certifies a lower bound of three. -/
theorem replay {b xs e w} (h : w ∈ run b xs e) (k : Nat) :
    w ∈ run b xs (recount e k) ↔
      ∃ n, Nominal.Numbered e.patient.count n ∧ Nominal.Numbered k n := by
  constructor
  · intro a
    obtain ⟨_,_,_,n,d,j,_⟩ := (readback ..).mp h
    obtain ⟨_,_,_,m,f,u,_⟩ := (readback ..).mp a
    have eq : n = m := congrArg (fun z => z.2.2) (Option.some.inj (d.symm.trans f))
    subst m
    exact ⟨n,j,u⟩
  · rintro ⟨_,j,u⟩
    rwa [same_column b xs e j u]

/-- No different stem or number can conceal an extra reading of
avatāra. An independent conventional analysis of that stem can. -/
-- connects: Panini.Whole.FordScene | Panini.Whole.Unknown | difference | A single count-free object parse transfers the bare-stem contrast to all three accusative columns.
theorem difference (xs : List Input) (e : Event) (w : Sight.Sentence) :
    (w ∈ run true xs e ∧ w ∉ run false xs e) ↔
    FordScene.Visible xs ∧ Frame e w ∧ ∃ p n,
      decode true w.2.1 = some ("avatāra",p,n) ∧ Nominal.Numbered e.patient.count n := by
  simp only [readback]
  constructor
  · rintro ⟨⟨f,s,p,n,d,k,h⟩,absent⟩
    obtain ⟨v,rfl⟩ := (FordScene.missing xs s).mp
      ⟨h,fun t => absent ⟨f,s,p,n,d,k,t⟩⟩
    exact ⟨v,f,p,n,d,k⟩
  · rintro ⟨v,f,p,n,d,k⟩
    obtain ⟨t,u⟩ := (FordScene.missing xs "avatāra").mpr ⟨v,rfl⟩
    refine ⟨⟨f,_,_,_,d,k,t⟩,?_⟩
    rintro ⟨_,s,_,_,a,_,h⟩
    have eq : s = "avatāra" := congrArg Prod.fst (Option.some.inj (a.symm.trans d))
    exact u (eq ▸ h)

theorem observable (xs : List Input) (e : Event) :
    (∃ w, w ∈ run true xs e ∧ w ∉ run false xs e) ↔ FordScene.Visible xs ∧ Good e := by
  simp only [difference]
  constructor
  · rintro ⟨_,v,f,_⟩
    exact ⟨v,f.1⟩
  · rintro ⟨v,g⟩
    obtain ⟨h,_⟩ := (FordScene.missing xs "avatāra").mpr ⟨v,rfl⟩
    obtain ⟨w,a⟩ := progress g h
    obtain ⟨p,n,_,d,_,j⟩ := recover a
    obtain ⟨_,_,_,_,_,rfl⟩ := (clause_iff ..).mp a
    exact ⟨_,v,⟨g,rfl,rfl⟩,p,n,d,j⟩

/-! ## Controls at the marker and word boundaries -/

def sample (k : Nat) : Event := recount (FordSight.sample .cow) k

theorem shared_dual :
    citation (sample 2) .acc .du "auṭ" ∧
    ¬ citation (sample 2) .acc .du "au" ∧
    ¬ citation (sample 2) .nom .du "au" ∧
    ¬ citation (sample 2) .acc .pl "śas" ∧
    citation (sample 9) .acc .pl "śas" ∧
    decode false "avatārau" = some ("avatāra","avatār",.du) ∧
    decode true "avatārau" = some ("avatāra","avatār",.du) ∧
    decode false "avatārāḥ" = some ("avatāra","avatār",.pl) ∧
    decode true "avatārāḥ" = none ∧
    decode true "avatārān" = some ("avatāra","avatār",.pl) ∧
    decode true "avatārāṇ" = none ∧ decode true "am" = none := by
  decide +kernel

open FordScene (river conventional other) in
theorem examples :
    run true [river] (sample 1) = [("gomatī","avatāram","paśyati")] ∧
    run true [river] (sample 2) = [("gomatī","avatārau","paśyati")] ∧
    run true [river] (sample 3) = [("gomatī","avatārān","paśyati")] ∧
    run false [river,other] (sample 12) = [("gomatī","avastārān","paśyati")] ∧
    run true [river,conventional] (sample 2) =
      [("gomatī","avatārau","paśyati"),("gomatī","avatārau","paśyati")] ∧
    run false [conventional] (recount (FordSight.sample .tree) 7) =
      [("vṛkṣavatī","avatārān","paśyati")] := by
  decide +kernel

open FordScene (river) in
theorem rejected :
    run true [river] (sample 0) = [] ∧
    run false [river] (sample 2) = [] ∧
    run true [river] {sample 2 with patient := ⟨4,2⟩} = [] ∧
    run true [river] {sample 2 with agent := ⟨4,2⟩} = [] ∧
    run true [river] {sample 5 with agent := ⟨6,1⟩} = [] ∧
    run true [river] {sample 4 with time := ⟨7,4,2,⟨1,some 2⟩,[]⟩} = [] ∧
    ("gomatī","avatārau","paśyataḥ") ∉ run true [river] (sample 2) ∧
    ("gomatī","avatārān","paśyati") ∉ run true [river] (sample 2) := by
  decide +kernel

end Panini.Whole.FordPlural
