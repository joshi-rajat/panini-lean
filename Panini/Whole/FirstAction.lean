import Panini.Whole.BhujExamples

/-!
# Earlier actions with agre, prathama or pūrva

* [Kāśikā, Nyāsa and Tattvabodhinī on 3.4.24](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.24.htm)
* [Kāśikā and Nyāsa on 3.4.23](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.23.htm)
* [Padamañjarī on 3.4.21–24](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/चतुर्थः_पादः)

The participant comparison means, for example, eating before the other
diners. A word already expressing the priority of eating over going
excludes this temporal construction. Spatial agre contributes nothing to
24. Rule 20 concerns a separate description with a ranked landmark.
Following Padamañjarī, repeated eating keeps the obligatory pair of
alternatives under 22 even in the presence of a participant comparison.

The two versions of the veto below separate a question about the reach
of 23 from the evidence for any individual rule. The local certificate
reconstructs a proposal of 21 or 22. The broader reading suggested by
the discussion of the pūrvakāla section in the Nyāsa extends the ban
to a single ṇamul introduced only by 24. This extension is an explicit
interpretive choice. Neither version treats a ban as a positive license
to defer. Deferral in this fragment comes only from 24. A finite
continuation of a deferred clause is outside the generator.

We use Bhuj's lexicon, episode analysis and supplied semantic scopes.
Context words remain outside the printed span. In particular this does
not infer a comparison class from a bare spelling or form a compound.
-/

namespace Panini.Whole.FirstAction
open Bhuj Certified

inductive Policy where
  | recorded
  | temporal
  deriving DecidableEq, Repr

inductive Decision where
  | build (s : Suffix)
  | defer
  deriving DecidableEq, Repr

def Participant (b : Block) :=
  ("agre",Nonfinite.Scope.participantOrder) ∈ b.context ∨
  ("prathama",Nonfinite.Scope.participantOrder) ∈ b.context ∨
  ("pūrva",Nonfinite.Scope.participantOrder) ∈ b.context

def Special (b : Block) := ¬Frequent b ∧ Participant b

def Prepared (x : Main) (b : Block) :=
  entry b.head.act ∈ row x.book b.head.act ∧ Coherent b ∧ ModeOK b ∧ Before x b ∧
  ∀ m ∈ b.context, m.2 ≠ .actionOrder

def Closed (b : Block) :=
  (∃ m ∈ b.context, m.1 = "yad") ∧ b.awaiting = []

def closed (b : Block) :=
  b.context.any (fun m => m.1 == "yad") && b.awaiting.isEmpty

theorem closed_iff (b : Block) : closed b = true ↔ Closed b := by
  simp [closed,Closed,List.any_eq_true]

theorem eligible (x : Main) (b : Block) :
    Eligible x b ↔ Prepared x b ∧ ¬Closed b := by
  exact ⟨fun ⟨a,c,m,t,o,y⟩ => ⟨⟨a,c,m,t,o⟩,fun h => y h.1 h.2⟩,
    fun ⟨⟨a,c,m,t,o⟩,h⟩ => ⟨a,c,m,t,o,fun y u => h ⟨y,u⟩⟩⟩

/-- Keep the lexical identity and timing fixed when asking for deferral. -/
def request (x : Main) (b : Block) : Decision → Nonfinite.Sequence
  | .build s => query x b s false
  | .defer =>
    let q := query x b .ktva false
    {q with i := {q.i with out := .defer}}

theorem first_iff (x : Main) (b : Block) (d : Decision) :
    Nonfinite.first (request x b d) = true ↔ GoodPair x b ∧ Special b := by
  rw [Nonfinite.exactFirst.iff_spec]
  rcases d with (s | _)
  · cases s <;>
      simp [Nonfinite.FirstSpec,Nonfinite.Prior,Nonfinite.Takes,Nonfinite.Form,
        Nonfinite.attach,request,query,name,GoodPair,Special,Participant,← repeated_iff,and_assoc]
  · simp [Nonfinite.FirstSpec,Nonfinite.Prior,Nonfinite.Takes,request,query,
      GoodPair,Special,Participant,← repeated_iff,and_assoc]

def grant24 (x : Main) (b : Block) (d : Decision) :=
  listed (row x.book b.head.act) (entry b.head.act) && coherent b && shapeOK b &&
    Nonfinite.first (request x b d)

theorem grant24_iff (x : Main) (b : Block) (d : Decision) :
    grant24 x b d = true ↔ Prepared x b ∧ Special b := by
  simp only [grant24,Bool.and_eq_true,root,consistent,mode_iff,first_iff]
  constructor
  · rintro ⟨⟨⟨a,c⟩,m⟩,⟨w,t,o⟩,h⟩
    exact ⟨⟨a,c,m,(compressed x b c).mp ⟨w,t⟩,o⟩,h⟩
  · rintro ⟨⟨a,c,m,t,o⟩,h⟩
    have v := (compressed x b c).mpr t
    exact ⟨⟨⟨a,c⟩,m⟩,⟨v.1,v.2,o⟩,h⟩

/-- Test the very same marked word against 23. A closed clause can
additionally veto a formation from 24 under the broader policy. -/
def reject (p : Policy) (x : Main) (b : Block) (s : Suffix) :=
  blocked x b s || (decide (p = .temporal) && closed b)

theorem reject_iff (p : Policy) (x : Main) (b : Block) (s : Suffix)
    (h : Prepared x b) :
    reject p x b s = true ↔ Closed b ∧ (Compatible b s ∨ p = .temporal) := by
  have v := (compressed x b h.2.1).mpr h.2.2.2.1
  have g : GoodPair x b := ⟨v.1,v.2,h.2.2.2.2⟩
  rw [reject,Bool.or_eq_true,refuses,Bool.and_eq_true,decide_eq_true_eq,closed_iff,
    and_or_left]
  simp [Closed,g,and_assoc,and_left_comm,and_comm]

def resolve (p : Policy) (x : Main) (b : Block) : Decision → Bool
  | .build s => select x b s || (grant24 x b (.build s) && !reject p x b s)
  | .defer => grant24 x b .defer

/-- A disjoint description. The ktvā outcome shared by 21 and 24
occurs once. Only 22 can contribute a repeated ṇamul. -/
def Licensed (p : Policy) (x : Main) (b : Block) : Decision → Prop
  | .build .ktva => Eligible x b
  | .build .namul => (Eligible x b ∧ Frequent b) ∨
      ((Prepared x b ∧ Special b) ∧ (p = .recorded ∨ ¬Closed b))
  | .defer => Prepared x b ∧ Special b

-- connects: Panini.Certified.Nonfinite | Panini.Whole.BhujClock | resolution | Compare every episode with the motion and resolve the two suffixes and deferral under each scope of the veto.
theorem resolution (p : Policy) (x : Main) (b : Block) (d : Decision) :
    resolve p x b d = true ↔ Licensed p x b d := by
  rcases d with (s | _)
  · rw [resolve,Bool.or_eq_true,selection,Bool.and_eq_true,grant24_iff,Bool.not_eq_true',
      ← Bool.not_eq_true]
    cases s with
    | ktva =>
      simp only [Licensed,Compatible,true_or,and_true]
      refine ⟨fun h => h.elim id ?_,Or.inl⟩
      rintro ⟨⟨a,_⟩,n⟩
      exact (eligible x b).mpr ⟨a,fun c =>
        n ((reject_iff p x b _ a).mpr ⟨c,.inl (.inl rfl)⟩)⟩
    | namul =>
      simp only [Licensed,Compatible,reduceCtorEq,false_or]
      apply or_congr_right
      apply and_congr_right
      rintro ⟨a,h⟩
      rw [reject_iff _ _ _ _ a]
      cases p <;> simp [Compatible,h.1]
  · exact grant24_iff x b _

def options (p : Policy) (x : Main) (b : Block) :=
  [Decision.build .ktva,.build .namul,.defer].filter (resolve p x b)

theorem options_iff (p : Policy) (x : Main) (b : Block) (d : Decision) :
    d ∈ options p x b ↔ Licensed p x b d := by
  have h : d ∈ [Decision.build .ktva,.build .namul,.defer] := by
    rcases d with (s | _)
    · cases s <;> decide
    · decide
  rw [options,List.mem_filter,and_iff_right h,resolution]

theorem distinct (p : Policy) (x : Main) (b : Block) : (options p x b).Nodup :=
  List.Pairwise.filter _ (show [Decision.build .ktva,.build .namul,.defer].Nodup by decide)

/-- The progress condition distinguishes an empty menu from a genuine
handoff. A veto of both marked forms can leave a handoff only through 24. -/
theorem available (p : Policy) (x : Main) (b : Block) :
    (∃ d, Licensed p x b d) ↔ Eligible x b ∨ (Prepared x b ∧ Special b) := by
  constructor
  · rintro ⟨(_|_),h⟩
    · rename_i s
      cases s with
      | ktva => exact .inl h
      | namul => exact h.elim (fun g => .inl g.1) (fun g => .inr g.1)
    · exact .inr h
  · rintro (h|h)
    · exact ⟨.build .ktva,h⟩
    · exact ⟨.defer,h⟩

theorem conservative (p : Policy) (x : Main) (b : Block) (h : ¬Special b) :
    (∀ s, resolve p x b (.build s) = select x b s) ∧ .defer ∉ options p x b := by
  constructor
  · intro s
    apply Bool.eq_iff_iff.mpr
    rw [resolution,selection]
    cases s <;> simp [Licensed,Compatible,h]
  · simp [options_iff,Licensed,h]

theorem repetition (p : Policy) (x : Main) (b : Block) (h : Frequent b) :
    (∀ s, .build s ∈ options p x b ↔ Eligible x b) ∧ .defer ∉ options p x b := by
  obtain ⟨a,n⟩ := conservative p x b (fun k => k.1 h)
  refine ⟨fun s => ?_,n⟩
  rw [options_iff,← resolution,a,selection]
  simp [Compatible,h]

theorem expressed (p : Policy) (x : Main) (b : Block) (w : String)
    (h : (w,Nonfinite.Scope.actionOrder) ∈ b.context) : options p x b = [] := by
  have n : ¬Prepared x b := fun k => k.2.2.2.2 _ h rfl
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro d m
  have k := (available p x b).mp ⟨d,(options_iff ..).mp m⟩
  exact k.elim (fun a => n ((eligible ..).mp a).1) (fun a => n a.1)

theorem refinement (x : Main) (b : Block) :
    options .temporal x b ⊆ options .recorded x b := by
  intro d m
  rw [options_iff] at m ⊢
  rcases d with (s | _)
  · cases s with
    | ktva => exact m
    | namul => exact m.elim Or.inl (fun h => .inr ⟨h.1,.inl rfl⟩)
  · exact m

theorem difference (x : Main) (b : Block) (d : Decision) :
    d ∈ options .recorded x b ∧ d ∉ options .temporal x b ↔
    d = .build .namul ∧ Prepared x b ∧ Special b ∧ Closed b := by
  rw [options_iff,options_iff]
  rcases d with (s | _)
  · cases s with
    | ktva => simp [Licensed]
    | namul =>
      simp only [Licensed,true_or,and_true,reduceCtorEq,false_or,true_and]
      constructor
      · rintro ⟨k,n⟩
        obtain ⟨a,m⟩ := k.resolve_left (fun h => n (.inl h))
        exact ⟨a,m,Classical.byContradiction fun z => n (.inr ⟨⟨a,m⟩,z⟩)⟩
      · rintro ⟨a,m,c⟩
        exact ⟨.inr ⟨a,m⟩,fun v => v.elim (fun h => m.1 h.2) (fun h => h.2 c)⟩
  · simp [Licensed]

/-!
## Extending the realized one-block sentence

Keep the complete old derivations of a gerund or a doubled expression.
For a single ṇamul only the boundary before vrajati is present. The
new branch uses exactly one nasal choice and never tests a fictitious
contact between copies. The annotated upapada is outside this span.
-/

def single (x : Main) (b : Block) :=
  if frequent b then [] else
    (realize b.head.act .namul).toList.flatMap fun w =>
      (principal x).flatMap fun t =>
        [false,true].filterMap fun bit =>
          if tryM .verb (segment .verb bit) then some (finish w .verb bit ++ t) else none

def Single (x : Main) (b : Block) (v : String) :=
  ∃ w t k bit, Realizes b.head.act .namul w ∧ ValidCopy b w none ∧
    (Going x ∧ Finite t) ∧ readHead t = some k ∧ w.toList.getLast? = some 'm' ∧
    Nasal k (segment k bit) ∧ v = finish w k bit ++ t

private theorem head_of_main (x : Main) (t : String) (h : Going x ∧ Finite t) :
    readHead t = some .verb := by
  have k := (principal_iff x t).mpr h
  rw [principal,if_pos ((moving_iff x).mpr h.1),finite.1,List.mem_singleton] at k
  rw [k]
  rfl

theorem single_iff (x : Main) (b : Block) (v : String) :
    v ∈ single x b ↔ Single x b v := by
  rw [single]
  split
  · rename_i h
    rw [repeated_iff] at h
    simp [Single,ValidCopy,h]
  · rename_i h
    rw [repeated_iff] at h
    have test (a : Bool) (w : String) :
        (if a then some w else none) = some v ↔ a = true ∧ w = v := by
      cases a <;> simp
    simp only [List.mem_flatMap,Option.mem_toList,Option.mem_def,List.mem_filterMap,
      forms_iff,principal_iff,test,nasal_test]
    constructor
    · rintro ⟨w,f,t,g,bit,_,n,e⟩
      have j := (forms_iff ..).mpr f
      rw [(forms ..).1,Option.some.injEq] at j
      exact ⟨w,t,.verb,bit,f,h,g,head_of_main _ _ g,j ▸ (edgeForm _).1,n,e.symm⟩
    · rintro ⟨w,t,k,bit,f,_,g,m,_,n,rfl⟩
      obtain rfl := Option.some.inj (m.symm.trans (head_of_main _ _ g))
      exact ⟨w,f,t,g,bit,by cases bit <;> decide,n,rfl⟩

def keep (s : Suffix) : List Choice × String → Option String
  | ([c],v) => if suffix c = s then some v else none
  | _ => none

theorem inherited (x : Main) (b : Block) (s : Suffix) (v : String) :
    v ∈ (Bhuj.run ⟨x,[b]⟩).filterMap (keep s) ↔
      ∃ c, suffix c = s ∧ Derives x [b] [c] v := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨cs,w⟩,d,m⟩
    rcases cs with (_|⟨c,(_|⟨_,_⟩)⟩)
    · contradiction
    · rw [keep] at m
      split at m
      · rename_i e
        cases m
        exact ⟨c,e,(Bhuj.exact ..).mp d⟩
      · contradiction
    · contradiction
  · rintro ⟨c,rfl,d⟩
    exact ⟨([c],v),(Bhuj.exact ..).mpr d,by simp [keep]⟩

/-- A successful deferral has one outcome, none. An impossible branch
has no outcomes. No empty string stands for a deferred verb. -/
def spell (x : Main) (b : Block) : Decision → List (Option String)
  | .defer => [none]
  | .build s =>
    (((Bhuj.run ⟨x,[b]⟩).filterMap (keep s)) ++
      (if s = .namul then single x b else [])).map some

def Spoken (x : Main) (b : Block) : Decision → Option String → Prop
  | .defer,y => y = none
  | .build s,y => ∃ v, y = some v ∧
      ((∃ c, suffix c = s ∧ Derives x [b] [c] v) ∨ (s = .namul ∧ Single x b v))

theorem spell_iff (x : Main) (b : Block) (d : Decision) (y : Option String) :
    y ∈ spell x b d ↔ Spoken x b d y := by
  rcases d with (s | _)
  · cases s <;>
      simp only [spell,Spoken,List.mem_map,List.mem_append,inherited,reduceCtorEq,if_false,
        if_true,single_iff,List.not_mem_nil,or_false,false_and,true_and,eq_comm (a := y),and_comm]
  · simp [spell,Spoken]

private theorem usual (x : Main) (b : Block) (g : Going x)
    (a : Eligible x b) (c : Choice) (h : Compatible b (suffix c)) :
    ∃ y, Spoken x b (.build (suffix c)) y := by
  refine ⟨some (Bhuj.render [b] [c]),_,rfl,.inl ⟨c,rfl,?_⟩⟩
  exact (normal ..).mpr ⟨⟨a,(menu ..).mpr h,g⟩,rfl⟩

theorem continues (p : Policy) (x : Main) (b : Block) (d : Decision)
    (g : Going x) (h : Licensed p x b d) : ∃ y, Spoken x b d y := by
  rcases d with (s | _)
  · cases s with
    | ktva => exact usual x b g h .gerund (.inl rfl)
    | namul =>
      rw [Licensed] at h
      rcases h with ⟨a,f⟩|⟨⟨_,m⟩,_⟩
      · exact usual x b g a (.nasal false false) (.inr f)
      · let w := text b.head.act .namul
        let v := finish w .verb false ++ "vrajati"
        exact ⟨some v,v,rfl,.inr ⟨rfl,w,"vrajati",.verb,false,(forms ..).2,m.1,
          ⟨g,finite.2⟩,rfl,(edgeForm _).1,(nasal ..).mpr ⟨false,rfl⟩,rfl⟩⟩
  · exact ⟨none,rfl⟩

def run (p : Policy) (x : Main) (b : Block) :=
  if Bhuj.admit x then
    (options p x b).flatMap fun d => (spell x b d).map fun y => (d,y)
  else []

def Derivation (p : Policy) (x : Main) (b : Block) (d : Decision) (y : Option String) :=
  Going x ∧ Licensed p x b d ∧ Spoken x b d y

-- connects: Panini.Certified.Nonfinite | Panini.Certified.Consonants | exact | Carry each admitted temporal choice through the one-block sentence with just the nasal contacts belonging to it.
theorem exact (p : Policy) (x : Main) (b : Block) (d : Decision) (y : Option String) :
    (d,y) ∈ run p x b ↔ Derivation p x b d y := by
  rw [run,Derivation,← moving_iff]
  split
  · rename_i g
    simp only [g,true_and,List.mem_flatMap,options_iff,List.mem_map,spell_iff,Prod.mk.injEq]
    exact ⟨by rintro ⟨_,a,_,m,rfl,rfl⟩; exact ⟨a,m⟩,
      by rintro ⟨a,m⟩; exact ⟨_,a,_,m,rfl,rfl⟩⟩
  · rename_i g
    simp [g]

theorem realized (p : Policy) (x : Main) (b : Block) (d : Decision) :
    (∃ y, (d,y) ∈ run p x b) ↔ Going x ∧ d ∈ options p x b := by
  simp only [exact,Derivation,options_iff]
  constructor
  · rintro ⟨_,g,h,_⟩
    exact ⟨g,h⟩
  · rintro ⟨g,h⟩
    obtain ⟨y,t⟩ := continues _ _ _ _ g h
    exact ⟨y,g,h,t⟩

def grammar (p : Policy) : Pass (Main × Block) Decision (Option String) where
  accepts i := Going i.1 ∧ (Eligible i.1 i.2 ∨ (Prepared i.1 i.2 ∧ Special i.2))
  allows i := Derivation p i.1 i.2
  run i := run p i.1 i.2
  checked i := exact p i.1 i.2
  progress i := by
    rw [← available p i.1 i.2]
    constructor
    · rintro ⟨g,d,h⟩
      obtain ⟨y,t⟩ := continues _ _ _ _ g h
      exact ⟨d,y,g,h,t⟩
    · rintro ⟨d,_,g,h,_⟩
      exact ⟨g,d,h⟩

theorem handoff (p : Policy) (x : Main) (b : Block) (d : Decision) :
    (d,none) ∈ run p x b ↔
      d = .defer ∧ Going x ∧ Prepared x b ∧ ¬Frequent b ∧ Participant b := by
  rw [exact]
  cases d <;> simp [Derivation,Spoken,Licensed,Special]

/-!
## Examples and boundary cases

Kāśikā illustrates all three adverbs with eating and motion. In the
first test the first two marked formations are joined with vrajati.
The final none leaves the finite alternative open. The tests mixing
yad and agre below are synthetic probes of the two policies.
-/

def meal (w : String) (scope : Nonfinite.Scope) (twice : Bool := false) : Block :=
  {prior .eat 0 twice with context := [(w,scope)]}

theorem first_meal :
    run .temporal (journey 2) (meal "agre" .participantOrder) =
      [(.build .ktva,some "bhuktvāvrajati"),(.build .namul,some "bhojaṃvrajati"),
       (.build .namul,some "bhojav̐vrajati"),(.defer,none)] ∧
    options .temporal (journey 2) (meal "prathama" .participantOrder) =
      [.build .ktva,.build .namul,.defer] ∧
    options .temporal (journey 2) (meal "pūrva" .participantOrder) =
      [.build .ktva,.build .namul,.defer] := ⟨rfl,rfl,rfl⟩

theorem contrasts :
    options .temporal (journey 2) (meal "agre" .space) = [.build .ktva] ∧
    options .temporal (journey 2) (meal "pūrva" .actionOrder) = [] ∧
    options .temporal (journey 2) (meal "other" .participantOrder) = [.build .ktva] ∧
    options .temporal (journey 2) (meal "agre" .participantOrder true) =
      [.build .ktva,.build .namul] ∧
    options .temporal (journey 1) (meal "agre" .participantOrder true) = [] ∧
    options .temporal (journey 0) (meal "agre" .participantOrder) = [] ∧
    options .temporal (journey 2)
      {meal "agre" .participantOrder with head := {episode .eat 0 with who := 8}} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def relative (twice : Bool) (needs : List Nat) : Block :=
  {prior .eat 0 twice with
    context := [("yad",.other),("agre",.participantOrder)],awaiting := needs}

theorem veto_cases :
    options .recorded (journey 2) (relative false []) = [.build .namul,.defer] ∧
    run .temporal (journey 2) (relative false []) = [(.defer,none)] ∧
    options .temporal (journey 2) (relative false [1]) = [.build .ktva,.build .namul,.defer] ∧
    options .recorded (journey 2) (relative true []) = [] ∧
    options .temporal (journey 2) (relative true []) = [] ∧
    options .temporal (journey 2) (relative true [1]) = [.build .ktva,.build .namul] ∧
    options .temporal (journey 2) (meal "yad" .other) = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.FirstAction
