import Panini.Certified.Genitives
import Panini.Whole.GenLoc

/-!
# Picking out part of a group, 2.3.41

Kāśikā gives the larger group either genitive or locative. Bālamanoramā
includes naming (a particular pupil among pupils). We take the reading
on which the individual members are distinguished for number.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.41.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.21.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.22.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.2.htm

The speaker supplies a roster of mentions of individuals, a complete
extension of the relevant attributes and the intended criterion. The
attribute code distinguishes, for instance, two different names. Missing
membership means absence in this finite interpretation. Repeated mentions
of an individual count once. We infer the picked set and count the whole
group. There is no separate count or case field. Predication about the
picked set, collective construals, external comparison and compounding
are outside the result. The noun denotes the group members. Its lexical
analysis uses the ordinary short-a paradigms or the six alternating stems
of Nouns, with pause forms and the unsplit convention.
-/

namespace Panini.Whole.SeparationCase
open Batch Certified.Genitives
open B063 (Case Count)

abbrev Attribute := Basis × Nat

structure Input where
  mentions : List Nat
  facts : List (Nat × Attribute)
  criterion : Attribute
  noun : Nouns.Entry

/-- Independent witnesses on opposite sides of the distinction. -/
def Contrast (x : Input) :=
  (∃ i ∈ x.mentions, (i,x.criterion) ∈ x.facts) ∧
  (∃ j ∈ x.mentions, (j,x.criterion) ∉ x.facts)

/-- Any enumeration without repetition may witness the size. -/
def Size (x : Input) (k : Nat) :=
  ∃ xs : List Nat, xs.Nodup ∧ (∀ i, i ∈ xs ↔ i ∈ x.mentions) ∧ xs.length = k

def Column (x : Input) (n : Count) :=
  ∃ k, Size x k ∧ Nominal.Numbered k n

def size (x : Input) := (Unknown.unique x.mentions).length

theorem size_iff (x : Input) (k : Nat) : Size x k ↔ size x = k := by
  constructor
  · rintro ⟨xs,nd,h,rfl⟩
    apply Nat.le_antisymm
    · exact Capacity.bound_by_cover (Unknown.nodup _) xs
        (fun {i} hi => (h i).mpr ((Unknown.mem_unique ..).mp hi))
    · exact Capacity.bound_by_cover nd _ (fun {i} hi => (Unknown.mem_unique ..).mpr ((h i).mp hi))
  · rintro rfl
    exact ⟨_,Unknown.nodup _,fun i => Unknown.mem_unique i _,rfl⟩

theorem column_iff (x : Input) (n : Count) :
    Column x n ↔ Nominal.Numbered (size x) n := by simp [Column,size_iff]

theorem minimum {x : Input} (h : Contrast x) : 2 ≤ size x := by
  obtain ⟨⟨i,hi,yes⟩,⟨j,hj,no⟩⟩ := h
  have ne : i ≠ j := fun e => no (e ▸ yes)
  have nd : [i,j].Nodup := by simp [ne]
  exact Capacity.bound_by_cover nd (Unknown.unique x.mentions) (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact (Unknown.mem_unique ..).mpr hi
    · obtain rfl := List.mem_singleton.mp ha
      exact (Unknown.mem_unique ..).mpr hj)

theorem nonsingular {x : Input} {n : Count} (h : Contrast x) (hn : Column x n) :
    n ≠ .sg := by
  rintro rfl
  have e : size x = 1 := (column_iff ..).mp hn
  have := minimum h
  omega

def comparison (x : Input) : Comparison :=
  let group := Unknown.unique x.mentions
  ⟨group.filter (fun i => x.facts.contains (i,x.criterion)),group,some x.criterion.1⟩

def rule := Cases.localRule exactInternal
def prepare (x : Input) : Nouns.Context Comparison := ⟨comparison x,x.noun,size x⟩
def run (x : Input) := (Nouns.grammar rule.plan false).run (prepare x)

def Row (c : Case) := c = .gen ∨ c = .loc

theorem decision (x : Input) (n : Count) (c : Case) :
    internalComparison (Cases.canonical (comparison x) n c) = true ↔ Contrast x ∧ Row c := by
  rw [exactInternal.iff_spec,internalSpec,Cases.reads_iff,Cases.reads_iff]
  simp only [Cases.canonical,comparison,List.mem_filter,List.contains_iff,Unknown.mem_unique]
  constructor
  · rintro ⟨_,⟨i,mi,fi⟩,_,⟨j,mj,nj⟩,row⟩
    exact ⟨⟨⟨i,mi,fi⟩,j,mj,fun f => nj ⟨mj,f⟩⟩,row⟩
  · rintro ⟨⟨⟨i,mi,fi⟩,j,mj,nj⟩,row⟩
    exact ⟨⟨_,rfl⟩,⟨i,mi,fi⟩,fun _ m => m.1,⟨j,mj,fun m => nj m.2⟩,row⟩

theorem permits (x : Input) (n : Count) (c : Case) :
    rule.plan.permits (comparison x) n c ↔ Contrast x ∧ Row c :=
  (exactInternal.iff_spec _).symm.trans (decision x n c)

theorem domain (x : Input) : run x ≠ [] ↔ x.noun.Available ∧ Contrast x := by
  rw [run,Nouns.total]
  change (x.noun.Available ∧ ∃ n c, Nominal.Numbered (size x) n ∧
    rule.plan.permits (comparison x) n c) ↔ _
  simp only [permits]
  constructor
  · rintro ⟨a,_,_,_,h,_⟩
    exact ⟨a,h⟩
  · rintro ⟨a,h⟩
    obtain ⟨n,hn⟩ := (Alternating.has_number _).mp (Nat.lt_of_lt_of_le (by decide : 0 < 2)
      (minimum h))
    exact ⟨a,n,.gen,hn,h,.inl rfl⟩

def Cell (x : Input) (c : Case) (n : Count) (w : String) :=
  ∃ r t, (((c,n),r,t),w) ∈ run x

theorem cell_iff (x : Input) (c : Case) (n : Count) (w : String) :
    Cell x c n w ↔ Column x n ∧ (c,n) ∈ Nouns.analyze x.noun w ∧ Contrast x ∧ Row c := by
  rw [Cell,run,Nouns.inverse,Nouns.read_iff,column_iff]
  simp only [prepare,permits]

def Mark (c : Case) (n : Count) (a : String) :=
  (n = .du ∧ Row c ∧ a = "os") ∨
  (n = .pl ∧ ((c = .gen ∧ a = "ām") ∨ (c = .loc ∧ a = "sup")))

private theorem mark_iff (c : Case) (n : Count) (a : String) (hn : n ≠ .sg) :
    Mark c n a ↔ Row c ∧ a = B063.sup c n := by
  cases n <;> cases c <;> simp_all [Mark,Row,B063.sup]

def Witness (x : Input) (c : Case) (n : Count) (a w : String) :=
  ∃ r t, (((c,n),r,t),w) ∈ run x ∧ Nouns.citation t = a

theorem affix (x : Input) (c : Case) (n : Count) (a w : String) :
    Witness x c n a w ↔ Cell x c n w ∧ a = B063.sup c n := by
  have label : ∀ r t, (((c,n),r,t),w) ∈ run x → Nouns.citation t = B063.sup c n := by
    intro r t m
    obtain ⟨⟨_,hn,_,rfl⟩,hw⟩ := (Nouns.full rule.plan false (prepare x) _ _ _ _).mp m
    exact Nouns.issued _ _ _ _ hn hw
  constructor
  · rintro ⟨r,t,m,rfl⟩
    exact ⟨⟨r,t,m⟩,label r t m⟩
  · rintro ⟨⟨r,t,m⟩,rfl⟩
    exact ⟨r,t,m,label r t m⟩

-- connects: Panini.Certified.Genitives | Panini.Whole.Context | complete | A distinguishing predicate on the roster determines the two case rows. Only their actual dual or plural citations can survive inflection and analysis.
theorem complete (x : Input) (c : Case) (n : Count) (a w : String) :
    Witness x c n a w ↔ Contrast x ∧ Column x n ∧ Mark c n a ∧
      (c,n) ∈ Nouns.analyze x.noun w := by
  rw [affix,cell_iff]
  constructor
  · rintro ⟨⟨hn,hw,h,row⟩,eq⟩
    exact ⟨h,hn,(mark_iff _ _ _ (nonsingular h hn)).mpr ⟨row,eq⟩,hw⟩
  · rintro ⟨h,hn,mark,hw⟩
    obtain ⟨row,eq⟩ := (mark_iff _ _ _ (nonsingular h hn)).mp mark
    exact ⟨⟨hn,hw,h,row⟩,eq⟩

/-- Every licensed row and citation reaches a complete history. -/
theorem progress (x : Input) (c : Case) (n : Count) (a : String) :
    (∃ w, Witness x c n a w) ↔ x.noun.Available ∧ Contrast x ∧ Column x n ∧ Mark c n a := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨h,hn,mark,_⟩ := (complete ..).mp hw
    obtain ⟨_,_,m,_⟩ := hw
    exact ⟨((domain x).mp (List.ne_nil_of_mem m)).1,h,hn,mark⟩
  · rintro ⟨av,h,hn,mark⟩
    obtain ⟨row,eq⟩ := (mark_iff _ _ _ (nonsingular h hn)).mp mark
    obtain ⟨t,w,m⟩ := Nouns.continues rule.plan false (prepare x) (c,n) ((prepare x).ask c)
      ⟨av,(column_iff ..).mp hn,(permits ..).mpr ⟨h,row⟩,rfl⟩
    exact ⟨w,(affix ..).mpr ⟨⟨_,t,m⟩,eq⟩⟩

def Spells (x : Input) (c : Case) (w : String) := ∃ n, Cell x c n w

theorem spelling (x : Input) (c : Case) (w : String) :
    Spells x c w ↔ Contrast x ∧ Row c ∧ Stake.Form false x.noun (size x) c w := by
  simp only [Spells,cell_iff,column_iff,Stake.Form,Nouns.reverse]
  exact ⟨fun ⟨n,hn,m,h,r⟩ => ⟨h,r,n,hn,m⟩,fun ⟨h,r,n,hn,m⟩ => ⟨n,hn,m,h,r⟩⟩

-- connects: Panini.Whole.Context | Panini.Whole.GenLoc | collision | A shared spelling of both partitive histories recovers two distinct individuals even with repetitions in the input and a single individual picked out.
theorem collision (x : Input) (w : String) :
    Spells x .gen w ∧ Spells x .loc w ↔
      Contrast x ∧ Size x 2 ∧ (x.noun,.gen,.du) ∈ Unknown.identify w := by
  rw [spelling,spelling,size_iff]
  have same : GenLoc.sameStem x.noun x.noun := by cases x.noun <;> rfl
  constructor
  · rintro ⟨⟨h,_,a⟩,_,_,b⟩
    obtain ⟨e,_,_,m⟩ := (GenLoc.shared ..).mp ⟨a,b⟩
    exact ⟨h,e,m⟩
  · rintro ⟨h,e,m⟩
    obtain ⟨a,b⟩ := (GenLoc.shared false false x.noun x.noun (size x) (size x) w).mpr
      ⟨e,e,same,m⟩
    exact ⟨⟨h,.inl rfl,a⟩,h,.inr rfl,b⟩

/-- Termination uses structural recursion over finite lists of mentions
and facts, then one count lookup and a fixed scan of the seven rows.
Exactly two rows survive on a valid input. Neither row can be singular,
so each ordinary or alternating request has just one complete history. -/
private theorem one (x : Input) (av : x.noun.Available) (n : Count)
    (hn : Nominal.Numbered (size x) n) (ns : n ≠ .sg) (c : Case) :
    ((Nouns.inflect false).outputs ⟨x.noun,c,size x⟩).length = 1 := by
  generalize x.noun = e at av ⊢
  cases e with
  | ordinary s g =>
    obtain ⟨b,hb⟩ := av
    have t := Nominal.multiplicity false ⟨s,g,c,size x⟩ b n hb hn
    simpa [Pass.outputs,Nouns.inflect,Nouns.run,ns] using t
  | alternating r =>
    have t := congrArg List.length (Alternating.outputs false ⟨r,c,size x⟩ n hn)
    rw [Derivation.StemAlternation.form_count] at t
    simpa [Pass.outputs,Nouns.inflect,Nouns.run,ns] using t

theorem two_histories (x : Input) (av : x.noun.Available) (h : Contrast x) :
    (run x).length = 2 := by
  obtain ⟨n,hn⟩ := (Alternating.has_number _).mp (Nat.lt_of_lt_of_le (by decide : 0 < 2)
    (minimum h))
  have only := one x av n hn (nonsingular h ((column_iff ..).mpr hn))
  have rows : rule.plan.rows (comparison x) (Grammar.Roles.nominalCount n) = [.gen,.loc] := by
    simp [rule,Cases.localRule,Cases.Test.plan,Cases.allCases,decision,h,Row]
  have requests : (Nouns.selection rule.plan).outputs (prepare x) =
      [⟨x.noun,.gen,size x⟩,⟨x.noun,.loc,size x⟩] := by
    change (Nouns.queries rule.plan (prepare x)).map Prod.snd = _
    simp [Nouns.queries,prepare,(Nouns.available_iff x.noun).mpr av,
      (Nominal.column ..).mpr hn,rows,Nouns.Context.ask]
  rw [run,← List.length_map (f := Prod.snd),← Pass.outputs,Nouns.grammar,Pass.outputs_chain,
    requests]
  simp [only]

theorem bound (x : Input) : (run x).length ≤ 2 := by
  by_cases m : run x = []
  · simp [m]
  obtain ⟨av,h⟩ := (domain x).mp m
  exact Nat.le_of_eq (two_histories x av h)

def report (x : Input) :=
  (run x).map fun p => (p.1.1,Nouns.citation p.1.2.2,p.2)

/-- Naming a pupil, then changing the roster or the evidence alone. -/
def pupils : Input := ⟨[7,9,7],[(7,.name,11),(9,.name,12)],(.name,11),.ordinary "chātra" .masc⟩

theorem controls :
    report pupils = [((.gen,.du),"os","chātrayoḥ"),((.loc,.du),"os","chātrayoḥ")] ∧
    report {pupils with mentions := [7,9,8]} =
      [((.gen,.pl),"ām","chātrāṇām"),((.loc,.pl),"sup","chātreṣu")] ∧
    report {pupils with mentions := [7,7,7]} = [] ∧
    report {pupils with facts := [(7,.name,11),(9,.name,11)]} = [] ∧
    report {pupils with facts := [(8,.name,11)]} = [] ∧
    report {pupils with criterion := (.action,11)} = [] ∧
    report {pupils with noun := .ordinary "yuvan" .masc} = [] ∧
    report {pupils with noun := .alternating (.anStem .youth),mentions := [7,9,8]} =
      [((.gen,.pl),"ām","yūnām"),((.loc,.pl),"sup","yuvasu")] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.SeparationCase
