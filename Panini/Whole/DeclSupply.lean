import Panini.Whole.DeclRecover

/-!
# Reading a complete clause with a supplied pool of lexical analyses

Take an arbitrary pool of the instrument and locus analyses of FordScene,
with the same masculine convention as DeclOrigins. Lexical evidence can be
reused. Each headword must be licensed by an actual member of the pool.
The lexical site and the overt participant role remain separate.

The key fact is DeclRecover.observation for the full inventory. Even
if several assignments of participant roles survive, they agree on the
ordered headwords recovered from the unspaced text. A restriction of the
inventory therefore preserves every reading in order or eliminates all
of them. The lexical contrast is that of FordScene.missing at 3.3.120.
-/

namespace Panini.Whole.DeclSupply
open ToolRivals (Input)
open FordScene (Licenses Visible)
open DeclOrigins (book noun)
open DeclLexicon (Book Plan machine start entries nouns)
open DeclListen (Reading)

def supply (b : Bool) (us : List Input) := (FordScene.stems b us).map noun

def read (b : Bool) (us : List Input) (p : Plan) (w : String) :=
  DeclQuery.read (machine (supply b us) p) start w

def Covers (b : Bool) (us : List Input) (xs : Book) :=
  ∀ e ∈ xs, ∃ x ∈ us, ∃ s, e = noun s ∧ Licenses b x s

theorem supply_iff (b : Bool) (us : List Input) (e : Nouns.Entry) :
    e ∈ supply b us ↔ ∃ x ∈ us, ∃ s, e = noun s ∧ Licenses b x s := by
  simp only [supply,List.mem_map,FordScene.selection]
  exact ⟨fun ⟨s,⟨x,h,k⟩,e⟩ => ⟨x,h,s,e.symm,k⟩,
    fun ⟨x,h,s,e,k⟩ => ⟨s,⟨x,h,k⟩,e.symm⟩⟩

theorem covered (b : Bool) (us : List Input) (xs : Book) :
    xs ⊆ supply b us ↔ Covers b us xs :=
  ⟨fun h _ m => (supply_iff ..).mp (h m),fun h e m => (supply_iff ..).mpr (h e m)⟩

theorem within (b : Bool) (us : List Input) : supply b us ⊆ book false := by
  intro e h
  obtain ⟨x,_,s,rfl,l⟩ := (supply_iff ..).mp h
  rw [DeclOrigins.vocabulary]
  exact List.mem_map.mpr ⟨s,(FordCatalog.image_iff b s).mpr ⟨x,l⟩,rfl⟩

private theorem passes (b : Bool) (us : List Input) (r : Reading) :
    (entries true r.1).all (supply b us).contains = true ↔
      entries true r.1 ⊆ supply b us := by
  simp only [List.all_eq_true,List.contains_iff_mem,List.subset_def]

theorem selection (b : Bool) (us : List Input) (p : Plan) (w : String) :
    read b us p w = (DeclSpans.read p w).filter fun r =>
      (entries true r.1).all (supply b us).contains := by
  rw [read,DeclSpans.read,DeclQuery.read,DeclQuery.read,List.filter_filter]
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,passes,DeclLexicon.allows,DeclLexicon.allows]
  exact ⟨fun ⟨h,k⟩ => ⟨h,List.Subset.trans h (within b us),k⟩,
    fun ⟨h,_,k⟩ => ⟨h,k⟩⟩

theorem member (b : Bool) (us : List Input) (p : Plan) (w : String) (r : Reading) :
    r ∈ read b us p w ↔ r ∈ DeclSpans.read p w ∧ entries true r.1 ⊆ supply b us := by
  rw [selection,List.mem_filter,passes]

variable {p : Plan} {w : String} {r : Reading}

/-- A witness for any plan can certify retention under every plan. -/
theorem retain (b : Bool) (us : List Input) (h : r ∈ DeclSpans.read p w)
    (ok : entries true r.1 ⊆ supply b us) (q : Plan) :
    read b us q w = DeclSpans.read q w := by
  rw [selection,List.filter_eq_self]
  intro t ht
  rw [passes,(DeclRecover.observation ht h).1]
  exact ok

theorem reject (b : Bool) (us : List Input) (h : r ∈ DeclSpans.read p w)
    (bad : ¬entries true r.1 ⊆ supply b us) (q : Plan) : read b us q w = [] := by
  rw [selection,List.filter_eq_nil_iff]
  intro t ht
  rw [passes,(DeclRecover.observation ht h).1]
  exact bad

-- connects: Panini.Whole.DeclRecover | Panini.Whole.FordScene | witness | One recovered list of headwords decides whether the supplied pool retains the entire ordered list of readings.
theorem witness (b : Bool) (us : List Input) (h : r ∈ DeclSpans.read p w) :
    read b us p w = DeclSpans.read p w ↔ entries true r.1 ⊆ supply b us :=
  ⟨fun eq => ((member ..).mp (eq.symm ▸ h)).2,fun ok => retain b us h ok p⟩

theorem dichotomy (b : Bool) (us : List Input) (p : Plan) (w : String) :
    read b us p w = DeclSpans.read p w ∨ read b us p w = [] := by
  by_cases e : read b us p w = []
  · exact .inr e
  obtain ⟨_,m⟩ := List.exists_mem_of_ne_nil _ e
  obtain ⟨h,k⟩ := (member ..).mp m
  exact .inl ((witness b us h).mpr k)

/-- Requiring a single input to license every occurrence is equivalent
to retaining the complete list using just that input. -/
theorem single (b : Bool) (us : List Input) (h : r ∈ DeclSpans.read p w) :
    (∃ x ∈ us, read b [x] p w = DeclSpans.read p w) ↔
      ∃ x ∈ us, ∀ e ∈ entries true r.1, ∃ s, e = noun s ∧ Licenses b x s := by
  simp only [witness b _ h,covered,Covers,List.mem_singleton,exists_eq_left]

/-! ## The additional river analysis -/

theorem extends_pool (us : List Input) : supply false us ⊆ supply true us := by
  intro e h
  obtain ⟨x,m,s,rfl,k⟩ := (supply_iff ..).mp h
  refine (supply_iff ..).mpr ⟨x,m,s,rfl,?_⟩
  rcases k with a | ⟨a,r⟩
  · exact .inl a
  · exact .inr ⟨.inl (a.resolve_right (fun h => Bool.noConfusion h.1)),r⟩

theorem missing (us : List Input) (e : Nouns.Entry) :
    (e ∈ supply true us ∧ e ∉ supply false us) ↔ Visible us ∧ e = noun "avatāra" := by
  simp only [supply,List.mem_map]
  constructor
  · rintro ⟨⟨s,h,rfl⟩,k⟩
    obtain ⟨v,rfl⟩ := (FordScene.missing ..).mp ⟨h,fun t => k ⟨s,t,rfl⟩⟩
    exact ⟨v,rfl⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨h,k⟩ := (FordScene.missing us "avatāra").mpr ⟨v,rfl⟩
    refine ⟨⟨_,h,rfl⟩,?_⟩
    rintro ⟨s,t,eq⟩
    exact k ((Nouns.Entry.ordinary.inj eq).1 ▸ t)

theorem difference (us : List Input) (h : r ∈ read true us p w) :
    r ∉ read false us p w ↔ Visible us ∧ noun "avatāra" ∈ entries true r.1 := by
  obtain ⟨a,v⟩ := (member ..).mp h
  constructor
  · intro n
    apply Classical.byContradiction
    intro absent
    apply n
    refine (member ..).mpr ⟨a,?_⟩
    intro e m
    by_cases k : e ∈ supply false us
    · exact k
    obtain ⟨j,rfl⟩ := (missing us e).mp ⟨v m,k⟩
    exact (absent ⟨j,m⟩).elim
  · rintro ⟨j,m⟩ g
    exact ((missing us _).mpr ⟨j,rfl⟩).2 (((member ..).mp g).2 m)

/-- If the two lists differ then the strict list is empty and the
relaxed one contains all readings of the full inventory. -/
theorem gap (us : List Input) (p : Plan) (w : String) :
    read true us p w ≠ read false us p w ↔
      read true us p w ≠ [] ∧ read false us p w = [] := by
  constructor
  · intro ne
    have empty : read false us p w = [] := by
      apply Classical.byContradiction
      intro pos
      obtain ⟨_,m⟩ := List.exists_mem_of_ne_nil _ pos
      obtain ⟨a,v⟩ := (member ..).mp m
      exact ne ((retain true us a (List.Subset.trans v (extends_pool us)) p).trans
        (retain false us a v p).symm)
    exact ⟨fun e => ne (e.trans empty.symm),empty⟩
  · exact fun ⟨h,e⟩ k => h (k.trans e)

-- connects: Panini.Whole.FordScene | Panini.Whole.DeclRecover | changed | The extra river license changes the entire clause exactly when a surviving reading requires the crossing noun and no supplied name masks it.
theorem changed (us : List Input) (p : Plan) (w : String) :
    read true us p w ≠ read false us p w ↔
      Visible us ∧ ∃ r ∈ read true us p w, noun "avatāra" ∈ entries true r.1 := by
  constructor
  · intro ne
    obtain ⟨pos,empty⟩ := (gap ..).mp ne
    obtain ⟨r,h⟩ := List.exists_mem_of_ne_nil _ pos
    obtain ⟨v,m⟩ := (difference us h).mp (by simp [empty])
    exact ⟨v,r,h,m⟩
  · rintro ⟨v,r,h,m⟩ eq
    exact (difference us h).mpr ⟨v,m⟩ (eq ▸ h)

theorem contrast (us : List Input) (p : Plan) (w : String) :
    DeclQuery.count (machine (supply false us) p) start w <
      DeclQuery.count (machine (supply true us) p) start w ↔
      Visible us ∧ ∃ r ∈ read true us p w, noun "avatāra" ∈ entries true r.1 := by
  rw [DeclQuery.exact,DeclQuery.exact,← changed]
  change (read false us p w).length < (read true us p w).length ↔ _
  constructor
  · intro h eq
    rw [eq] at h
    exact Nat.lt_irrefl _ h
  · intro ne
    obtain ⟨pos,empty⟩ := (gap ..).mp ne
    rw [empty]
    exact List.length_pos_iff.mpr pos

/-! ## Concrete assignments and lexical inputs -/

open Batch Certified

/-- Keep the full vocabulary in the forward derivation and ask separately
for a lexical analysis in the supplied pool at each underlying mention. -/
theorem inverse (b : Bool) (us : List Input) (p : Plan) (t : Tense.Calendar)
    (ht : Tense.Present t) (w : String) (r : Reading) :
    r ∈ read b us p w ↔
      ∃ y : DeclProgram.Input, y.time = t ∧
        DeclProgram.interpretation y r.1 r.2.1 r.2.2.1 r.2.2.2 ∧
        Covers b us (nouns true y.items) ∧
        ∀ order, DeclProgram.Scheduled y order →
          w ∈ DeclProgram.run (book false) p y order := by
  obtain ⟨zs,q,e,m⟩ := r
  rw [member,covered,DeclSpans.read,List.mem_iff_getElem?]
  simp only [← DeclQuery.at_index]
  change ((∃ k, DeclProgram.get (book false) p w k = some (zs,q,e,m)) ∧ _) ↔ _
  rw [DeclProgram.inverse _ _ t ht]
  constructor
  · rintro ⟨⟨y,h,i,f⟩,c⟩
    exact ⟨y,h,i,(DeclLexicon.recover i.2.2.2 true).1 ▸ c,f⟩
  · rintro ⟨y,h,i,c,f⟩
    exact ⟨⟨y,h,i,f⟩,(DeclLexicon.recover i.2.2.2 true).1.symm ▸ c⟩

/-- A change of text support is witnessed by an entire scheduled event
whose other headwords also have sources in the pool. -/
-- connects: Panini.Whole.FordScene | Panini.Whole.DeclProgram | observable | An unmasked lexical difference at a recovered mention is witnessed in the same event under every schedule.
theorem observable (us : List Input) (p : Plan) (t : Tense.Calendar)
    (ht : Tense.Present t) (w : String) :
    read true us p w ≠ read false us p w ↔
      Visible us ∧ ∃ y : DeclProgram.Input, y.time = t ∧
        Covers true us (nouns true y.items) ∧ noun "avatāra" ∈ nouns true y.items ∧
        ∀ order, DeclProgram.Scheduled y order →
          w ∈ DeclProgram.run (book false) p y order := by
  rw [changed]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r,m,h⟩
    obtain ⟨y,j,i,c,f⟩ := (inverse _ _ _ t ht ..).mp m
    exact ⟨y,j,c,(DeclLexicon.recover i.2.2.2 true).1 ▸ h,f⟩
  · rintro ⟨y,_,c,h,f⟩
    obtain ⟨r,m,e,_⟩ := DeclRecover.recover (f _ (List.Perm.refl _))
    rw [e] at c h
    exact ⟨r,(member ..).mpr ⟨m,(covered ..).mpr c⟩,h⟩

/-! ## Two duals, avastāra and avatāra

The river grant alone leaves the first noun unsupported. Together with
the spreading analysis it admits both directions of the event. A name
analysis of avatāra restores both directions under the strict policy.
-/

open FordScene (river conventional other)

private def text := "avastārāvavatārāvatrapaśyataḥ"
private def left (b : Bool) : DeclChunk.Tag :=
  ⟨"avastār",.masc,if b then .agent else .object,.du⟩
private def right (b : Bool) : DeclChunk.Tag :=
  ⟨"vatār",.masc,if b then .object else .agent,.du⟩
private def dual (b : Bool) : Reading := ([left b,right b],.place,.see,.du)

private theorem dual_mem (b : Bool) : dual b ∈ DeclSpans.read .pair text := by
  rw [dual,DeclSpans.read_iff]
  refine ⟨?_, "avastārāvavatārāva", [(left b,"āva"),(right b,"āva")],
    by decide +kernel,by decide +kernel,?_,rfl⟩
  · cases b <;> simp [DeclLexicon.Fits,left,right]
  · refine ⟨?_,?_,"vatārāva",rfl,?_,?_,"",rfl,rfl⟩ <;> cases b <;> decide +kernel

example :
    (∃ r s, r ≠ s ∧ r ∈ read true [river,other] .pair text ∧
      s ∈ read true [river,other] .pair text) ∧
    ∀ p, read true [river,other] p text = DeclSpans.read p text ∧
      read false [river,other] p text = [] ∧ read true [river] p text = [] ∧
      read false [river,other,conventional] p text = DeclSpans.read p text := by
  have h := dual_mem true
  have e := retain true [river,other] h (by decide +kernel)
  refine ⟨?_,fun p => ⟨e p,reject _ _ h ?_ p,reject _ _ h ?_ p,retain _ _ h ?_ p⟩⟩
  · rw [e]
    exact ⟨dual true,dual false,by decide,dual_mem true,dual_mem false⟩
  all_goals decide +kernel

end Panini.Whole.DeclSupply
