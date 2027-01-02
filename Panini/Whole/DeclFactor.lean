import Panini.Whole.DeclInfer

/-!
# Counting linked reports without building all pairs

A report keeps the interval of admissible episode counts intact.
Compute the candidates for the traveler once, independently of the
first mention of the third clause. Each admissible reading of that
clause removes at most one traveler. The product formula and direct
lookup refer to reports, not the number of histories they describe.
-/

namespace Panini.Whole.DeclFactor
open Grammar Certified
open Personal (Party)
open DeclInfer (Input fill)
open DeclStory (Reading)
open DeclRoster (Context)

abbrev Row := Party × Reading
abbrev Result := Party × TripFord.Report × Reading

variable (q : Input) (b : Bool)

/-- Only the count field of this argument enters the common time check.
The caller need not invent an unused identity for the patient. -/
def base := fill q ⟨0,1⟩

def group (u : Nat) : TripFord.Report :=
  ⟨TripFord.item (base q),u,TripFord.counts (base q)⟩

def travelers :=
  let g := base q
  let i := TripFord.item g
  if TripFord.current g && TripFord.naming g b i && TripFord.counts g != .empty then
    (Unknown.unique (q.records.map fun r => r.2.1)).filter fun u =>
      !(Gomati.words (TripFord.claim g i u)).isEmpty
  else []

theorem distinct : (travelers q b).Nodup := by
  unfold travelers
  dsimp only
  split
  · exact (Unknown.nodup _).filter _
  · exact List.nodup_nil

theorem earlier (p : Party) :
    TripFord.read (fill q p) b =
      if p.count = 1 then ((travelers q b).erase p.id).map (group q) else [] := by
  rw [(distinct q b).erase_eq_filter]
  by_cases h : p.count = 1
  · rw [if_pos h]
    have e : TripFord.current (fill q p) = TripFord.current (base q) := by
      simp [TripFord.current,fill,base,h]
    unfold TripFord.read travelers
    dsimp only
    rw [e]
    change (if TripFord.current (base q) && TripFord.naming (base q) b (TripFord.item (base q)) &&
      TripFord.counts (base q) != .empty then _ else _) = _
    split
    · rw [List.filter_filter]
      apply congrArg (List.map (group q))
      apply List.filter_congr
      intro i _
      rfl
    · rfl
  · simp [TripFord.read,TripFord.current,fill,h]

def keep (y : DeclLine.Item) (ys : List DeclLine.Item) :=
  let g := fill q y.focus
  (y.focus.count == 1) && DeclStory.same g (y :: ys) && DeclStory.licensed g b (y :: ys)

def row (z : Reading) : Option Row :=
  match z.2 with
  | [] => none
  | y :: ys => if keep q b y ys then some (y.focus,z) else none

def rows (r : Context) (w : String) := (DeclStory.ranked r w).filterMap (row q b)

def combine (z : Row) (u : Nat) : Result := (z.1,group q u,z.2)

def choices (ids : List Nat) (z : Row) := (ids.erase z.1.id).map (combine q z)

theorem single (z : Reading) :
    ((DeclInfer.attach q b z).map fun t => (t.1,t.2,z)) =
      (row q b z).toList.flatMap (choices q (travelers q b)) := by
  obtain ⟨a,_|⟨y,ys⟩⟩ := z
  · rfl
  by_cases h : y.focus.count = 1
  · simp only [DeclInfer.attach,row,keep,h,beq_self_eq_true,Bool.true_and,earlier,if_true]
    split
    · simp [choices,combine,List.map_map,Function.comp_def]
    · rfl
  · simp [DeclInfer.attach,row,keep,earlier,h]

theorem factor (r : Context) (w : String) :
    DeclInfer.read q b r w = (rows q b r w).flatMap (choices q (travelers q b)) := by
  unfold DeclInfer.read rows
  generalize DeclStory.ranked r w = xs
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.flatMap_cons,single,ih,List.filterMap_cons]
    cases row q b z <;> simp

def count (r : Context) (w : String) :=
  let ids := travelers q b
  let v := rows q b r w
  v.length * ids.length - v.countP (fun z => ids.contains z.1.id)

/-- Each row loses exactly one result if the patient is also among
the candidate observers. Repeated patient IDs in different rows count
separately because the rest of the analysis can differ. -/
theorem product (ids : List Nat) (zs : List Row) :
    (zs.flatMap (choices q ids)).length + zs.countP (fun z => ids.contains z.1.id) =
      zs.length * ids.length := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
    rw [List.flatMap_cons,List.length_append,List.countP_cons,List.length_cons,Nat.succ_mul]
    unfold choices at *
    simp only [List.length_map,List.length_erase,List.contains_iff_mem]
    by_cases m : z.1.id ∈ ids
    · have h := List.length_pos_of_mem m
      simp only [if_pos m]
      omega
    · simp only [if_neg m]
      omega

theorem length (r : Context) (w : String) :
    count q b r w = (DeclInfer.read q b r w).length := by
  rw [factor,count,← product q]
  exact Nat.add_sub_cancel ..

def block (ids : List Nat) (z : Row) : Nat × (Nat → Option Result) :=
  (if z.1.id ∈ ids then ids.length - 1 else ids.length,
   fun j => (ids.erase z.1.id)[j]?.map (combine q z))

def get (r : Context) (w : String) (k : Nat) :=
  DeclChartCount.seek (block q (travelers q b)) (rows q b r w) k

theorem at_index (r : Context) (w : String) (k : Nat) :
    get q b r w k = (DeclInfer.read q b r w)[k]? := by
  rw [factor,get]
  apply DeclChartCount.seek_eq
  · intro z _
    simp only [block,choices,List.length_map,List.length_erase]
  · intro z _ j
    simp only [block,choices,List.getElem?_map]

theorem outside (r : Context) (w : String) (k : Nat) :
    get q b r w k = none ↔ count q b r w ≤ k := by
  rw [at_index,length,List.getElem?_eq_none_iff]

-- connects: Panini.Whole.DeclChartCount | Panini.Whole.DeclInfer | exact | The selected report retains the episode range, inferred sighting patient and all mentions in order.
theorem exact (r : Context) (w : String) (p : Party) (i : Gomati.Item) (u n a : Nat)
    (xs : List DeclLine.Item) :
    (∃ k rg, get q b r w k = some (p,⟨i,u,rg⟩,(a,xs)) ∧ rg.contains n = true) ↔
      DeclStory.History (fill q p) b r w i u n a xs := by
  rw [← DeclInfer.exact]
  constructor
  · rintro ⟨k,rg,h,t⟩
    rw [at_index] at h
    exact ⟨rg,List.mem_of_getElem? h,t⟩
  · rintro ⟨rg,h,t⟩
    obtain ⟨k,m⟩ := List.mem_iff_getElem?.mp h
    exact ⟨k,rg,(at_index ..).trans m,t⟩

end Panini.Whole.DeclFactor
