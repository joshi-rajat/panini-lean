import Panini.Whole.VowelEdge
import Panini.Whole.ShortGrantCount

/-!
# How many readings survive a single vowel contact?

Count both the distinct complete phone sequences and the retained
histories in VowelEdge. The history records a designation and its action,
or one shortening reason. Distinct rules giving the same designation have
already been combined by WordContact. The count stops before any later
glide loss. The scope and phonological assumptions are those of VowelEdge.

For ik, ShortGrantCount already handles uñ before non-Vedic iti. For
vocative o the open branch, previously pending in WordContact, gives
av before iti, distinct from retained o. For a and ā, guṇa gives ar or
al before short ṛ or ḷ, distinct from the two-vowel hiatus. Independent
nasalization of Vedic āṅ prevents that additional option.

Kāśikā readings as documented in Certified.Opening and Certified.Hiatus.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.127.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.128.htm
-/

namespace Panini.Whole.VowelAlternatives

open VowelEdge (Input History Domain run pass outputs finish)
open WordContact (Next Phrase phone oral join)
open Initial (Vowel)
open TimedIk (actual)
open ShortGrant (Reason)

abbrev grants (i : Input) := ShortGrant.reasons i.word i.next i.conditions

abbrev Un (i : Input) :=
  i.word = .un ∧ i.next.context = .nonVedicIti

abbrev Voc (i : Input) :=
  i.word.analysis.ending = .sambuddhi ∧ i.word.last = .listed .o ∧
    i.next.context = .nonVedicIti

private theorem count_one {α : Type} [DecidableEq α] (x : α) {l : List α}
    (nd : l.Nodup) (m : x ∈ l) : l.count x = 1 := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨fresh,k⟩ := List.nodup_cons.mp nd
    by_cases h : a = x
    · subst a
      rw [List.count_cons_self,List.count_eq_zero_of_not_mem fresh]
    · rw [List.count_cons_of_ne h]
      exact ih k ((List.mem_cons.mp m).resolve_left (Ne.symm h))

private theorem same_size {α : Type} [DecidableEq α] {a b : List α} (ha : a.Nodup) (hb : b.Nodup)
    (eq : ∀ ys, ys ∈ a ↔ ys ∈ b) : a.length = b.length := by
  apply List.Perm.length_eq
  apply List.perm_iff_count.mpr
  intro ys
  by_cases m : ys ∈ a
  · rw [count_one ys ha m,count_one ys hb ((eq ys).mp m)]
  · rw [List.count_eq_zero_of_not_mem m,
      List.count_eq_zero_of_not_mem (mt (eq ys).mpr m)]

private theorem size_of (i : Input) (ps : List Phrase) (h : pass.outputs i = ps)
    (nd : ps.Nodup) : (outputs i).length = ps.length := by
  unfold outputs
  rw [h]
  exact same_size (Unknown.nodup _) nd (fun y => Unknown.mem_unique y ps)

private theorem choices (i : Input) :
    grants i = [] ∨ grants i = [.dissimilar] ∨ grants i = [.liquid] ∨
      grants i = [.dissimilar,.liquid] := by
  unfold grants ShortGrant.reasons
  split
  · cases hd : ShortGrant.grants i.word i.next i.conditions .plain .dissimilar <;>
      cases hl : ShortGrant.grants i.word i.next i.conditions .plain .liquid <;>
        simp [hd,hl]
  · exact .inl rfl

private theorem raw (i : Input) (x : Vowel) (h : phone i.word.last = actual x) :
    pass.outputs i =
      (Pragrhya.outcomes i.word i.next.context).map
        (fun o => finish i x (WordContact.step i.word i.next o)) ++
      (grants i).map (fun _ => ShortGrant.short i.word i.next) := by
  simp only [Whole.Pass.outputs,VowelEdge.pass,run,(IkChain.vowel_iff ..).mpr h,
    WordContact.run,List.map_append,List.map_map,Function.comp_def,grants]

theorem distinct_histories (i : Input) : ((run i).map Prod.fst).Nodup := by
  have ng : (grants i).Nodup := by
    rcases choices i with h|h|h|h <;> rw [h] <;> decide
  unfold run
  split
  · simp
  · simp only [List.map_append,List.map_map,Function.comp_def]
    rw [List.Nodup,List.pairwise_append,List.pairwise_map,List.pairwise_map]
    refine ⟨(WordContact.no_duplicates ..).imp ?_,ng.imp ?_,?_⟩
    · rintro ⟨o,a⟩ ⟨p,b⟩ ne eq
      exact ne (Prod.ext (History.normal.inj eq).1 (History.normal.inj eq).2)
    · exact fun ne e => ne (History.shortened.inj e)
    · intro t ht u hu
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
      simp

/-- A complete count including the two independent shortening grants. -/
theorem history_count (i : Input) (d : Domain i) :
    (run i).length = (if Un i then 3 else if Voc i then 2 else 1) +
      (grants i).length := by
  obtain ⟨x,h⟩ := d
  simp only [run,(IkChain.vowel_iff ..).mpr h,List.length_append,List.length_map,
    WordContact.run,Pragrhya.outcomes_shape,Un,Voc,grants]
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

private theorem single (i : Input) (d : Domain i)
    (u : ¬ Un i) (v : ¬ Voc i) (empty : grants i = []) :
    (outputs i).length = 1 := by
  have h : (pass.outputs i).length = 1 := by
    rw [Whole.Pass.outputs,List.length_map]
    change (run i).length = 1
    rw [history_count i d,if_neg u,if_neg v,empty]
    rfl
  obtain ⟨p,e⟩ := List.length_eq_one_iff.mp h
  exact size_of i [p] e (by simp)

private theorem ec_clear (i : Input) (x : Vowel) (h : phone i.word.last = actual x)
    (e : x ∈ [.e,.o,.ai,.au]) : grants i = [] := by
  apply (VowelShort.ec_excluded _ _ _ x h _).1
  cases x <;> first | decide | contradiction

private theorem pending (i : Input) (x : Vowel) (h : phone i.word.last = actual x)
    (k : IkChain.left? (actual x) = none) (clear : ¬ WordContact.VedicAng i.word i.next) :
    WordContact.step i.word i.next .plain = .pending := by
  rw [WordContact.step,if_neg (mt (WordContact.special_iff ..).mp clear)]
  simp [WordContact.regular,h,IkChain.offer?,k]

theorem vocative_count (i : Input) (v : Voc i) : (outputs i).length = 2 := by
  have no : i.word ≠ .un := by
    intro hu
    have z := v.2.1
    rw [hu] at z
    contradiction
  have h : phone i.word.last = actual .o := by rw [v.2.1]; rfl
  have e : Pragrhya.outcomes i.word i.next.context = [.plain,.marked] := by
    rw [Pragrhya.outcomes_shape,if_neg (fun k => no k.1),if_pos v]
  have hold : WordContact.step i.word i.next .marked = .hold (oral (phone i.word.last)) := by
    have entitled := (WordContact.outcome_iff i.word i.next .marked).mp (by simp [e])
    rw [WordContact.step,if_pos (WordContact.marked_kept _ _ entitled)]
  have release := pending i .o h rfl (by
    rintro ⟨k,_⟩
    rw [k] at h
    contradiction)
  have plain : pass.outputs i =
      [join i.word i.next ((VowelEdge.expand .o i.next.head).map oral),
       join i.word i.next [oral (actual .o),oral i.next.onset]] := by
    rw [raw i .o h,e,ec_clear i .o h (by decide)]
    simp [hold,release,finish,h]
  apply size_of i _ plain
  have width := (PlainEc.lengths .o i.next.head (by decide)).2.1.mpr
    (by rw [(WordContact.before_iti _).mp v.2.2]; simp [PlainEc.Merges,Next.head])
  simp only [List.nodup_cons,List.mem_singleton,ShortGrant.join_eq]
  refine ⟨?_,by simp⟩
  intro eq
  have k := congrArg List.length eq
  simp [VowelEdge.expand,width] at k

private theorem no_iti (i : Input) (x : Vowel) (h : phone i.word.last = actual x)
    (k : IkChain.left? (actual x) = none) : ¬ Un i := by
  intro u
  rw [← h,u.1] at k
  contradiction

private theorem no_voc (i : Input) (x : Vowel) (h : phone i.word.last = actual x)
    (ne : actual x ≠ .p .o) : ¬ Voc i := by
  intro v
  rw [v.2.1] at h
  exact ne h.symm

/-- Only the short-liquid permission is possible here. A successful
shortening implies that the ordinary branch was itself admitted, and
that Vedic āṅ did not preempt it. -/
theorem a_count (i : Input) (x : Vowel) (h : phone i.word.last = actual x)
    (a : x = .a ∨ x = .«ā») (grant : grants i ≠ []) :
    (outputs i).length = 2 := by
  have base : x.base = .a := by rcases a with rfl|rfl <;> rfl
  have outside : IkChain.left? (actual x) = none := by rcases a with rfl|rfl <;> rfl
  have v := no_voc i x h (by rcases a with rfl|rfl <;> decide)
  have u := no_iti i x h outside
  have noD : Reason.dissimilar ∉ grants i := by
    rw [grants,VowelShort.a_iff _ _ _ x h base]
    simp
  have only : grants i = [.liquid] := by
    rcases choices i with e|e|e|e <;> simp_all
  have m : Reason.liquid ∈ grants i := by rw [only]; simp
  obtain ⟨plain,clear,_,right⟩ := (VowelShort.a_iff _ _ _ x h base _).mp m
  have e : Pragrhya.outcomes i.word i.next.context = [.plain] := by
    have z := (WordContact.outcome_iff ..).mpr plain
    rw [Pragrhya.outcomes_shape,if_neg u,if_neg v] at z ⊢
    split at z <;> simp_all
  have release := pending i x h outside clear
  have seq : pass.outputs i =
      [join i.word i.next ((PlainA.table i.next.head).map oral),
       join i.word i.next [oral (.p .a),oral i.next.onset]] := by
    rw [raw i x h,e,only]
    simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,release,finish,
      VowelEdge.expand,if_pos a,PlainA.run_eq x _ a,VowelShort.short_eq _ _ _ x h _ m,base]
  apply size_of i _ seq
  simp only [List.nodup_cons,List.mem_singleton,ShortGrant.join_eq]
  refine ⟨?_,by simp⟩
  rw [Next.onset]
  rcases right with eq|eq <;> rw [eq] <;> decide

private theorem ik_size (i : Input) (x : TimedIk.Left) (h : phone i.word.last = actual x.vowel) :
    (outputs i).length = if Un i then 3 else if grants i = [] then 1 else 2 := by
  rw [← ShortGrant.count _ _ _ x h]
  unfold outputs
  exact same_size (Unknown.nodup _) (ShortGrant.answers_unique _ _ _ x h)
    (fun ys => (Unknown.mem_unique ys _).trans (VowelEdge.ik i x h ys))

private theorem partition (x : Vowel) :
    (∃ l : TimedIk.Left, x = l.vowel) ∨
      (x = .a ∨ x = .«ā») ∨ x ∈ [.e,.o,.ai,.au] := by
  cases x
  all_goals first | right; decide | exact .inl ⟨.i,rfl⟩ | exact .inl ⟨.ii,rfl⟩ |
    exact .inl ⟨.u,rfl⟩ | exact .inl ⟨.uu,rfl⟩ | exact .inl ⟨.vocalicR,rfl⟩ |
    exact .inl ⟨.longR,rfl⟩ | exact .inl ⟨.vocalicL,rfl⟩

-- connects: Panini.Whole.VowelEdge | Panini.Whole.ShortGrantCount | output_count | Finishing pending contacts adds a second realization of vocative o and distinguishes ar and al from hiatus after a or ā.
theorem output_count (i : Input) (d : Domain i) :
    (outputs i).length =
      if Un i then 3 else if Voc i ∨ grants i ≠ [] then 2 else 1 := by
  obtain ⟨x,h⟩ := d
  rcases partition x with ⟨l,rfl⟩ | a | e
  · have v := no_voc i l.vowel h (by cases l <;> decide)
    rw [ik_size i l h]
    by_cases k : grants i = [] <;> simp [k,v]
  · have u := no_iti i x h (by rcases a with rfl|rfl <;> rfl)
    have v := no_voc i x h (by rcases a with rfl|rfl <;> decide)
    by_cases k : grants i = []
    · simpa [u,v,k] using single i ⟨x,h⟩ u v k
    · simpa [u,k] using a_count i x h a k
  · have u := no_iti i x h (by cases x <;> first | rfl | contradiction)
    have k := ec_clear i x h e
    by_cases v : Voc i
    · rw [if_neg u,if_pos (Or.inl v)]
      exact vocative_count i v
    · simpa [u,v,k] using single i ⟨x,h⟩ u v k

/-- Previous alternative *realizations* were possible only at uñ.
Now all other ambiguous junctions still have at most two spellings. -/
theorem three (i : Input) (d : Domain i) :
    (outputs i).length = 3 ↔ 2 ≤ (WordContact.surfaces i.word i.next).length := by
  rw [output_count i d,WordContact.alternatives,← WordContact.before_iti]
  by_cases h : Un i
  · exact iff_of_true (by rw [if_pos h]) h
  · rw [if_neg h]
    exact iff_of_false (by split <;> decide) h

/-- Count explanations even when the corresponding spans coincide. -/
def tally (i : Input) := ((outputs i).length,(run i).length)

def Short (i : Input) (r : Reason) : Prop :=
  ∃ x, phone i.word.last = actual x ∧ WordContact.Entitled i.word i.next .plain ∧
    ¬ WordContact.VedicAng i.word i.next ∧ VowelShort.Ground x i.next i.conditions r

theorem short_iff (i : Input) (d : Domain i) (r : Reason) :
    r ∈ grants i ↔ Short i r := by
  obtain ⟨x,h⟩ := d
  rw [grants,VowelShort.reasons_iff _ _ _ x h]
  have k := (IkChain.vowel_iff ..).mpr h
  simp only [Short,← IkChain.vowel_iff,k,Option.some.injEq,exists_eq_left']

abbrev Free (i : Input) := Sound.s ∉ i.conditions.markers ∧ i.conditions.fixed = false

private theorem un_grants (i : Input) (u : Un i) :
    grants i = if Free i then [.dissimilar] else [] := by
  have vowel : phone i.word.last = actual TimedIk.Left.u.vowel := by rw [u.1]; rfl
  have both (r : Reason) : r ∈ grants i ↔ r = .dissimilar ∧ Free i := by
    rw [grants,ShortGrant.reasons_iff _ _ _ .u vowel]
    have regular : WordContact.Entitled i.word i.next .plain := by
      rw [← WordContact.outcome_iff,u.1,u.2]
      decide
    rw [and_iff_right regular,(WordContact.before_iti _).mp u.2]
    cases r <;> simp [ShortGrant.Ground,Next.head,Free,
      show TimedIk.sameFamily .u .i = false from rfl]
  have noL : Reason.liquid ∉ grants i := by simp [both]
  have yes := both .dissimilar
  split <;> rcases choices i with h|h|h|h <;> simp_all

private theorem voc_grants (i : Input) (v : Voc i) : grants i = [] :=
  ec_clear i .o (by rw [v.2.1]; rfl) (by decide)

/-- The first coordinate counts distinct pronunciations. The second
counts distinct explanations. This specification only refers to the
original analysis and the independent grammatical conditions. -/
def Prediction (i : Input) (p : Nat × Nat) :=
  (¬ Domain i ∧ p = (0,0)) ∨ (Domain i ∧ (
    (Un i ∧ ((Free i ∧ p = (3,4)) ∨ (¬ Free i ∧ p = (3,3)))) ∨
    (Voc i ∧ p = (2,2)) ∨
    (¬ Un i ∧ ¬ Voc i ∧ (
      (Short i .dissimilar ∧ Short i .liquid ∧ p = (2,3)) ∨
      ((Short i .dissimilar ∨ Short i .liquid) ∧
        ¬ (Short i .dissimilar ∧ Short i .liquid) ∧ p = (2,2)) ∨
      (¬ Short i .dissimilar ∧ ¬ Short i .liquid ∧ p = (1,1))))))

private theorem invalid (i : Input) (d : ¬ Domain i) : tally i = (0,0) := by
  have e := mt (pass.productive i).mpr d
  have k : run i = [] := Classical.byContradiction e
  simp [tally,outputs,Whole.Pass.outputs,VowelEdge.pass,k,Unknown.unique]

-- connects: Panini.Whole.VowelShort | Panini.Whole.VowelEdge | tally_iff | Count pronunciation and explanation pairs independently, distinguishing multiple shortening grants from the protected uñ overlap.
theorem tally_iff (i : Input) (p : Nat × Nat) : tally i = p ↔ Prediction i p := by
  rw [eq_comm]
  by_cases d : Domain i
  · simp only [Prediction,d,not_true_eq_false,false_and,false_or,true_and,tally,
      output_count i d,history_count i d,← short_iff i d]
    by_cases u : Un i
    · have v := no_voc i .u (by rw [u.1]; rfl) (by decide)
      rw [un_grants i u]
      simp only [iff_true_intro u,if_true,v]
      by_cases free : Free i
      · simp [iff_true_intro free]
      · simp [free]
    · by_cases v : Voc i
      · rw [voc_grants i v]
        simp [u,iff_true_intro v]
      · rcases choices i with h|h|h|h <;> simp [u,v,h]
  · simp [invalid i d,Prediction,d]

private theorem sizes (i : Input) :
    ((outputs i).length ≤ 3 ∧ (run i).length ≤ 4 ∧
    (outputs i).length ≤ (run i).length ∧ (run i).length ≤ (outputs i).length + 1) ∧
    ((outputs i).length < (run i).length ↔ tally i = (3,4) ∨ tally i = (2,3)) := by
  unfold tally
  have k := (tally_iff i (tally i)).mp rfl
  unfold Prediction tally at k
  rcases k with ⟨_,eq⟩ | ⟨_,⟨_,⟨_,eq⟩|⟨_,eq⟩⟩ | ⟨_,eq⟩ |
    ⟨_,_,⟨_,_,eq⟩|⟨_,_,eq⟩|⟨_,_,eq⟩⟩⟩ <;>
    obtain ⟨a,b⟩ := Prod.mk.inj eq <;> rw [a,b] <;> decide

theorem bounds (i : Input) :
    (outputs i).length ≤ 3 ∧ (run i).length ≤ 4 ∧
    (outputs i).length ≤ (run i).length ∧ (run i).length ≤ (outputs i).length + 1 :=
  (sizes i).1

def explanations (i : Input) (ys : Phrase) : List History :=
  ((run i).filter fun p => p.2 == ys).map Prod.fst

theorem explanations_iff (i : Input) (ys : Phrase) (t : History) :
    t ∈ explanations i ys ↔ VowelEdge.Allows i t ys := by
  simp [explanations,List.mem_map,← VowelEdge.exact]

theorem distinct (i : Input) (ys : Phrase) : (explanations i ys).Nodup :=
  (List.filter_sublist.map Prod.fst).nodup (distinct_histories i)

/-- Count at most one discarded occurrence. Two different repeated
phrases would each require a discard. -/
private theorem duplicates {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α] (l : List α) :
    (Unknown.unique l).length ≤ l.length ∧
    (∀ y, l.count y + (Unknown.unique l).length ≤ l.length + 1) ∧
    (∀ y z, y ≠ z → l.count y + l.count z + (Unknown.unique l).length ≤ l.length + 2) := by
  induction l with
  | nil => simp [Unknown.unique]
  | cons x l ih =>
    obtain ⟨m,k,b⟩ := ih
    rw [Unknown.unique,List.length_cons]
    split
    · refine ⟨by omega,?_,?_⟩
      · intro y
        specialize k y
        rw [List.count_cons]
        split <;> omega
      · intro y z ne
        specialize b y z ne
        rw [List.count_cons,List.count_cons]
        split <;> split <;> simp_all only [beq_iff_eq] <;> first | omega | grind
    · next fresh =>
      rw [List.length_cons]
      refine ⟨by omega,?_,?_⟩
      · intro y
        by_cases e : x = y
        · subst y
          rw [List.count_cons_self,List.count_eq_zero_of_not_mem fresh]
          omega
        · rw [List.count_cons_of_ne e]
          specialize k y
          omega
      · intro y z ne
        by_cases e : x = y
        · subst y
          rw [List.count_cons_self,List.count_eq_zero_of_not_mem fresh,
            List.count_cons_of_ne ne]
          specialize k z
          omega
        · rw [List.count_cons_of_ne e]
          by_cases f : x = z
          · subst z
            rw [List.count_cons_self,List.count_eq_zero_of_not_mem fresh]
            specialize k y
            omega
          · rw [List.count_cons_of_ne f]
            specialize b y z ne
            omega

private theorem count_eq (i : Input) (ys : Phrase) :
    (explanations i ys).length = (pass.outputs i).count ys := by
  simp [explanations,Whole.Pass.outputs,VowelEdge.pass,List.count_eq_countP,
    List.countP_map,← List.countP_eq_length_filter,Function.comp_def]

theorem per_phrase (i : Input) (ys : Phrase) : (explanations i ys).length ≤ 2 := by
  have h := (duplicates (pass.outputs i)).2.1 ys
  change _ + (outputs i).length ≤ (pass.outputs i).length + 1 at h
  have e : (pass.outputs i).length = (run i).length := List.length_map _
  rw [count_eq]
  have k := (bounds i).2.2.2
  omega

def Shared (i : Input) :=
  (Un i ∧ Free i) ∨
  (¬ Un i ∧ ¬ Voc i ∧ Short i .dissimilar ∧ Short i .liquid)

private theorem extra (i : Input) :
    (outputs i).length < (run i).length ↔ Domain i ∧ Shared i := by
  rw [(sizes i).2,tally_iff,tally_iff]
  simp [Prediction,Shared,and_or_left]

private theorem shared_two (i : Input) (d : Domain i) (s : Shared i) :
    (explanations i (ShortGrant.short i.word i.next)).length = 2 := by
  have reason (r : Reason) (k : r ∈ grants i) :
      History.shortened r ∈ explanations i (ShortGrant.short i.word i.next) := by
    obtain ⟨x,v⟩ := d
    rw [explanations_iff,← VowelEdge.exact,run,(IkChain.vowel_iff ..).mpr v,List.mem_append]
    exact .inr (List.mem_map.mpr ⟨r,k,rfl⟩)
  have two : ∃ a ∈ explanations i (ShortGrant.short i.word i.next),
      ∃ b ∈ explanations i (ShortGrant.short i.word i.next), a ≠ b := by
    rcases s with ⟨u,f⟩ | ⟨_,_,k,m⟩
    · have reg : Reason.dissimilar ∈ grants i := by rw [un_grants i u,if_pos f]; simp
      refine ⟨_,reason _ reg,.normal .marked (.hold (oral (.p .u))),?_,by decide⟩
      rw [explanations_iff,VowelEdge.Allows]
      refine ⟨.u,by rw [u.1]; rfl,?_⟩
      simp only [VowelEdge.Spells,u.1,(WordContact.before_iti _).mp u.2]
      exact ⟨(WordContact.outcome_iff ..).mp (by decide),rfl,rfl⟩
    · exact ⟨_,reason _ ((short_iff i d _).mpr k),_,
        reason _ ((short_iff i d _).mpr m),by decide⟩
  have lim := per_phrase i (ShortGrant.short i.word i.next)
  generalize explanations i (ShortGrant.short i.word i.next) = ts at *
  cases ts with
  | nil => simp at two
  | cons a ts => cases ts with
    | nil => simp at two
    | cons => rw [List.length_cons,List.length_cons] at lim ⊢; omega

/-- Even when two different histories survive for one pronunciation,
no second pronunciation can also be ambiguous. Identify the precise
sequence and explain both sources of this coincidence. -/
-- connects: Panini.Whole.VowelEdge | Panini.Whole.VowelShort | twice_iff | The only repeated pronunciation is the short hiatus, from uñ plus the ordinary permission or from both shortening grounds.
theorem twice_iff (i : Input) (ys : Phrase) :
    (explanations i ys).length = 2 ↔
      Domain i ∧ Shared i ∧ ys = ShortGrant.short i.word i.next := by
  constructor
  · intro two
    have k := (duplicates (pass.outputs i)).2.1 ys
    have e : (pass.outputs i).length = (run i).length := List.length_map _
    change _ + (outputs i).length ≤ (pass.outputs i).length + 1 at k
    rw [← count_eq,two,e] at k
    obtain ⟨d,s⟩ := (extra i).mp (by omega)
    refine ⟨d,s,Classical.byContradiction fun ne => ?_⟩
    have b := (duplicates (pass.outputs i)).2.2 _ _ ne
    change _ + _ + (outputs i).length ≤ (pass.outputs i).length + 2 at b
    rw [← count_eq,← count_eq,two,shared_two i d s,e] at b
    have lim := (bounds i).2.2.2
    omega
  · rintro ⟨d,s,rfl⟩
    exact shared_two i d s

/-! Witness all the cardinalities. The vāyo iti example documented in Whole.ProtectedO and the uñ example vary
the status of iti without changing a phone of the following word.
The short-liquid test also compares a real hold of āṅ against the
ordinary contraction and shortened alternative. -/

private def call (vedic : Bool) : Input :=
  ⟨.word [.listed .v,.longA,.listed .y] (.listed .o) {ending := .sambuddhi},
    .iti vedic,{}⟩

private def particle : Input := ⟨.un,.iti false,{}⟩

private def liquid : Input := ⟨.word [] .longI {},.other .«ṛ» [] false,{}⟩

private def ang (vedic : Bool) : Input :=
  ⟨.ang,.other .«ṛ» [.p .«ṣ»,.p .i] vedic,{}⟩

theorem controls :
    tally ⟨.word [] (.listed .k) {},.iti false,{}⟩ = (0,0) ∧
    tally (call false) = (2,2) ∧ tally (call true) = (1,1) ∧
    tally (ang false) = (2,2) ∧ tally (ang true) = (1,1) ∧
    tally {ang false with next := .other .«ṝ» [] false} = (1,1) ∧
    tally {ang false with conditions := {fixed := true}} = (2,2) := by decide +kernel

theorem witnesses :
    tally particle = (3,4) ∧
    tally {particle with conditions := {markers := [.s]}} = (3,3) ∧
    tally liquid = (2,3) ∧
    tally {liquid with conditions := {fixed := true}} = (2,2) ∧
    explanations liquid (ShortGrant.short liquid.word liquid.next) =
      [.shortened .dissimilar,.shortened .liquid] ∧
    explanations particle (oral (.p .u) :: WordContact.iti) =
      [.normal .marked (.hold (oral (.p .u))),.shortened .dissimilar] := by decide +kernel

end Panini.Whole.VowelAlternatives
