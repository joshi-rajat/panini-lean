import Panini.Whole.DeclVowel

/-!
# A vowel-final inflection before an arbitrary continuation starting in a

Take the nine post-attachment suffix spellings of DeclVowel, the same
dual flag and the same ordinary shortening conditions. Supply the short
a of the next word and an arbitrary sequence of ordinary phones after
it. This permits a second noun with its own ending and continuation.
Only this one contact is evaluated. No new edits inside the remainder,
subsequent glide loss, consonant operations or accent are applied.

For a fixed ordinary following analysis, designation reads the context
tag. Protection, the Vedic āṅ test, the regular proposal, the two
shortening checks and the residual a or ec replacement use the register
and onset, never the following tail. Both the normal and shortened paths
append that tail only at WordContact.join. The proof retains the exact
order of histories even when two histories have the same output.
It does not cover changing the analysis to the special following iti.

See VowelEdge and DeclVowel for the scope and readings of 1.1.11 and
6.1.77, 78, 101, 109, 125, 127. The earlier result with atra determines
the table here by cancellation after proving independence of the tail.
-/

namespace Panini.Whole.DeclOpenVowel
open Batch
open VowelDual (Body text)
open VowelEdge (History Allows)
open WordContact (Phrase oral)
open VowelWritten (render)
open DeclVowel (Suffix parse parse_iff left left_text)

def input (xs : Body) (d loc : Bool) (p : Suffix) (t : B126.Form) : VowelEdge.Input :=
  ⟨left xs d loc p,.other .a t false,{}⟩

def run (d : Bool) (s : String) (t : B126.Form) : List String :=
  (parse s).toList.flatMap fun p =>
    (VowelEdge.run (input [] d false p t)).map fun r => render r.2

/-- Independent written predictions through the initial a, including
cases where that vowel ceases to be a separate position. -/
def core (d : Bool) (s : String) : List String :=
  if s = "au" then ["āva"]
  else if s = "e" then [if d then "ea" else "e"]
  else if s = "āni" then ["ānya","ānia"]
  else if s = "āṇi" then ["āṇya","āṇia"]
  else if s = "ena" then ["enā"]
  else if s = "eṇa" then ["eṇā"]
  else if s = "āya" then ["āyā"]
  else if s = "asya" then ["asyā"]
  else if s = "eṣu" then ["eṣva","eṣua"]
  else []

section Tail
variable (w : Pragrhya.Form) (z : Initial.Vowel) (v : Bool) (c : ShortGrant.Conditions)
variable (t u : B126.Form)

/-- All decisions before realization are independent of the tail,
including when the second word is a Vedic ordinary word. -/
theorem choices :
    WordContact.run w (.other z t v) = WordContact.run w (.other z u v) ∧
    ShortGrant.reasons w (.other z t v) c = ShortGrant.reasons w (.other z u v) c := by
  have step : WordContact.step w (.other z t v) = WordContact.step w (.other z u v) := by
    funext o
    cases o <;> rfl
  have h : WordContact.run w (.other z t v) = WordContact.run w (.other z u v) := by
    rw [WordContact.run,WordContact.run,step]
    rfl
  have g : ShortGrant.grants w (.other z t v) c .plain =
      ShortGrant.grants w (.other z u v) c .plain := by
    funext r
    cases r <;> rfl
  exact ⟨h,by rw [ShortGrant.reasons,ShortGrant.reasons,h,g]⟩

/-- Extending the following tail preserves the histories in order and
appends exactly the new oral phones to each result. -/
theorem extend :
    VowelEdge.run ⟨w,.other z (t ++ u) v,c⟩ =
      (VowelEdge.run ⟨w,.other z t v,c⟩).map fun r => (r.1,r.2 ++ u.map oral) := by
  obtain ⟨a,b⟩ := choices w z v c (t ++ u) t
  have norm (x : Initial.Vowel) (k : WordContact.Action) :
      VowelEdge.finish ⟨w,.other z (t ++ u) v,c⟩ x k =
        VowelEdge.finish ⟨w,.other z t v,c⟩ x k ++ u.map oral := by
    cases k <;> simp [VowelEdge.finish,WordContact.join,WordContact.Next.tail,
      WordContact.Next.onset,WordContact.Next.head]
  have sh : ShortGrant.short w (.other z (t ++ u) v) =
      ShortGrant.short w (.other z t v) ++ u.map oral := by
    simp [ShortGrant.short,WordContact.join,WordContact.Next.tail,
      WordContact.Next.onset,WordContact.Next.head]
  unfold VowelEdge.run
  cases IkChain.vowel? (WordContact.phone w.last) <;>
    simp only [a,b,sh,norm,List.map_append,List.map_map,Function.comp_def,List.map_nil]

theorem allowed (h : History) (ys : Phrase) :
    Allows ⟨w,.other z (t ++ u) v,c⟩ h ys ↔ ∃ zs,
      Allows ⟨w,.other z t v,c⟩ h zs ∧ zs ++ u.map oral = ys := by
  simp only [← VowelEdge.exact,extend,List.mem_map,Prod.exists,Prod.mk.injEq]
  exact ⟨fun ⟨_,zs,m,rfl,e⟩ => ⟨zs,m,e⟩,fun ⟨zs,m,e⟩ => ⟨_,zs,m,rfl,e⟩⟩

end Tail

theorem spelled (t : B126.Form) : render (t.map oral) = Ru.spell t := by
  have e : t.map oral = VowelTail.encode (t.map VowelTail.unphone) := by
    simp [VowelTail.encode,List.map_map,Function.comp_def,VowelTail.phone_unphone]
  rw [e,VowelWritten.encode]
  simp [text,Ru.spell,List.map_map,Function.comp_def,VowelTail.phone_unphone]

theorem append (d : Bool) (s : String) (t u : B126.Form) :
    run d s (t ++ u) = (run d s t).map (· ++ Ru.spell u) := by
  simp only [run,input,extend,List.map_flatMap,List.map_map,Function.comp_def,
    VowelWritten.append,spelled]

theorem table (d : Bool) (s : String) (q : DrinkGrade.Cue) :
    DeclVowel.table d s q = (core d s).map (· ++ DrinkGrade.tail q) := by
  unfold DeclVowel.table core
  repeat' first | rfl | split

private theorem cancel (r : String) (xs ys : List String) :
    xs.map (· ++ r) = ys.map (· ++ r) ↔ xs = ys := by
  apply List.map_inj_right
  intro x y h
  have e := congrArg String.data h
  simp only [String.data_append] at e
  exact String.ext (List.append_cancel_right e)

theorem exact (d : Bool) (s : String) (t : B126.Form) :
    run d s t = (core d s).map (· ++ Ru.spell t) := by
  have factor (u : B126.Form) : run d s u = (run d s []).map (· ++ Ru.spell u) :=
    append d s [] u
  have h : run d s (DrinkGrade.rest .place) = (core d s).map (· ++ DrinkGrade.tail .place) :=
    (DeclVowel.exact d s .place).trans (table d s .place)
  rw [factor,(DrinkGrade.source .place).2.1,cancel] at h
  rw [factor,h]


private theorem factor (xs : Body) (d loc : Bool) (p : Suffix) (t : B126.Form)
    (h : History) (ys : Phrase) :
    Allows (input xs d loc p t) h ys ↔ ∃ zs,
      Allows (input xs d loc p []) h zs ∧ zs ++ t.map oral = ys :=
  allowed (left xs d loc p) .a false {} [] t h ys

/-- Remove the common right remainder from the earlier theorem
about restoring a stem before atra. Cancellation here is on phones. -/
private theorem bare (xs : Body) (d loc : Bool) (p : Suffix) (h : History) (ys : Phrase) :
    Allows (input xs d loc p []) h ys ↔
      ∃ zs, Allows (input [] d false p []) h zs ∧ VowelTail.encode xs ++ zs = ys := by
  let t := DrinkGrade.rest .place
  have eq : Allows (input xs d loc p t) h (ys ++ t.map oral) ↔
      ∃ zs, Allows (input [] d false p t) h zs ∧
        VowelTail.encode xs ++ zs = ys ++ t.map oral :=
    DeclVowel.context xs d loc p .place h _
  constructor
  · intro m
    obtain ⟨zs,k,e⟩ := eq.mp ((factor ..).mpr ⟨ys,m,rfl⟩)
    obtain ⟨u,j,rfl⟩ := (factor ..).mp k
    rw [← List.append_assoc] at e
    exact ⟨u,j,List.append_cancel_right e⟩
  · rintro ⟨u,j,rfl⟩
    have k := eq.mpr ⟨u ++ t.map oral,(factor ..).mpr ⟨u,j,rfl⟩,(List.append_assoc ..).symm⟩
    obtain ⟨zs,m,e⟩ := (factor ..).mp k
    obtain rfl := List.append_cancel_right e
    exact m

/-- Restoring the nominal body commutes with appending an arbitrary
remainder. The locative-sense flag is immaterial on these nine finals. -/
theorem context (xs : Body) (d loc : Bool) (p : Suffix) (t : B126.Form)
    (h : History) (ys : Phrase) :
    Allows (input xs d loc p t) h ys ↔
      ∃ zs, Allows (input [] d false p t) h zs ∧ VowelTail.encode xs ++ zs = ys := by
  rw [factor]
  constructor
  · rintro ⟨zs,m,rfl⟩
    obtain ⟨u,k,rfl⟩ := (bare ..).mp m
    exact ⟨u ++ t.map oral,(factor ..).mpr ⟨u,k,rfl⟩,(List.append_assoc ..).symm⟩
  · rintro ⟨zs,m,rfl⟩
    obtain ⟨u,k,rfl⟩ := (factor ..).mp m
    exact ⟨_,(bare ..).mpr ⟨u,k,rfl⟩,List.append_assoc ..⟩

-- connects: Panini.Whole.DeclVowel | Panini.Whole.VowelEdge | sound_complete | The full left word and an arbitrary short-a continuation license exactly the restored spellings.
theorem sound_complete (xs : Body) (d loc : Bool) (s : String) (t : B126.Form) (w : String) :
    w ∈ run d s t ↔ ∃ p h ys, s = Suffix.code p ∧
      text (left xs d loc p).sounds = text xs ++ s ∧
      Allows (input xs d loc p t) h ys ∧ render ys = text xs ++ w := by
  simp only [run,List.mem_flatMap,Option.mem_toList,Option.mem_def,parse_iff,
    List.mem_map,Prod.exists,VowelEdge.exact]
  constructor
  · rintro ⟨p,rfl,h,zs,e,rfl⟩
    refine ⟨p,h,_,rfl,left_text ..,(context ..).mpr ⟨zs,e,rfl⟩,?_⟩
    rw [VowelWritten.append,VowelWritten.encode]
  · rintro ⟨p,h,ys,rfl,_,e,k⟩
    obtain ⟨zs,m,rfl⟩ := (context ..).mp e
    rw [VowelWritten.append,VowelWritten.encode] at k
    have j := congrArg String.data k
    simp only [String.data_append] at j
    exact ⟨p,rfl,h,zs,m,String.ext (List.append_cancel_left j)⟩

/-- Supply aśvamatra as a block. Its internal contact is already resolved. -/
private def rest : B126.Form :=
  [.p .«ś»,.p .v,.p .a,.p .m,.p .a,.p .t,.p .r,.p .a]

theorem examples :
    run true "e" rest = ["eaśvamatra"] ∧
    run false "e" rest = ["eśvamatra"] ∧
    run true "au" rest = ["āvaśvamatra"] ∧
    run false "āni" rest = ["ānyaśvamatra","āniaśvamatra"] ∧
    run false "ena" rest = ["enāśvamatra"] ∧
    run false "eṣu" [] = ["eṣva","eṣua"] ∧
    run false "eṇa" [.p .dh,.p .u,.p .n,.aa] = ["eṇādhunā"] := by decide +kernel

theorem controls :
    run false "am" rest = [] ∧ run true "ābhyām" rest = [] ∧
    "eśvamatra" ∉ run true "e" rest ∧ "eaśvamatra" ∉ run false "e" rest ∧
    "ānyaśva" ∉ run false "āni" rest ∧ "enaśvamatra" ∉ run false "ena" rest := by
  decide +kernel

end Panini.Whole.DeclOpenVowel
