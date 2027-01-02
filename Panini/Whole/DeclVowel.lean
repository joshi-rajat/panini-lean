import Panini.Whole.VowelAdverb
import Panini.Whole.VowelWritten

/-!
# Vowel-final portions of the short-a paradigm before atra and adhunā

Start after attachment and any internal n-to-ṇ change. The input is the
visible part following the stem body. Its spelling and the dual flag are
supplied by the inflectional stage. This pass does not license a pairing
of those two inputs. It only checks the subsequent word contact. The
following word is the ordinary short-a-initial word of VowelAdverb.
The result omits the stem body and includes the full joined adverb.

Use the ordinary conditions of VowelEdge. Dual e retains hiatus under
1.1.11 and 6.1.125, while other e takes pūrvarūpa under 6.1.109.
Neither dual au nor short i or u receives this protection. The latter
two allow Śākalya's alternative beside the glide. See Certified.Opening,
Certified.Hiatus, PlainA, PlainEc and VowelShort for the readings of
6.1.77, 78, 101, 109, 125 and 127. Stop before subsequent y or v loss,
consonant changes and accent. Spelling uses precomposed IAST without
spaces or avagraha.

The contextual theorem allows any preceding phones and either value
of locative force. No final in this partition is long ī or ū, so the
extra designation under 1.1.19 cannot intervene here.
-/

namespace Panini.Whole.DeclVowel

open DrinkGrade (Cue)
open VowelDual (Body text)
open VowelEdge (History Allows)
open WordContact (Phrase Next)
open VowelWritten (render)
open Pragrhya (Form)

inductive Suffix where
  | au | e | ani | retroAni | ena | retroEna | aya | asya | esu
  deriving DecidableEq

def Suffix.code : Suffix → String
  | .au => "au"
  | .e => "e"
  | .ani => "āni"
  | .retroAni => "āṇi"
  | .ena => "ena"
  | .retroEna => "eṇa"
  | .aya => "āya"
  | .asya => "asya"
  | .esu => "eṣu"

def Suffix.front : Suffix → Body
  | .au | .e => []
  | .ani => [.longA,.listed .n]
  | .retroAni => [.longA,.listed .«ṇ»]
  | .ena => [.listed .e,.listed .n]
  | .retroEna => [.listed .e,.listed .«ṇ»]
  | .aya => [.longA,.listed .y]
  | .asya => [.listed .a,.listed .s,.listed .y]
  | .esu => [.listed .e,.listed .«ṣ»]

def Suffix.vowel : Suffix → Initial.Vowel
  | .au => .au
  | .e => .e
  | .ani | .retroAni => .i
  | .ena | .retroEna | .aya | .asya => .a
  | .esu => .u

def parse (s : String) : Option Suffix :=
  [Suffix.au,.e,.ani,.retroAni,.ena,.retroEna,.aya,.asya,.esu].find? (·.code == s)

theorem parse_iff (s : String) (p : Suffix) : parse s = some p ↔ s = p.code := by
  constructor
  · intro h
    unfold parse at h
    have e := List.find?_some h
    exact (beq_iff_eq.mp e).symm
  · rintro rfl
    cases p <;> rfl

def left (xs : Body) (d loc : Bool) (p : Suffix) : Form :=
  .word (xs ++ p.front) (.listed p.vowel.base)
    {ending := if d then .nominalDual else .other, locativeSense := loc}

theorem left_text (xs : Body) (d loc : Bool) (p : Suffix) :
    text (left xs d loc p).sounds = text xs ++ p.code := by
  simp only [left,Form.sounds,Form.initial,Form.last,List.append_assoc,
    text,List.map_append,Grammar.Phonemes.spell_append]
  cases p <;> rfl

def input (xs : Body) (d loc : Bool) (p : Suffix) (q : Cue) : VowelEdge.Input :=
  ⟨left xs d loc p,VowelAdverb.next q,{}⟩

def run (d : Bool) (s : String) (q : Cue) : List String :=
  (parse s).toList.flatMap fun p =>
    (VowelEdge.run (input [] d false p q)).map fun r => render r.2

/-- Independent IAST predictions, in normal then optional order. -/
def table (d : Bool) (s : String) (q : Cue) : List String :=
  let r := DrinkGrade.tail q
  if s = "au" then ["āva" ++ r]
  else if s = "e" then [if d then "ea" ++ r else "e" ++ r]
  else if s = "āni" then ["ānya" ++ r,"ānia" ++ r]
  else if s = "āṇi" then ["āṇya" ++ r,"āṇia" ++ r]
  else if s = "ena" then ["enā" ++ r]
  else if s = "eṇa" then ["eṇā" ++ r]
  else if s = "āya" then ["āyā" ++ r]
  else if s = "asya" then ["asyā" ++ r]
  else if s = "eṣu" then ["eṣva" ++ r,"eṣua" ++ r]
  else []

private theorem vowel (d : Bool) (p : Suffix) :
    WordContact.phone (left [] d false p).last = TimedIk.actual p.vowel := by
  cases p <;> rfl

def optional (p : Suffix) : Bool := p.vowel == .i || p.vowel == .u

private theorem reasons (d : Bool) (p : Suffix) (q : Cue)
    (e : WordContact.Entitled (left [] d false p) (VowelAdverb.next q) .plain) :
    ShortGrant.reasons (left [] d false p) (VowelAdverb.next q) {} =
      if optional p then [.dissimilar] else [] := by
  have ordinary : ¬ WordContact.VedicAng (left [] d false p) (VowelAdverb.next q) := by
    simp [WordContact.VedicAng,left]
  have grant (r : ShortGrant.Reason) :
      ShortGrant.grants (left [] d false p) (VowelAdverb.next q) {} .plain r =
        (r == .dissimilar && optional p) := by
    apply Bool.eq_iff_iff.mpr
    rw [VowelShort.grants_iff _ _ _ p.vowel (vowel ..),and_iff_right ordinary]
    cases r <;> cases p <;> simp [VowelShort.Ground,VowelAdverb.next,
      WordContact.Next.head,Suffix.vowel,optional] <;> decide
  rw [ShortGrant.reasons,if_pos ((ShortGrant.enabled ..).mpr e)]
  simp [List.filter_cons,grant]

/-- Order and multiplicity follow the designation and the two distinct
shortening tests. Only dissimilarity can add a second history here. -/
private def resolved (d : Bool) (p : Suffix) (q : Cue) : List (History × Phrase) :=
  let i := input [] d false p q
  if d && p == .e then
    [(.normal .marked (.hold (WordContact.oral (.p .e))),
      VowelDual.held [] (.listed .e) i.next)]
  else
    let a := WordContact.regular i.word i.next
    (.normal .plain a,VowelEdge.finish i p.vowel a) ::
      if optional p then [(.shortened .dissimilar,ShortGrant.short i.word i.next)] else []

private theorem resolve (d : Bool) (p : Suffix) (q : Cue) :
    VowelEdge.run (input [] d false p q) = resolved d p q := by
  by_cases keep : (d && p == .e) = true
  · obtain ⟨rfl,rfl⟩ := (show d = true ∧ p = .e by simpa using keep)
    exact VowelDual.keep [] (.listed .e) (VowelAdverb.next q) {} (.inr (.inr rfl))
  let w := left [] d false p
  let n := VowelAdverb.next q
  have m : Pragrhya.outcomes w n.context = [.plain] := by
    cases d <;> cases p <;> first | rfl | contradiction
  have e := (WordContact.outcome_iff w n .plain).mp (by rw [m]; exact List.mem_cons_self)
  have norm : WordContact.step w n .plain = WordContact.regular w n :=
    (WordContact.step_iff w n _ .plain e).mpr
      (.inr ⟨by simp [WordContact.VedicAng,w,left],(WordContact.regular_iff ..).mp rfl⟩)
  have one : WordContact.run w n = [(.plain,WordContact.regular w n)] := by
    rw [WordContact.run,m,List.map_singleton,norm]
  dsimp only [w,n] at one
  have v := (IkChain.vowel_iff ..).mpr (vowel d p)
  unfold resolved
  simp only [VowelEdge.run,input,v,one,reasons d p q e,if_neg keep]
  cases ho : optional p <;> rfl

theorem exact (d : Bool) (s : String) (q : Cue) : run d s q = table d s q := by
  by_cases ex : ∃ p : Suffix, s = p.code
  · obtain ⟨p,rfl⟩ := ex
    simp only [run,(parse_iff _ p).mpr rfl,Option.toList_some,List.flatMap_singleton,resolve]
    cases p <;> cases d <;> cases q <;> decide +kernel
  · have h : ∀ p : Suffix, s ≠ p.code := fun p e => ex ⟨p,e⟩
    have none : parse s = Option.none := by
      cases e : parse s with
      | none => rfl
      | some p => exact (h p ((parse_iff ..).mp e)).elim
    rw [run,none,table]
    erw [if_neg (h .au),if_neg (h .e),if_neg (h .ani),if_neg (h .retroAni),
      if_neg (h .ena),if_neg (h .retroEna),if_neg (h .aya),if_neg (h .asya),if_neg (h .esu)]
    rfl

private theorem entitled (xs : Body) (d loc : Bool) (p : Suffix) (n : Next)
    (o : Pragrhya.Outcome) :
    WordContact.Entitled (left xs d loc p) n o ↔
    WordContact.Entitled (left [] d false p) n o := by
  have ground (r : Pragrhya.Rule) :
      Pragrhya.Ground (left xs d loc p) n.context r ↔
      Pragrhya.Ground (left [] d false p) n.context r := by
    cases r <;> simp [Pragrhya.Ground,left,Form.analysis,Form.initial,Form.last,Form.isParticle]
  rw [← WordContact.outcome_iff,← WordContact.outcome_iff,
    Pragrhya.mem_outcomes_iff,Pragrhya.mem_outcomes_iff]
  cases o <;> simp only [Pragrhya.Licensed,ground] <;> simp [left,Form.analysis,Form.last]

private theorem permitted (xs : Body) (d loc : Bool) (p : Suffix) (n : Next)
    (a : WordContact.Action) (o : Pragrhya.Outcome) :
    WordContact.Permitted (left xs d loc p) n a o ↔
    WordContact.Permitted (left [] d false p) n a o := by
  cases o <;> simp [WordContact.Permitted,WordContact.VedicAng,left,Form.last]
  cases a <;> rfl

private theorem joined (xs : Body) (d loc : Bool) (p : Suffix) (n : Next) (mid : Phrase) :
    WordContact.join (left xs d loc p) n mid =
      VowelTail.encode xs ++ WordContact.join (left [] d false p) n mid := by
  simp [WordContact.join,left,Form.initial,VowelTail.encode]

private theorem spells (xs : Body) (d loc : Bool) (p : Suffix) (q : Cue)
    (x : Initial.Vowel) (a : WordContact.Action) (ys : Phrase) :
    VowelEdge.Spells (input xs d loc p q) x a ys ↔
      ∃ zs, VowelEdge.Spells (input [] d false p q) x a zs ∧
        VowelTail.encode xs ++ zs = ys := by
  cases a <;> simp only [VowelEdge.Spells,input,exists_eq_left']
  · rw [joined xs d loc p]
  · rw [joined xs d loc p]
  · constructor
    · rintro ⟨v,h,rfl⟩
      exact ⟨_,⟨v,h,rfl⟩,(joined ..).symm⟩
    · rintro ⟨_,⟨v,h,rfl⟩,rfl⟩
      exact ⟨v,h,joined ..⟩

/-- A stem may be restored before the suffix or removed from it
without changing even the history of the boundary operation. -/
theorem context (xs : Body) (d loc : Bool) (p : Suffix) (q : Cue)
    (t : History) (ys : Phrase) :
    Allows (input xs d loc p q) t ys ↔
      ∃ zs, Allows (input [] d false p q) t zs ∧ VowelTail.encode xs ++ zs = ys := by
  cases t with
  | normal o a =>
    constructor
    · rintro ⟨x,h,e,k,w⟩
      obtain ⟨zs,b,m⟩ := (spells xs d loc p q x a ys).mp w
      exact ⟨zs,⟨x,h,(entitled xs d loc p _ o).mp e,(permitted xs d loc p _ a o).mp k,b⟩,m⟩
    · rintro ⟨zs,⟨x,h,e,k,w⟩,m⟩
      exact ⟨x,h,(entitled xs d loc p _ o).mpr e,(permitted xs d loc p _ a o).mpr k,
        (spells xs d loc p q x a ys).mpr ⟨zs,w,m⟩⟩
  | shortened r =>
    constructor
    · rintro ⟨x,h,e,_,g,rfl⟩
      exact ⟨_,⟨x,h,(entitled xs d loc p _ _).mp e,
        by simp [WordContact.VedicAng,input,left],g,rfl⟩,(joined ..).symm⟩
    · rintro ⟨_,⟨x,h,e,_,g,rfl⟩,rfl⟩
      exact ⟨x,h,(entitled xs d loc p _ _).mpr e,
        by simp [WordContact.VedicAng,input,left],g,joined ..⟩

theorem sound_complete (xs : Body) (d loc : Bool) (s : String) (q : Cue) (w : String) :
    w ∈ run d s q ↔ ∃ p t ys, s = Suffix.code p ∧
      text (left xs d loc p).sounds = text xs ++ s ∧
      Allows (input xs d loc p q) t ys ∧ render ys = text xs ++ w := by
  simp only [run,List.mem_flatMap,Option.mem_toList,Option.mem_def,parse_iff,List.mem_map,Prod.exists,
    VowelEdge.exact]
  constructor
  · rintro ⟨p,rfl,t,zs,e,rfl⟩
    refine ⟨p,t,_,rfl,left_text ..,(context ..).mpr ⟨zs,e,rfl⟩,?_⟩
    rw [VowelWritten.append,VowelWritten.encode]
  · rintro ⟨p,t,ys,rfl,_,e,h⟩
    obtain ⟨zs,v,rfl⟩ := (context ..).mp e
    rw [VowelWritten.append,VowelWritten.encode] at h
    have k := congrArg String.data h
    simp only [String.data_append] at k
    exact ⟨p,rfl,t,zs,v,String.ext (List.append_cancel_left k)⟩


/-- Restore the stem in the independently written table. Now membership
is exactly the existence of a licensed history for the full word. -/
-- connects: Panini.Whole.VowelEdge | Panini.Whole.VowelWritten | table_iff | The suffix table with an arbitrary restored body gives exactly the full-word spellings licensed at contact.
theorem table_iff (xs : Body) (d loc : Bool) (s : String) (q : Cue) (w : String) :
    w ∈ (table d s q).map (text xs ++ ·) ↔ ∃ p t ys, s = Suffix.code p ∧
      text (left xs d loc p).sounds = text xs ++ s ∧
      Allows (input xs d loc p q) t ys ∧ render ys = w := by
  rw [← exact,List.mem_map]
  constructor
  · rintro ⟨z,m,rfl⟩
    exact (sound_complete xs d loc s q z).mp m
  · rintro ⟨p,t,ys,rfl,c,e,rfl⟩
    obtain ⟨zs,_,rfl⟩ := (context ..).mp e
    have k := (VowelWritten.append (VowelTail.encode xs) zs).trans
      (congrArg (· ++ render zs) (VowelWritten.encode xs))
    exact ⟨render zs,(sound_complete xs d loc _ q _).mpr ⟨p,t,_,rfl,c,e,k⟩,k.symm⟩

theorem examples :
    run true "e" .place = ["eatra"] ∧
    run false "e" .place = ["etra"] ∧
    run true "au" .time = ["āvadhunā"] ∧
    run false "āni" .place = ["ānyatra","āniatra"] ∧
    run false "āṇi" .time = ["āṇyadhunā","āṇiadhunā"] ∧
    run false "ena" .time = ["enādhunā"] ∧
    run false "eṇa" .place = ["eṇātra"] ∧
    run false "āya" .place = ["āyātra"] ∧
    run false "asya" .time = ["asyādhunā"] ∧
    run false "eṣu" .place = ["eṣvatra","eṣuatra"] := by decide +kernel

theorem controls :
    run false "am" .place = [] ∧ run true "ābhyām" .time = [] ∧
    run false "ani" .time = [] ∧ run false "" .place = [] ∧
    "etra" ∉ run true "e" .place ∧ "eatra" ∉ run false "e" .place ∧
    "auatra" ∉ run true "au" .place ∧ "enadhunā" ∉ run false "ena" .time := by decide +kernel

end Panini.Whole.DeclVowel
