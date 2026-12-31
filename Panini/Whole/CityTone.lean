import Panini.Whole.NorthPlace
import Panini.Certified.CompoundPitch
import Panini.Certified.AccentRemainders

/-!
# The pitch of a village name in -pura as evidence for a śaiṣika suffix

Consider an analyzed genitive compound used as the locative source of
a fresh residual relation. The internal genitive and the external suP
have different roles. The latter is checked against the actual source
occurrence by NorthPlace. Its previous free finalHigh field is now read
from the entire resolved accent of that occurrence, before derivation.

Kāśikā and Nyāsa on 6.2.99–101 distinguish Śivapura, the extra
ariṣṭa/gauḍa grant even for a complex first member, and inhibition
of the eastern proposal for Hāstina, Phalaka and Mārdeya.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.99.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.100.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.101.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
The commentaries on 4.2.109 explicitly give northern Śivapura with
compound-final accent. Tattvabodhinī specifies why vuñ is unavailable
there. Kāśikā on 4.2.122 includes Nāndīpura with initial long ā.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.109.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.122.htm

Scope is proper village names with the immediate right lexeme pura,
outside paladyādi, Vāhīka and other independent exceptions, under
NorthPlace's ordinary place assumptions. The first constituent is a
simplex or a supplied two-part analysis with unchanged concatenation.
Its canonical lexical spelling is its phonemic spelling here. Assume
a licensed compound with no intervening changes of sound, competing
accents or alternative segmentations. This does not infer geography or
the lexical parse. The left constituent, suP and links are checked
against a single source. No accent of the derivative, loss of markers,
dependent svarita or later surface form is claimed.
-/

namespace Panini.Whole.CityTone

open Certified Batch Grammar
open CompoundPitch (Pitch Beat Boundary Region score applyPitch realizes_iff)
open Integration.Nasal (spell)

structure Input where
  first : B163.Stem
  extra : B163.Stem := []
  area : Region
  frame : Associations.Frame
  numbers : List Schools.UsageNumber := [.singular,.dual,.plural]
  intended : Nat := 1
  index : List RegionalDerivation.Entry := []

def Input.left (q : Input) := Phonemes.slp (q.first ++ q.extra)
def Input.whole (q : Input) := q.left ++ "pura"
def Input.width (q : Input) := B132.nuclei q.left

def Shape (q : Input) :=
  q.frame.source.stem = q.whole ∧
  0 < B132.nuclei (Phonemes.slp q.first) ∧
  (q.extra = [] ∨ 0 < B132.nuclei (Phonemes.slp q.extra))

def matchesSource (q : Input) :=
  q.frame.source.stem == q.whole && 0 < B132.nuclei (Phonemes.slp q.first) &&
    (q.extra.isEmpty || 0 < B132.nuclei (Phonemes.slp q.extra))

theorem matches_iff (q : Input) : matchesSource q = true ↔ Shape q := by
  simp [matchesSource,Shape,and_assoc]

theorem width_pos {q : Input} (h : Shape q) : 0 < q.width := by
  have e : q.width = B132.nuclei (Phonemes.slp q.first) +
      B132.nuclei (Phonemes.slp q.extra) := by
    simp [Input.width,Input.left,Phonemes.slp,B132.nuclei,List.filter_append]
  rw [e]
  exact Nat.add_pos_left h.2.1 _

theorem total (q : Input) : B132.nuclei q.whole = q.width + 2 := by
  change ((q.left.data ++ "pura".data).filter B132.isVowel).length = q.width + 2
  rw [List.filter_append,List.length_append]
  rfl

/-! A real previous contour. The two vowel positions of pura end
the compound. The lexical channel is unused by these rules. -/

private def flat : Beat := ⟨.low,.low⟩

def boundary (q : Input) : Boundary where
  x := ⟨spell (q.first ++ q.extra),flat,List.replicate (q.width - 1) flat⟩
  y := ⟨"pura",flat,[⟨.low,.high⟩]⟩
  components := if q.extra.isEmpty then [] else [spell q.first,spell q.extra]
  region := q.area
  named := true
  form := .genitive

def tone : Pitch → B132.Tone
  | .high => .udatta
  | .low => .low
  | .svarita => .svarita

def prior (q : Input) := (score (boundary q) .earlier).map tone
def promoted (q : Input) := (score (boundary q) .final).map tone

theorem prior_eq {q : Input} (h : Shape q) :
    prior q = B132.acute (q.width + 1) 0 := by
  have e : List.replicate q.width B132.Tone.low =
      .low :: List.replicate (q.width - 1) B132.Tone.low := by
    have pos := width_pos h
    cases k : q.width with
    | zero => omega
    | succ n => exact List.replicate_succ
  simp only [prior,score,CompoundPitch.Member.all,boundary,List.map_append,
    List.map_cons,List.map_nil,List.map_replicate,flat,tone,B132.acute,B132.lows,
    List.replicate_zero]
  rw [List.replicate_succ', e, List.append_assoc]
  rfl

theorem promoted_eq (q : Input) :
    promoted q = B132.acute (q.width - 1) 2 := by
  simp [promoted,score,CompoundPitch.silence,CompoundPitch.Member.all,boundary,
    List.map_replicate,tone,B132.acute,B132.lows]

def baseline (q : Input) (t : B132.Pattern) : AccentRemainders.Samasa :=
  ⟨⟨{base := q.whole},t⟩,.elsewhere,"pura",[]⟩

theorem baseline_iff (q : Input) (t : B132.Pattern) :
    AccentRemainders.Compound (baseline q t) ↔ t = B132.acute (q.width + 1) 0 := by
  have n : B132.nuclei "" = 0 := rfl
  have ne : q.width + 2 ≠ 0 := by omega
  have lt : q.width + 2 - 1 < q.width + 2 := by omega
  have rest : q.width + 2 - (q.width + 2 - 1) - 1 = 0 := by omega
  simp only [AccentRemainders.Compound,baseline,AccentBases.BeforeSuffix,
    AccentBases.Peak,AccentBases.size,n,Nat.add_zero,total,ne,lt,rest,
    or_true,true_and,ne_eq,not_false_eq_true]
  rfl

-- connects: Panini.Certified.AccentRemainders | Panini.Certified.CompoundPitch | certified_prior | The prior returned on inhibition is the ordinary compound accent computed on the entire SLP1 name.
theorem certified_prior {q : Input} (h : Shape q) :
    AccentRemainders.compound (baseline q (prior q)) = true := by
  rw [AccentRemainders.exactCompound.iff_spec,baseline_iff,prior_eq h]

/-! Distinguish the beginning of a complex constituent from the
entire constituent named in the prohibition. 101 vetoes only 99. -/

def Exceptional (q : Input) :=
  spell (q.first ++ q.extra) = "hāstina" ∨ spell (q.first ++ q.extra) = "phalaka" ∨
    spell (q.first ++ q.extra) = "mārdeya"

def Shift (q : Input) :=
  (spell q.first = "ariṣṭa" ∨ spell q.first = "gauḍa") ∨
    (q.area = .east ∧ ¬ Exceptional q)

def localEast (q : Input) :=
  applyPitch .final false CompoundPitch.eastern ⟨boundary q,score (boundary q) .final⟩
def special (q : Input) :=
  applyPitch .final false CompoundPitch.specialPura ⟨boundary q,score (boundary q) .final⟩
def restore (q : Input) :=
  CompoundPitch.inhibit ⟨boundary q,score (boundary q) .earlier⟩

theorem east_iff (q : Input) : localEast q = true ↔ q.area = .east := by
  rw [localEast,CompoundPitch.exactEastern.iff_spec]
  simp [CompoundPitch.Assign,realizes_iff,boundary]

theorem special_iff (q : Input) :
    special q = true ↔ spell q.first = "ariṣṭa" ∨ spell q.first = "gauḍa" := by
  have key : CompoundPitch.start (boundary q) = spell q.first := by
    cases e : q.extra <;> simp [CompoundPitch.start,boundary,e]
  rw [special,CompoundPitch.exactBeginning.iff_spec]
  simp only [CompoundPitch.Assign,CompoundPitch.SpecialPura,realizes_iff,
    ← CompoundPitch.start_iff,key,and_true]
  exact and_iff_right rfl

theorem restore_iff (q : Input) :
    restore q = true ↔ q.area = .east ∧ Exceptional q := by
  rw [restore,CompoundPitch.exactInhibition.iff_spec]
  simp [CompoundPitch.Inhibited,realizes_iff,CompoundPitch.Barred,boundary,Exceptional]

def move (q : Input) := special q || (localEast q && !restore q)

theorem move_iff (q : Input) : move q = true ↔ Shift q := by
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  simp only [move,Bool.or_eq_true,Bool.and_eq_true,neg,special_iff,east_iff,restore_iff,Shift]
  by_cases e : q.area = .east <;> simp [e]

def resolve (q : Input) := if move q then promoted q else prior q

def Reading (q : Input) (t : B132.Pattern) :=
  (Shift q ∧ ∃ n, q.width = n + 1 ∧ t = B132.acute n 2) ∨
    (¬ Shift q ∧ AccentRemainders.Compound (baseline q t))

-- connects: Panini.Certified.CompoundPitch | Panini.Certified.AccentRemainders | resolve_iff | The independent beginning grant and the unblocked regional grant compete against the actual previous whole-name contour.
theorem resolve_iff {q : Input} (h : Shape q) (t : B132.Pattern) :
    t = resolve q ↔ Reading q t := by
  have pos := width_pos h
  have rest : q.width = q.width - 1 + 1 := by omega
  by_cases g : Shift q
  · simp only [Reading,resolve,move_iff,g,if_true,true_and,promoted_eq,not_true,
      false_and,or_false]
    constructor
    · exact fun e => ⟨_,rest,e⟩
    · rintro ⟨n,k,rfl⟩
      rw [k]
      rfl
  · simp [Reading,resolve,move_iff,g,baseline_iff,prior_eq h]

def finalHigh (t : B132.Pattern) := t.getLast? == some B132.Tone.udatta

theorem final_iff {q : Input} {t : B132.Pattern} (h : Reading q t) :
    finalHigh t = true ↔ ¬ Shift q := by
  rcases h with ⟨s,n,_,rfl⟩ | ⟨s,h⟩
  · simp [s,finalHigh,B132.acute,B132.lows]
  · rw [baseline_iff] at h
    simp [s,h,finalHigh,B132.acute,B132.lows]

theorem one_peak {q : Input} {t : B132.Pattern} (h : Reading q t) :
    t.length = B132.nuclei q.whole ∧ t.count .udatta = 1 := by
  rw [total]
  rcases h with ⟨_,n,w,rfl⟩ | ⟨_,h⟩
  · exact ⟨by rw [(B132.one_peak n 2).1,w],(B132.one_peak n 2).2.2⟩
  · rw [baseline_iff] at h
    rw [h]
    exact ⟨(B132.one_peak _ _).1,(B132.one_peak _ _).2.2⟩

/-! The external derivative has no accent input of its own. Only the
realized contour supplies the final-vowel fact. -/

def district : Region → NorthPlace.Region
  | .east => .east
  | .north => .north
  | .other => .other

def site (q : Input) (high : Bool) : NorthPlace.Request where
  support := q.frame
  intended := q.intended
  index := q.index
  locality := .village
  region := district q.area
  numbers := q.numbers
  compound := some ⟨q.left,"pura",false⟩
  proper := true
  finalHigh := high

def Northern (q : Input) := q.area = .north ∧ ¬ Shift q

theorem north_iff {q : Input} {t : B132.Pattern} (h : Shape q) (r : Reading q t) :
    NorthPlace.Northern (site q (finalHigh t)) ↔ Northern q := by
  have eq : district q.area = .north ↔ q.area = .north := by
    cases q.area <;> decide
  have count : 3 ≤ (B078.vowels q.frame.source.stem.data).length := by
    change 3 ≤ B132.nuclei q.frame.source.stem
    rw [h.1,total]
    have := width_pos h
    omega
  simp [NorthPlace.Northern,Schools.Village,site,NorthPlace.Request.stem,
    eq,count,final_iff r,Northern]

-- connects: Panini.Certified.Schools | Panini.Certified.CompoundPitch | offer_iff | A northern locative supplies the ordinary añ offer exactly when the first-member shift is absent, with the length condition proved from the two members.
theorem offer_iff {q : Input} {t : B132.Pattern} (h : Shape q) (r : Reading q t)
    (k : NorthPlace.Qualified (site q (finalHigh t))) :
    NorthPlace.check (site q (finalHigh t)) Schools.north "añ" = true ↔ Northern q := by
  rw [← north_iff h r, NorthPlace.check, Schools.exactNorth.iff_spec]
  simp only [Schools.Accepts,Schools.Law,k.1,k.2,true_and]
  simp [NorthPlace.lex,NorthPlace.Northern,
    NorthPlace.Request.stem]

/-! Remove unrelated lexical branches from the previously integrated
place policy by proving endpoint constraints in both alphabets. -/

private abbrev EndsPura (s : String) := s.data.reverse.take 4 = ['a','r','u','p']

private theorem ending (l : String) : EndsPura (l ++ "pura") := by
  unfold EndsPura
  rw [String.data_append,List.reverse_append]
  rfl

private theorem disjoint {s : String} (e : EndsPura s) : ¬ RegionalNames.DhumaPlace s := by
  intro h
  unfold RegionalNames.DhumaPlace at h
  repeat' first | (rcases h with rfl | h) | (subst s; revert e; decide) | (revert e; decide)

private def pura : B163.Stem := [.listed .p,.listed .u,.listed .r,.listed .a]

private theorem same_spelling {q : Input} {xs : B163.Stem}
    (e : Phonemes.slp xs = q.whole) : EndsPura (spell xs) := by
  have k : xs = (q.first ++ q.extra) ++ pura := by
    apply Phonemes.slp_injective
    rw [e]
    change q.left ++ "pura" = _
    unfold Phonemes.slp
    rw [List.map_append]
    rfl
  rw [k,Phonemes.spell_append]
  exact ending _

private theorem not_special {q : Input} {xs : B163.Stem}
    (h : Shape q) (e : Phonemes.slp xs = q.frame.source.stem) (b : Bool) (v : Bool)
    (s : String) : ¬ PlaceNames.Special (NorthPlace.view (site q b)) xs v s := by
  have last := same_spelling (q := q) (e.trans h.1)
  have bad : spell xs ∉ RegionalDerivation.kashiFree := by
    have all : ∀ k ∈ RegionalDerivation.kashiFree, ¬ EndsPura k := by decide
    exact fun m => all _ m last
  have dd : spell xs ≠ "devadatta" := by
    intro d
    rw [d] at last
    revert last
    decide
  have u : q.frame.source.stem.data.getLast? = some 'a' := by
    rw [h.1]
    change (q.left.data ++ "pura".data).getLast? = _
    simp
  have noU : ¬ RegionalNames.Ends q.frame.source.stem 'u' ∧
      ¬ RegionalNames.Ends q.frame.source.stem 'U' := by
    simp [RegionalNames.Ends,← List.getLast?_eq_some_iff,u]
  cases g : q.area <;>
    simp [PlaceNames.Special,PlaceNames.Ancestral,PlaceNames.LocalGrant,PlaceNames.Listed,
      PlaceNames.record,PlaceNames.spelling,RegionalNames.VahikaVillage,RegionalNames.UPlace,
      NorthPlace.view,NorthPlace.frame,NorthPlace.Request.stem,site,g,district,
      bad,dd,noU.1,noU.2]

private theorem not_restoring {q : Input} (h : Shape q) (b : Bool) :
    ¬ NorthPlace.Restoring (site q b) := by
  have noK : Schools.penult q.frame.source.stem 'k' = false := by
    rw [h.1]
    unfold Schools.penult
    change ((q.left.data ++ "pura".data).reverse[1]? == some 'k') = false
    rw [List.reverse_append]
    rfl
  simp [NorthPlace.Restoring,site,NorthPlace.Request.stem,← Schools.penult_iff,noK]

theorem vun_iff {q : Input} (h : Shape q) (b v : Bool) :
    NorthPlace.Vun (site q b) v ↔ v = true := by
  have last : EndsPura q.frame.source.stem := h.1.symm ▸ ending q.left
  have avoid : q.frame.source.stem ≠ "videha" ∧ q.frame.source.stem ≠ "Anarta" ∧
      q.frame.source.stem ≠ "pATeya" ∧ q.frame.source.stem ≠ "samudra" := by
    refine ⟨?_,?_,?_,?_⟩ <;> intro d <;> rw [d] at last <;> revert last <;> decide
  cases v with
  | false =>
    simp [NorthPlace.Vun,NorthPlace.facts,NorthPlace.Request.stem,site,
      RegionalNames.Territory,RegionalNames.Elevated,disjoint last,avoid.1,
      avoid.2.1,avoid.2.2.1,avoid.2.2.2]
  | true =>
    refine iff_of_true (Or.inr (Or.inl ⟨⟨by change RegionalNames.Locality.village ≠ .none; decide,rfl⟩,
      Or.inr (Or.inl ⟨q.left.data,?_⟩)⟩)) rfl
    change _ = q.frame.source.stem.toList
    rw [h.1]
    rfl

/-- The surviving suffix relation makes no reference to any stage's
algorithm or its priority list. -/
def Selected (q : Input) (v : Bool) (a : NorthPlace.Plan) :=
  (v = true ∧ a = .plain "vuñ") ∨
  (v = false ∧ ((Northern q ∧ a = .plain "añ") ∨ (¬ Northern q ∧ a = .plain "aṇ")))

-- connects: Panini.Whole.NorthPlace | Panini.Certified.CompoundPitch | selection_iff | Once real pura, its accent and the first vowel are fixed, the entire place policy reduces to vuñ, añ or aṇ at the same token.
theorem selection_iff {q : Input} {t : B132.Pattern} {xs : B163.Stem}
    (h : Shape q) (r : Reading q t) (e : Phonemes.slp xs = q.frame.source.stem)
    (v : Bool) (a : NorthPlace.Plan) :
    NorthPlace.Policy (site q (finalHigh t)) xs v a ↔ Selected q v a := by
  let i := site q (finalHigh t)
  have notBhavat : i.stem ≠ "Bavat" := by
    have last : EndsPura q.frame.source.stem := h.1.symm ▸ ending q.left
    change q.frame.source.stem ≠ _
    intro d
    rw [d] at last
    revert last
    decide
  have noTime : ¬ NorthPlace.Clock i := by simp [NorthPlace.Clock,i,site]
  have noAdv : ¬ NorthPlace.Indeclinable i := by simp [NorthPlace.Indeclinable,i,site]
  have noMadra : ¬ NorthPlace.Madra i := by
    simp [NorthPlace.Madra,Schools.Territory,i,site]
  have noBank : ¬ NorthPlace.Shore i := by simp [NorthPlace.Shore,i,site]
  have noOther : ¬ NorthPlace.OtherCompound i := by simp [NorthPlace.OtherCompound,i,site]
  have simple (w : Bool) : NorthPlace.Initial i xs w a ↔
      (w = true ∧ a = .plain "cha") ∨ (w = false ∧ a = .plain "aṇ") := by
    have place : i.locality ≠ .nonPlace := by simp [i,site]
    have na : ∀ s, ¬ PlaceNames.Special (NorthPlace.view i) xs w s :=
      not_special h e _ _
    cases w <;> simp [NorthPlace.Initial,PlaceNames.Winner,place,na]
  change NorthPlace.Policy i xs v a ↔ _
  have noRest : ¬ NorthPlace.Restoring i := not_restoring h _
  have n : NorthPlace.Northern i ↔ Northern q := north_iff h r
  have vu : NorthPlace.Vun i v ↔ v = true := vun_iff h _ _
  simp only [NorthPlace.Policy,NorthPlace.Priority,noTime,noAdv,noMadra,notBhavat,
    noRest,noBank,noOther,n,vu,simple,Selected]
  cases v <;> simp

/-! The pass retains the primary pitch of the source, the original
occurrence and the marked result of the derivative stage. -/

abbrev Output := B132.Pattern × NorthPlace.Result

def Accepted (q : Input) := Shape q ∧ NorthPlace.Accepted (site q false)

def Derives (q : Input) (v : Bool) (o : Output) :=
  Shape q ∧ Reading q o.1 ∧
    ∃ xs, NorthPlace.Prepared (site q false) xs ∧
      (v = true ↔ NorthPlace.Designated (site q false) xs) ∧
      o.2.1 = q.frame.source.token ∧ o.2.2.1 = q.frame.source.stem ∧
      Selected q v o.2.2.2

def run (q : Input) : List (Bool × Output) :=
  if matchesSource q && AccentRemainders.compound (baseline q (prior q)) then
    let t := resolve q
    (NorthPlace.run (site q (finalHigh t))).map fun (v,y) => (v,t,y)
  else []

private theorem enabled (q : Input) :
    (matchesSource q && AccentRemainders.compound (baseline q (prior q))) = true ↔
      Shape q := by
  rw [Bool.and_eq_true,matches_iff]
  exact and_iff_left_of_imp certified_prior

private theorem detail {q : Input} {t : B132.Pattern} (h : Shape q) (r : Reading q t)
    (v : Bool) (y : NorthPlace.Result) :
    (v,y) ∈ NorthPlace.run (site q (finalHigh t)) ↔ Derives q v (t,y) := by
  rw [NorthPlace.run_iff]
  constructor
  · rintro ⟨xs,p,d,i,s,a⟩
    exact ⟨h,r,xs,p,d,i,s,(selection_iff h r p.1.1 v _).mp a⟩
  · rintro ⟨_,_,xs,p,d,i,s,a⟩
    exact ⟨xs,p,d,i,s,(selection_iff h r p.1.1 v _).mpr a⟩

-- connects: Panini.Whole.NorthPlace | Panini.Certified.AccentRemainders | run_iff | Soundness and completeness from a linked locative and the ordinary prior to the resolved primary contour and the three-way marked suffix choice.
theorem run_iff (q : Input) (v : Bool) (o : Output) : (v,o) ∈ run q ↔ Derives q v o := by
  obtain ⟨t,y⟩ := o
  unfold run
  split
  · rename_i ok
    have h := (enabled q).mp ok
    constructor
    · intro result
      obtain ⟨⟨w,z⟩,k,e⟩ := List.mem_map.mp result
      cases e
      exact (detail h ((resolve_iff h _).mp rfl) _ _).mp k
    · intro d
      have eq : t = resolve q := (resolve_iff h t).mpr d.2.1
      subst t
      exact List.mem_map.mpr ⟨(v,y),(detail h d.2.1 _ _).mpr d,rfl⟩
  · rename_i bad
    have hs := mt (enabled q).mpr bad
    simp [Derives,hs]

theorem progress (q : Input) : Accepted q ↔ ∃ v o, Derives q v o := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨v,y,a⟩ := (NorthPlace.progress (site q (finalHigh (resolve q)))).mp k
    exact ⟨v,(resolve q,y),(detail h ((resolve_iff h _).mp rfl) _ _).mp
      ((NorthPlace.run_iff _ _ _).mpr a)⟩
  · rintro ⟨_,_,h,_,xs,p,_⟩
    exact ⟨h,xs,p⟩

def grammar : Pass Input Bool Output where
  accepts := Accepted
  allows := Derives
  run := run
  checked := run_iff
  progress := progress

theorem complete (q : Input) (o : Output) :
    o ∈ grammar.outputs q ↔ ∃ v, Derives q v o := grammar.realizes _ _

theorem productive (q : Input) : grammar.outputs q ≠ [] ↔ Accepted q := by
  simpa [Pass.outputs] using (grammar.productive q).symm

private theorem one_plan {q : Input} {v : Bool} {a b : NorthPlace.Plan}
    (h : Selected q v a) (k : Selected q v b) : a = b := by
  cases v <;> by_cases n : Northern q <;> simp [Selected,n] at h k <;> exact h.trans k.symm

theorem unique {q : Input} {v w : Bool} {a b : Output}
    (h : Derives q v a) (k : Derives q w b) : v = w ∧ a = b := by
  obtain ⟨s,r,x,p,d,i,j,f⟩ := h
  obtain ⟨_,r',y,p',d',i',j',f'⟩ := k
  have eq := Phonemes.slp_injective (p.1.1.trans p'.1.1.symm)
  subst y
  have flag := Bool.eq_iff_iff.mpr (d.trans d'.symm)
  subst w
  exact ⟨rfl,Prod.ext (((resolve_iff s _).mpr r).trans ((resolve_iff s _).mpr r').symm)
    (Prod.ext (i.trans i'.symm) (Prod.ext (j.trans j'.symm) (one_plan f f')))⟩

/-- Fixed priority tests and structural traversals of the input,
one call to the bounded NorthPlace pass, at most one complete output. -/
theorem bounded (q : Input) : (grammar.outputs q).length ≤ 1 := by
  have nd : (grammar.outputs q).Nodup := by
    change ((run q).map Prod.snd).Nodup
    unfold run
    split
    · let i := site q (finalHigh (resolve q))
      have n : ((NorthPlace.run i).map Prod.snd).Nodup := (NorthPlace.bounded i).2
      simp only [List.map_map,List.Nodup,List.pairwise_map] at n ⊢
      apply List.Pairwise.imp _ n
      rintro ⟨v,y⟩ ⟨w,z⟩ ne eq
      change (resolve q,y) = (resolve q,z) at eq
      exact ne (Prod.mk.inj eq).2
    · simp
  cases e : grammar.outputs q with
  | nil => simp
  | cons a as =>
    cases as with
    | nil => simp
    | cons b bs =>
      rw [e] at nd
      obtain ⟨v,h⟩ := (complete q a).mp (by simp [e])
      obtain ⟨w,k⟩ := (complete q b).mp (by simp [e])
      have same := (unique h k).2
      exact False.elim ((List.nodup_cons.mp nd).1 (by simp [same]))

/-! Examples compare complete trace lists, including grades. Geography
and segmentation variations are controlled inputs, with no claim that
every variation is attested. -/

private def sample (l : String) (r : Region) (part : String := "") : Input :=
  { first := (Phonemes.readSLP? l).getD [], extra := (Phonemes.readSLP? part).getD [],
    area := r, frame := ⟨⟨1,l ++ part ++ "pura",.sup 18⟩,2,[1,2],[(1,2)]⟩ }

theorem northern_contrast :
    run (sample "Siva" .north) = [(false,[.low,.low,.low,.udatta],1,"Sivapura",.plain "añ")] ∧
    run (sample "Siva" .other) = [(false,[.low,.low,.low,.udatta],1,"Sivapura",.plain "aṇ")] ∧
    run (sample "arizwa" .north) =
      [(false,[.low,.low,.udatta,.low,.low],1,"arizwapura",.plain "aṇ")] := by
  exact ⟨rfl,rfl,rfl⟩

theorem complex_first :
    run (sample "arizwa" .north "Srita") =
      [(false,[.low,.low,.low,.low,.udatta,.low,.low],1,"arizwaSritapura",.plain "aṇ")] ∧
    run (sample "arizwaSrita" .north) =
      [(false,[.low,.low,.low,.low,.low,.low,.udatta],1,"arizwaSritapura",.plain "añ")] := by
  exact ⟨rfl,rfl⟩

theorem regional_restoration :
    run (sample "lalAwa" .east) =
      [(false,[.low,.low,.udatta,.low,.low],1,"lalAwapura",.plain "aṇ")] ∧
    run (sample "Palaka" .east) =
      [(false,[.low,.low,.low,.low,.udatta],1,"Palakapura",.plain "aṇ")] ∧
    run (sample "hAstina" .east) =
      [(true,[.low,.low,.low,.low,.udatta],1,"hAstinapura",.plain "vuñ")] ∧
    run (sample "nAndI" .north) =
      [(true,[.low,.low,.low,.udatta],1,"nAndIpura",.plain "vuñ")] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem rejected :
    let q := sample "Siva" .north
    run {q with frame := (sample "arizwa" .north).frame} = [] ∧
    run {q with frame.dependencies := []} = [] ∧
    run {q with frame.source.ending := .sup 15} = [] ∧
    run {q with numbers := [.plural]} = [] ∧
    run (sample "str" .north) = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.CityTone
