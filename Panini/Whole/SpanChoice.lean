import Panini.Certified.Interpretation
import Panini.Whole.PlaceNames
import Panini.Whole.Descendant

/-!
# One prātipadika, two scopes in a patronymic prescription

Kāśikā ad 1.1.72 contrasts naḍa and sūtranaḍa with final short a.
A lexical citation in this suffix environment concerns the entire base.
A sound citation can qualify the inherited base by its last sound. The
t of at restricts homogeneous sounds to the stated duration. Thus the
long final vowel in kīlālapā fails, regardless of earlier short vowels.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.70.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.95.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.97.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.99.htm

The input is Descendant's analyzed genitive on the derivative branch.
We compare the unchanged-base naḍādi grants, the joint sudhātṛ edit,
ordinary iñ and default aṇ. Exclude the three special bases of 99
requiring a new base, and assume lexical identities have been resolved.
The result is relative to those competing grounds. A separate theorem
states when it enters the larger Descendant competition. We keep its
layer-loss convention and stop before phonological realization.

Only nonempty precomposed IAST in the 46-phone alphabet is analyzed.
Consequently some entries with anusvāra cannot be read. Neither the
morphological analysis nor Sanskrit lexical well-formedness is inferred.
Multiple segmentations of one spelling are allowed. We prove agreement
of all of them before taking the first.
-/

namespace Panini.Whole.SpanChoice
open Batch Certified Grammar
open B163 (Phone Stem)
open Interpretation (Token Extent recognize)
open Integration.Nasal (spell)
open FamilyNames (Eligible Gotra gotra)
open FeminineDerivations.Descent (nadaPlain nadaSpec)
open Descendant (Request Form Stage Word put)

/-- Token.matras only tracks vowel quantity. Half-mātrā timing for
the duration test is recovered from the underlying phone. -/
def token (p : Phone) : Token := ⟨p.base,0,[],(PlaceNames.timed p).time / 2⟩

def readToken (t : Token) : Phone :=
  match t.sound, t.matras with
  | .a, 2 => .aa
  | .i, 2 => .ii
  | .u, 2 => .uu
  | .«ṛ», 2 => .rr
  | sym, _ => .listed sym

theorem recover (p : Phone) : readToken (token p) = p := by
  cases p with
  | listed sym => cases sym <;> rfl
  | _ => rfl

def unit (xs : Stem) (c : Interpretation.Citation) : Extent :=
  ⟨c,.suffix,.qualifiesInherited,false,xs.map token⟩

def citation (s : String) : Technical.Word := ⟨s.data,0,[],[]⟩

def literal (names : List String) (ts : List Token) :=
  let proposed := citation (spell (ts.map readToken))
  names.any fun name => Technical.wordRun ⟨.literal,citation name,proposed⟩

def whole (names : List String) (xs : Stem) :=
  recognize (unit xs (.general (literal names)))

private theorem same_name (s t : String) :
    Technical.wordRun ⟨.literal,citation s,citation t⟩ = true ↔ s = t := by
  rw [Technical.exactWord.iff_spec]
  cases s
  cases t
  simp [Technical.wordSpec,citation]

-- connects: Panini.Certified.Technical | Panini.Certified.Interpretation | whole_iff | Literal names in this suffix prescription require a complete nonempty operand even when a final constituent matches.
theorem whole_iff (names : List String) (xs : Stem) :
    whole names xs = true ↔ xs ≠ [] ∧ spell xs ∈ names := by
  rw [whole,Interpretation.exactScope.iff_spec]
  have rt : (xs.map token).map readToken = xs := by
    simp [List.map_map,Function.comp_def,recover]
  simp [Interpretation.designates,Interpretation.initial,Interpretation.extended,
    Interpretation.qualifier,unit,Interpretation.recognizes,literal,rt,List.any_eq_true,
    same_name]

def short (t : Token) :=
  Technical.timedRun ⟨Technical.phone .a 2,.citation,[],none,some .t,
    PlaceNames.timed (readToken t)⟩

def edge (xs : Stem) := recognize (unit xs (.phonemes short))

private theorem matches_a (p : Phone) : short (token p) = true ↔ p = .listed .a := by
  rw [short,recover,Technical.exactDuration.iff_spec]
  simp only [Technical.timedSpec,Technical.kindred]
  cases p with
  | listed sym => cases sym <;> decide
  | _ => decide

private theorem last_only (xs : Stem) :
    edge xs = true ↔ ∃ t, (xs.map token).getLast? = some t ∧ short t = true := by
  rw [edge,Interpretation.exactScope.iff_spec]
  simp only [Interpretation.designates,unit,Interpretation.initial,
    Interpretation.extended,Interpretation.qualifier]
  simp [-List.getLast?_map]
  constructor
  · rintro ⟨pre,t,rest,h,k⟩
    cases rest with
    | nil => exact ⟨t,List.getLast?_eq_some_iff.mpr ⟨pre,h⟩,k⟩
    | cons => contradiction
  · rintro ⟨t,h,k⟩
    obtain ⟨pre,hp⟩ := List.getLast?_eq_some_iff.mp h
    exact ⟨pre,t,[],hp,k⟩

-- connects: Panini.Certified.Technical | Panini.Certified.Interpretation | edge_iff | The t-bounded phoneme qualifies the entire operand precisely at a final short a, including a one-phone base.
theorem edge_iff (xs : Stem) :
    edge xs = true ↔ ∃ pre, xs = pre ++ [.listed .a] := by
  rw [last_only,← List.getLast?_eq_some_iff,← List.reverse_reverse xs]
  cases xs.reverse with
  | nil => simp
  | cons p ps => simp [List.reverse_cons,matches_a]

theorem spelling (xs : Stem) :
    edge xs = true ↔ ∃ pre, (spell xs).toList = pre ++ ['a'] := by
  rw [edge_iff,← List.getLast?_eq_some_iff,← List.getLast?_eq_some_iff,
      ← List.reverse_reverse xs]
  cases xs.reverse with
  | nil => decide
  | cons p ps =>
    rw [List.reverse_cons,Phonemes.spell_append]
    have nonempty : (spell [p]).data ≠ [] := by
      cases p with
      | listed sym => cases sym <;> decide
      | _ => decide
    simp [String.toList,List.getLast?_append,nonempty]
    cases p with
    | listed sym => cases sym <;> decide
    | _ => decide

/-- Naḍādi with its three independent restrictions on unedited bases.
Only one list is used for each reading of the proposed descendant. -/
def keys (q : Request) :=
  nadaPlain ++ (if q.special == .vrsagana then ["agniśarman"] else []) ++
    (if q.family.brahmin then ["kṛṣṇa"] else []) ++
    (if q.special == .vasistha then ["raṇa"] else [])

def barred := ["śalaṅku","kroṣṭu","adas"]

def Ready (q : Request) :=
  Eligible q.family ∧ q.family.stem ≠ "" ∧ q.family.stem ∉ barred

def ready (q : Request) :=
  Descendant.authorized q.family && q.family.stem != "" && !barred.contains q.family.stem

theorem ready_iff (q : Request) : ready q = true ↔ Ready q := by
  simp [ready,Ready,Descendant.authorized_iff,and_assoc]

def grant (q : Request) : Form := (q.family.stem,.phak)
def edit : Form := ("sudhātak",.«iñ»)
def ordinary (q : Request) : Form := (q.family.stem,.«iñ»)
def residual (q : Request) : Form := (q.family.stem,.«aṇ»)

/-- These grounds are independent of the phone analysis and the scanner.
Each tests an actual attachment to the same genitive occurrence. -/
def Clan (q : Request) := nadaSpec ⟨Descendant.ask q (grant q),q.special⟩
def Edited (q : Request) := FamilyNames.sudhatrReading (Descendant.ask q edit)
def Ordinary (q : Request) := FamilyNames.shortReading (Descendant.ask q (ordinary q))

def Wins (q : Request) (a : Form) :=
  (Clan q ∧ a = grant q) ∨ (¬ Clan q ∧
    ((Edited q ∧ a = edit) ∨ (¬ Edited q ∧
      ((Ordinary q ∧ a = ordinary q) ∨ (¬ Ordinary q ∧ a = residual q)))))

def choose (q : Request) (xs : Stem) : Form :=
  if gotra q.family && whole (keys q) xs then grant q
  else if whole ["sudhātṛ"] xs then edit
  else if edge xs then ordinary q
  else residual q

private theorem represented {q : Request} {xs : Stem}
    (h : Ready q) (s : spell xs = q.family.stem) : xs ≠ [] := by
  rintro rfl
  exact h.2.1 s.symm

private theorem listed (q : Request) :
    q.family.stem ∈ keys q ↔
      q.family.stem ∈ nadaPlain ∨
      q.family.stem = "agniśarman" ∧ q.special = .vrsagana ∨
      q.family.stem = "kṛṣṇa" ∧ q.family.brahmin = true ∨
      q.family.stem = "raṇa" ∧ q.special = .vasistha := by
  cases c : q.special <;> cases b : q.family.brahmin <;>
    simp [keys,c,b,or_assoc]

theorem clan_iff (q : Request) (xs : Stem) (h : Ready q) (s : spell xs = q.family.stem) :
    (gotra q.family && whole (keys q) xs) = true ↔ Clan q := by
  have ex := h.2.2
  simp only [barred,List.mem_cons,List.not_mem_nil,or_false,not_or] at ex
  simp only [Bool.and_eq_true,FamilyNames.gotra_iff,whole_iff,represented h s,
    s,listed,Clan,nadaSpec,Descendant.ask,grant,FamilyNames.Offer,
    FeminineDerivations.Descent.atBase,FamilyNames.attach,h.1,ex.1,ex.2.1,ex.2.2,
    not_false_eq_true,true_and,false_and,or_true,and_true,or_false,ne_eq]

theorem edit_iff (q : Request) (xs : Stem) (h : Ready q) (s : spell xs = q.family.stem) :
    whole ["sudhātṛ"] xs = true ↔ Edited q := by
  simp [whole_iff,represented h s,s,Edited,FamilyNames.sudhatrReading,
    Descendant.ask,edit,FamilyNames.Offer,FeminineDerivations.Descent.atBase,h.1]

theorem ordinary_iff (q : Request) (xs : Stem) (h : Ready q) (s : spell xs = q.family.stem) :
    edge xs = true ↔ Ordinary q := by
  simp [spelling,s,Ordinary,FamilyNames.shortReading,Descendant.ask,ordinary,
    FamilyNames.Offer,FamilyNames.attach,FeminineDerivations.Descent.atBase,h.1]

/-- A comparison computed from the existing morphological certificates
with no token or span inputs. -/
def reference (q : Request) : Form :=
  if FeminineDerivations.Descent.nada ⟨Descendant.ask q (grant q),q.special⟩ then grant q
  else if FamilyNames.sudhatr (Descendant.ask q edit) then edit
  else if FamilyNames.shortA (Descendant.ask q (ordinary q)) then ordinary q
  else residual q

-- connects: Panini.Certified.FeminineDerivations | Panini.Certified.FamilyNames | awards | Independent lexical and phoneme scopes reproduce the ranked morphological decision including its actual base edit.
theorem awards (q : Request) (xs : Stem) (h : Ready q) (s : spell xs = q.family.stem) :
    choose q xs = reference q := by
  have c := (clan_iff q xs h s).trans
    (FeminineDerivations.Descent.exactNada.iff_spec _).symm
  have e := (edit_iff q xs h s).trans (FamilyNames.exactSudhatr.iff_spec _).symm
  have o := (ordinary_iff q xs h s).trans (FamilyNames.exactShortA.iff_spec _).symm
  simp only [choose,reference,Bool.eq_iff_iff.mpr c,Bool.eq_iff_iff.mpr e,
    Bool.eq_iff_iff.mpr o]

theorem choose_iff (q : Request) (xs : Stem) (h : Ready q) (s : spell xs = q.family.stem)
    (a : Form) : a = choose q xs ↔ Wins q a := by
  rw [awards q xs h s]
  simp only [reference,Wins,Clan,Edited,Ordinary,
    ← FeminineDerivations.Descent.exactNada.iff_spec,← FamilyNames.exactSudhatr.iff_spec,
    ← FamilyNames.exactShortA.iff_spec]
  split <;> rename_i hc <;> simp [hc]
  split <;> rename_i he <;> simp [he]
  split <;> rename_i ho <;> simp [ho]

theorem invariant (q : Request) (h : Ready q) (xs ys : Stem)
    (x : spell xs = q.family.stem) (y : spell ys = q.family.stem) :
    choose q xs = choose q ys :=
  (choose_iff q ys h y _).mpr ((choose_iff q xs h x _).mp rfl)

def Scope (q : Request) :=
  Ready q ∧ ∃ xs : Stem, spell xs = q.family.stem

def select (q : Request) : List Form :=
  if ready q then
    ((Phonemes.readIAST q.family.stem).head?.map (choose q)).toList
  else []

private theorem has_shape (q : Request) :
    (∃ xs : Stem, spell xs = q.family.stem) ↔
      ∃ xs, xs ∈ Phonemes.readIAST q.family.stem := by
  simp only [Phonemes.mem_readIAST]

-- connects: Panini.Grammar.Phonemes | Panini.Whole.Descendant | selection_exact | Arbitrary token boundaries determine a unique eligible marked form in the stated competition, with no result for an unreadable citation or invalid genitive.
theorem selection_exact (q : Request) (a : Form) :
    a ∈ select q ↔ Scope q ∧ Wins q a := by
  unfold select Scope
  rw [has_shape]
  split
  · next he =>
    have h := (ready_iff q).mp he
    cases eq : Phonemes.readIAST q.family.stem with
    | nil => simp
    | cons xs rest =>
      have s := (Phonemes.mem_readIAST q.family.stem xs).mp
        (by rw [eq]; exact List.mem_cons_self)
      simp [h,choose_iff q xs h s]
  · next he => simp [mt (ready_iff q).mpr he]

theorem progress (q : Request) : Scope q ↔ ∃ a, a ∈ select q := by
  constructor
  · rintro ⟨h,xs,s⟩
    exact ⟨choose q xs,(selection_exact ..).mpr ⟨⟨h,xs,s⟩,(choose_iff q xs h s _).mp rfl⟩⟩
  · rintro ⟨a,m⟩
    exact ((selection_exact ..).mp m).1

def issue : Pass Request Form Stage where
  accepts := Scope
  allows q a m := Scope q ∧ Wins q a ∧ m = put q a
  run q := (select q).map fun a => (a,put q a)
  checked := by
    intro q a m
    simp only [List.mem_map,Prod.mk.injEq,selection_exact]
    constructor
    · rintro ⟨_,⟨s,w⟩,rfl,rfl⟩
      exact ⟨s,w,rfl⟩
    · rintro ⟨s,w,rfl⟩
      exact ⟨a,⟨s,w⟩,rfl,rfl⟩
  progress := by
    intro q
    constructor
    · intro s
      obtain ⟨a,m⟩ := (progress q).mp s
      exact ⟨a,put q a,s,((selection_exact ..).mp m).2,rfl⟩
    · rintro ⟨_,_,s,_⟩
      exact s

def derive := issue.chain Descendant.loss (fun _ _ _ _ => True.intro)

-- connects: Panini.Certified.Interpretation | Panini.Whole.Descendant | complete | Lexical and duration-limited phonemic scopes settle the base and marked suffix that actually enters the layer-loss pass.
theorem complete (q : Request) (a : Form) (m : Stage) (b : Bool) (w : Word) :
    ((a,m,b),w) ∈ derive.run q ↔ Scope q ∧ Wins q a ∧ m = put q a ∧
      Descendant.Permitted m b ∧ w = Descendant.word m b := by
  rw [derive.checked]
  change (Scope q ∧ Wins q a ∧ m = put q a) ∧
    (Descendant.Permitted m b ∧ w = Descendant.word m b) ↔ _
  simp only [and_assoc]

theorem productive (q : Request) : derive.run q ≠ [] ↔ Scope q :=
  (derive.productive q).symm

theorem witness (q : Request) (a : Form) (h : a ∈ select q) :
    ∃ b w, ((a,put q a,b),w) ∈ derive.run q := by
  obtain ⟨s,w⟩ := (selection_exact ..).mp h
  exact issue.continues Descendant.loss (fun _ _ _ _ => True.intro)
    ((issue.checked ..).mpr ⟨s,w,rfl⟩)

/-- In this competition only a gotra can receive phak, so a yuvan
layer can never be one of the suffixes admitting optional retention. -/
theorem fixed_loss (q : Request) (xs : Stem)
    (due : Descendant.Due (put q (choose q xs))) :
    ¬ Descendant.Optional (put q (choose q xs)) := by
  have y := ((Descendant.due_iff ..).mp due).2
  have no : gotra q.family = false := by
    simp [gotra,FamilyNames.target,y.1,y.2]
  simp only [choose,no,Bool.false_and,Bool.false_eq_true,if_false]
  split
  · simp [Descendant.Optional,put,edit]
  · split <;> simp [Descendant.Optional,put,ordinary,residual]

/-- The IAST scan consumes one or two characters per call and can
branch exponentially. The scope scan only descends into proper tails.
One selected form reaches a single nonrecursive loss pass. -/
theorem bounded (q : Request) : (derive.run q).length ≤ 1 := by
  have lim (xs : Stem) : (Descendant.realize (put q (choose q xs))).length ≤ 1 := by
    unfold Descendant.realize
    split
    · split
      · next _ alt =>
        have k := (FamilyNames.exactOptionalLoss.iff_spec _).mp alt
        exact (fixed_loss q xs ⟨k.1,k.2.1⟩ k.2.2.1).elim
      · simp
    · simp
  have size : (derive.outputs q).length = (derive.run q).length := List.length_map Prod.snd
  rw [← size,derive,Pass.outputs_chain]
  simp only [Pass.outputs,issue,select]
  split
  · cases (Phonemes.readIAST q.family.stem).head? with
    | none => simp
    | some xs => simpa [Pass.outputs,Descendant.loss] using lim xs
  · simp

theorem exactly_one (q : Request) : (derive.run q).length = 1 ↔ Scope q := by
  rw [← productive,← List.length_pos_iff]
  have h := bounded q
  omega

/-- The focused branch can only be displaced in the larger competition
by a distinct, actually selected higher-tier form. The displacing tier
is exhibited even when several higher-tier forms co-occur. -/
theorem compare_full (q : Request) (a : Form) (h : a ∈ select q) :
    a ∈ Descendant.select q ∨
      (¬Clan q ∧ ∃ b, b ≠ a ∧ b ∈ Descendant.select q ∧
        (Descendant.Ranked q b ∨ (¬Edited q ∧ Descendant.Named q b))) := by
  obtain ⟨⟨r,_⟩,w⟩ := (selection_exact ..).mp h
  have yes {b : Form} (h : Descendant.Wins q b) := (Descendant.selected ..).mpr ⟨r.1,h⟩
  by_cases got : a ∈ Descendant.select q
  · exact .inl got
  have no {b : Form} (m : b ∈ Descendant.select q) : b ≠ a := by
    intro he
    exact got (he ▸ m)
  rcases w with ⟨c,rfl⟩ | ⟨nc,w⟩
  · exact (got (yes (.inl (.inr (.inl c))))).elim
  refine .inr ⟨nc,?_⟩
  by_cases hr : ∃ b, Descendant.Ranked q b
  · obtain ⟨b,k⟩ := hr
    have hm := yes (.inl k)
    exact ⟨b,no hm,hm,.inl k⟩
  rcases w with ⟨e,rfl⟩ | ⟨ne,w⟩
  · exact (got (yes (.inr ⟨hr,.inl (.inr (.inl e))⟩))).elim
  by_cases hn : ∃ b, Descendant.Named q b
  · obtain ⟨b,k⟩ := hn
    have hm := yes (.inr ⟨hr,.inl k⟩)
    exact ⟨b,no hm,hm,.inr ⟨ne,k⟩⟩
  apply False.elim
  apply got
  apply yes
  refine .inr ⟨hr,.inr ⟨hn,?_⟩⟩
  have active : Ordinary q ↔ ∃ p, q.family.stem.toList = p ++ ['a'] := by
    simp [Ordinary,FamilyNames.shortReading,Descendant.ask,ordinary,FamilyNames.Offer,
      FamilyNames.attach,FeminineDerivations.Descent.atBase,r.1]
  rcases w with ⟨o,h⟩ | ⟨o,h⟩
  · exact .inl ⟨active.mp o,h⟩
  · exact .inr ⟨mt active.mpr o,h⟩

private def sample (s : String) (g : FamilyNames.Grade := .gotra) : Request :=
  { family := {stem := s, grade := g} }

private def result (s : String) (a : B068.Affix) (g : FamilyNames.Grade := .gotra) : Word :=
  ⟨1,s,[⟨g,.known a⟩]⟩

/-- Identical final syllables, different scopes. Dropping the gotra
reading of the same lexeme independently removes the phak override. -/
theorem contrast :
    derive.outputs (sample "naḍa") = [result "naḍa" .phak] ∧
    derive.outputs (sample "sūtranaḍa") = [result "sūtranaḍa" .«iñ»] ∧
    derive.outputs (sample "naḍa" .immediate) = [result "naḍa" .«iñ» .immediate] :=
  ⟨rfl,rfl,rfl⟩

theorem quantity_and_replacement :
    derive.outputs (sample "dakṣa") = [result "dakṣa" .«iñ»] ∧
    derive.outputs (sample "kīlālapā") = [result "kīlālapā" .«aṇ»] ∧
    derive.outputs (sample "sudhātṛ") = [result "sudhātak" .«iñ»] ∧
    derive.outputs (sample "a") = [result "a" .«iñ»] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem clan_controls :
    derive.outputs {sample "raṇa" with special := .vasistha} = [result "raṇa" .phak] ∧
    derive.outputs {sample "raṇa" with special := .vrsagana} = [result "raṇa" .«iñ»] ∧
    derive.outputs {sample "kṛṣṇa" with family.brahmin := true} = [result "kṛṣṇa" .phak] ∧
    derive.outputs (sample "kṛṣṇa") = [result "kṛṣṇa" .«iñ»] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    derive.outputs {sample "naḍa" with family.governor := 3} = [] ∧
    derive.outputs {sample "naḍa" with family.sense := .possession} = [] ∧
    derive.outputs (sample "naḍa!") = [] ∧ derive.outputs (sample "") = [] ∧
    derive.outputs (sample "kroṣṭu") = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.SpanChoice
