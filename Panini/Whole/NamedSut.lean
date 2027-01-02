import Panini.Whole.FriendStem
import Panini.Whole.Pass
import Panini.Whole.LexPitch
import Panini.Certified.ActionNouns
import Panini.Certified.RootGrades
import Panini.Certified.VerbAlternation
import Panini.Certified.AccentBases
import Panini.Certified.Consonants
import Panini.Certified.StemEndings
import Panini.Certified.VowelJunctions

/-!
# Lexical suṭ and the open candra construction

The input locates a lexical split in saṃhitā and supplies the reading,
history and, for candra, the compound analysis. The generator returns the position in
**phones**, the intermediate with independent s, and the realized IAST
stem. It computes the form once even when two prescriptions coincide.
This is the language of these insertions only. A rejection leaves other
analyses open. For 148–150, including the optional bird, see LexPitch.

Follow the Kāśikā readings documented in Certified.AccentBases on
143–147 and 151–156 and the placement discussion in
Certified.VowelJunctions on 135. For k the lexical split designates the
locus of the ordinary detached augment. For t, p and c the particular
nipātana supplies its own locus. For 154 take the first interpretation,
with ini added to the bamboo stem in the ascetic use. The bha treatment
before this vocalic taddhita and the residue in are fixed. See
Certified.StemEndings on 6.4.148, and Batch.B130 on the two readings.
The inserted dental before c is tested against the actual next sound
as in Certified.Consonants on 8.4.40. The two retroflex prescriptions
are lexical here. No general ṣatva, inflection or intervening aṭ or
reduplicant is modeled.

The adjacent accent section is a separate derivation of two action
nouns in SLP1. It tests 159 on the result of grading, with 158 for
realization. The two kṛṣ entries preserve different class histories.
See the local source notes at the start of that section.

https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
-/

namespace Panini.Whole.NamedSut
open Batch Certified
open B126 (Phone Form)
open AccentBases (Denotation History Register)

inductive Onset where
  | t | p | c | k
  deriving DecidableEq

def Onset.sound : Onset → Sound
  | .t => .t | .p => .p | .c => .c | .k => .k

def Onset.letter : Onset → Char
  | .t => 't' | .p => 'p' | .c => 'c' | .k => 'k'

structure Input where
  left : Form
  onset : Onset
  tail : Form
  gloss : Denotation
  history : History := .other
  /-- The split is before the last member of a candra compound. -/
  candraCompound : Bool := false
  register : Register := .ordinary
  connected : Bool := true

def Input.right (x : Input) : Form := .p x.onset.sound :: x.tail
def Input.l (x : Input) := FriendStem.spell x.left
def Input.r (x : Input) := String.mk (x.onset.letter :: (FriendStem.spell x.tail).toList)
def Input.codes (x : Input) := x.left.map FriendStem.slp

theorem right_spelling (x : Input) : x.r = FriendStem.spell x.right := by
  unfold Input.r Input.right
  have e (a : Phone) (as : Form) :
      FriendStem.spell (a :: as) = FriendStem.spell [a] ++ FriendStem.spell as := by
    unfold FriendStem.spell
    rw [← Grammar.Phonemes.spell_append]
    rfl
  rw [e]
  cases x.onset <;> rfl

structure Trace where
  index : Nat
  raw : Form
  deriving DecidableEq

def draft (x : Input) : Trace := ⟨x.left.length,x.left ++ .p .s :: x.right⟩

def AtSplit (x : Input) (t : Trace) :=
  x.connected = true ∧ t.index = x.left.length ∧
  t.raw = x.left ++ [.p .s,.p x.onset.sound] ++ x.tail

/-- Only the fields used by the placement heading concern this
application. The lexical rules supply their own licensing conditions. -/
def site (x : Input) (n : Nat) (t : Trace) : VowelJunctions.Placement :=
  ⟨⟨6,1,n⟩,
   {preverb := none, pre := x.left, verb := .other, root := x.right,
    senses := [], connected := x.connected, pos := t.index, out := t.raw},.«ṭ»,.detached⟩

def position (x : Input) (n : Nat) (t : Trace) :=
  if x.onset == .k then VowelJunctions.place (site x n t)
  else x.connected && t == draft x

theorem position_iff (x : Input) (n : Nat) (t : Trace)
    (lo : 136 ≤ n) (hi : n < 158) :
    position x n t = true ↔ AtSplit x t := by
  unfold position
  split
  · rename_i h
    rw [VowelJunctions.exactPlacement.iff_spec]
    simp [VowelJunctions.Placed,AtSplit,site,lo,hi,Input.right,beq_iff_eq.mp h,Onset.sound]
  · cases t
    simp [AtSplit,draft,Input.right]

/-! The outward form. Handling ini only at ma + kara ensures that an
unrelated denotation on a mantra input cannot truncate candra. -/

def palatal (x : Input) :=
  Consonants.runPal ⟨.s,x.onset.sound,false,.internal,false,.«ś»⟩

theorem contact (x : Input) : palatal x = true ↔ x.r.toList.head? = some 'c' := by
  rw [palatal,Consonants.exactPalatal.iff_spec]
  have row : Consonants.matchesRow .palatal .s .«ś» := by
    simp [Consonants.matchesRow,List.zip]
  unfold Input.r
  cases x.onset <;>
    simp [Consonants.palSpec,Consonants.veto44,Onset.sound,Onset.letter,row]

def ini (w : String) :=
  let before := w.toList.dropLast
  let q : StemEndings.Junction :=
    ⟨true,before,w.toList.getLast?.getD ' ',{exposed := ['i','n']},before⟩
  if StemEndings.elideAI q then String.mk (q.out ++ q.following.exposed)
  else w ++ "in"

theorem ascetic : ini "maskara" = "maskarin" := by
  simp only [ini,StemEndings.exactAI.iff_spec]
  rw [if_pos ⟨.inr trivial,trivial,.inl rfl,trivial⟩]
  rfl

def written (x : Input) :=
  let middle := if palatal x then "ś" else
    if ["go","ago","prati"].contains x.l then "ṣ" else "s"
  let stem := x.l ++ middle ++ x.r
  if x.l == "ma" && x.r == "kara" && x.gloss == .mendicant then ini stem else stem

def entry (x : Input) (w : String) : AccentBases.Lex :=
  ⟨x.l,x.r,x.gloss,w,x.history⟩

/-- A lexical and a mantra license can both hold. Keep these tests
separate until both have considered the original boundary. -/
def named (x : Input) (t : Trace) (w : String) :=
  let q := entry x w
  (AccentBases.herb q && position x 143 t) ||
  (AccentBases.sequence q && position x 144 t) ||
  (AccentBases.cattle q && position x 145 t) ||
  (AccentBases.support q && position x 146 t) ||
  (AccentBases.wonder q && position x 147 t) ||
  (AccentBases.attendant q && position x 152 t) ||
  (AccentBases.sages q && position x 153 t) ||
  (AccentBases.bamboo q && position x 154 t) ||
  (AccentBases.cities q && position x 155 t) ||
  (AccentBases.tree q && position x 156 t)

def Pair (x : Input) (l r : String) := x.l = l ∧ x.r = r

def Named (x : Input) (w : String) :=
  (Pair x "ku" "tumburu" ∧ (x.gloss = .herbSpecies ∨ x.gloss = .fruitsOfSpecies) ∧
    w = "kustumburu") ∨
  (Pair x "apara" "para" ∧ x.history = .dvandva ∧ x.gloss = .continuousAction ∧
    w = "aparaspara") ∨
  (Pair x "go" "pada" ∧ (x.gloss = .cattleFrequent ∨ x.gloss = .measure) ∧
    w = "goṣpada") ∨
  (Pair x "ago" "pada" ∧ (x.gloss = .cattleAbsent ∨ x.gloss = .cattleImpossible) ∧
    w = "agoṣpada") ∨
  (Pair x "ā" "pada" ∧ x.gloss = .subsistence ∧ w = "āspada") ∨
  (Pair x "ā" "carya" ∧ x.history = .carYat ∧ x.gloss = .wonder ∧ w = "āścarya") ∨
  (Pair x "prati" "kaśa" ∧ x.history = .kashAc ∧ w = "pratiṣkaśa") ∨
  (Pair x "pra" "kaṇva" ∧ x.gloss = .sage ∧ w = "praskaṇva") ∨
  (Pair x "hari" "candra" ∧ x.gloss = .sage ∧ w = "hariścandra") ∨
  (Pair x "ma" "kara" ∧ ((x.gloss = .bamboo ∧ w = "maskara") ∨
    (x.gloss = .mendicant ∧ w = "maskarin"))) ∨
  (Pair x "kā" "tīra" ∧ x.gloss = .city ∧ w = "kāstīra") ∨
  (Pair x "aja" "tunda" ∧ x.gloss = .city ∧ w = "ajastunda") ∨
  (Pair x "kāra" "kara" ∧ x.history = .makeTa ∧ x.gloss = .tree ∧ w = "kāraskara")

-- connects: Panini.Certified.VowelJunctions | Panini.Certified.AccentBases | named_iff | The lexical readings with k use the exact detached placement at the same split as their named stem.
theorem named_iff (x : Input) (t : Trace) (w : String) :
    named x t w = true ↔ Named x w ∧ AtSplit x t := by
  simp (disch := decide) only [named,Bool.or_eq_true,Bool.and_eq_true,
    AccentBases.exactHerb.iff_spec,AccentBases.exactSequence.iff_spec,
    AccentBases.exactCattle.iff_spec,AccentBases.exactSupport.iff_spec,
    AccentBases.exactWonder.iff_spec,AccentBases.exactAttendant.iff_spec,
    AccentBases.exactSages.iff_spec,AccentBases.exactBamboo.iff_spec,
    AccentBases.exactCities.iff_spec,AccentBases.exactTree.iff_spec,
    position_iff,or_and_right,
    AccentBases.Herb,AccentBases.Sequence,AccentBases.Cattle,AccentBases.Support,
    AccentBases.Wonder,AccentBases.Attendant,AccentBases.Sages,AccentBases.Bamboo,
    AccentBases.Cities,AccentBases.Tree,AccentBases.At,entry,Named,Pair,or_assoc]

-- connects: Panini.Certified.Consonants | Panini.Certified.StemEndings | realization | Every dictionary spelling is recovered by the common contact test and the ascetic alone needs the additional final-vowel edit.
theorem realization {x : Input} {w : String} (h : Named x w) : written x = w := by
  rcases h with
    ⟨⟨l,r⟩,_,rfl⟩|⟨⟨l,r⟩,_,_,rfl⟩|⟨⟨l,r⟩,_,rfl⟩|⟨⟨l,r⟩,_,rfl⟩|
    ⟨⟨l,r⟩,_,rfl⟩|⟨⟨l,r⟩,_,_,rfl⟩|⟨⟨l,r⟩,_,rfl⟩|⟨⟨l,r⟩,_,rfl⟩|
    ⟨⟨l,r⟩,_,rfl⟩|⟨⟨l,r⟩,⟨g,rfl⟩|⟨g,rfl⟩⟩|⟨⟨l,r⟩,_,rfl⟩|⟨⟨l,r⟩,_,rfl⟩|
    ⟨⟨l,r⟩,_,_,rfl⟩
  all_goals simp only [written,contact,l,r]
  all_goals try rfl
  · rw [g]
    rfl
  · exact (if_pos (by rw [g]; rfl)).trans ascetic

def Short (x : Input) := ∃ pre v, x.left = pre ++ [v] ∧ v.short = true

theorem short_iff (x : Input) :
    (∃ pre v, x.codes = pre ++ [v] ∧ v ∈ "aiufx".toList) ↔ Short x := by
  have code (v : Phone) : B131.isShort (FriendStem.slp v) = v.short := by
    cases v with
    | p z => cases z <;> decide
    | _ => decide
  rw [← AccentBases.endsShort,Input.codes,List.getLast?_map]
  have e : Short x ↔ ∃ v, x.left.getLast? = some v ∧ v.short = true := by
    simp only [List.getLast?_eq_some_iff,Short]
    constructor
    · rintro ⟨p,v,h,k⟩
      exact ⟨v,⟨p,h⟩,k⟩
    · rintro ⟨v,⟨p,h⟩,k⟩
      exact ⟨p,v,h,k⟩
  rw [e]
  cases x.left.getLast? <;> simp [code]

/-- The right key is the fixed string candra in either alphabet.
Only the open preceding member requires SLP1 for the short-vowel test. -/
def chant (x : Input) : AccentBases.Candra :=
  ⟨x.codes,x.r,x.candraCompound,x.register,
    x.codes ++ (if palatal x then 'S' else 's') :: x.r.toList⟩

def Mantra (x : Input) :=
  x.candraCompound = true ∧ x.register = .mantra ∧ x.r = "candra" ∧ Short x

-- connects: Panini.Certified.AccentBases | Panini.Certified.Consonants | chant_iff | The mantra prescription and the contact of inserted s with the actual onset agree for every short final phone.
theorem chant_iff (x : Input) :
    AccentBases.moon (chant x) = true ↔ Mantra x := by
  rw [AccentBases.exactMoon.iff_spec]
  simp only [AccentBases.Moon,chant,short_iff,Mantra,contact]
  by_cases e : x.r = "candra"
  · simp [e,show "candra".toList.head? = some 'c' by rfl,
      show 'S' :: "candra".toList = "Scandra".toList by rfl]
  · simp [e]

theorem moon_form {x : Input} (m : Mantra x) :
    written x = x.l ++ "ścandra" := by
  simp [written,contact,m.2.2.1,show "candra".toList.head? = some 'c' by rfl,
    String.append_assoc]

def Reading (x : Input) (w : String) :=
  Named x w ∨ (Mantra x ∧ w = x.l ++ "ścandra")

theorem determined {x : Input} {w : String} (h : Reading x w) : written x = w := by
  rcases h with q|⟨m,rfl⟩
  · exact realization q
  · exact moon_form m

def run (x : Input) : List (Trace × String) :=
  let t := draft x
  let w := written x
  if named x t w || (AccentBases.moon (chant x) && position x 151 t)
  then [(t,w)] else []

def Derives (x : Input) (t : Trace) (w : String) := AtSplit x t ∧ Reading x w

-- connects: Panini.Certified.AccentBases | Panini.Certified.StemEndings | sound_complete | The prescribed ascetic reading and the bamboo reading diverge after the same insertion.
-- connects: Panini.Certified.AccentBases | Panini.Certified.VowelJunctions | sound_complete | Check the source and position on all k junctions, keeping one raw s even where two licenses coincide before c.
theorem sound_complete (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Derives x t w := by
  simp only [run,Bool.or_eq_true,Bool.and_eq_true,named_iff,chant_iff,
    position_iff x 151 _ (by decide) (by decide),List.mem_ite_nil_right,
    List.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨(⟨n,a⟩|⟨m,a⟩),rfl,rfl⟩
    · exact ⟨a,.inl n⟩
    · exact ⟨a,.inr ⟨m,moon_form m⟩⟩
  · rintro ⟨a,h⟩
    have e : t = draft x := by
      rcases t with ⟨i,u⟩
      simpa [AtSplit,draft,Input.right,a.1] using a
    subst t
    refine ⟨?_,rfl,(determined h).symm⟩
    rw [determined h]
    exact h.imp (fun n => ⟨n,a⟩) (fun m => ⟨m.1,a⟩)

def Accept (x : Input) := x.connected = true ∧ ((∃ w, Named x w) ∨ Mantra x)

theorem progress (x : Input) : Accept x ↔ ∃ t w, Derives x t w := by
  constructor
  · rintro ⟨c,h⟩
    have p : AtSplit x (draft x) := by simp [AtSplit,draft,Input.right,c]
    rcases h with ⟨w,n⟩|m
    · exact ⟨_,w,p,.inl n⟩
    · exact ⟨_,_,p,.inr ⟨m,rfl⟩⟩
  · rintro ⟨t,w,a,h⟩
    exact ⟨a.1,h.imp (fun n => ⟨w,n⟩) (·.1)⟩

def grammar : Pass Input Trace String := ⟨Accept,Derives,run,sound_complete,progress⟩

/-- The common domain of the two tests is determined even if the
speaker supplies no information about the other lexical histories. -/
theorem overlap (x : Input) (t : Trace) (w : String) :
    named x t w = true ∧ AccentBases.moon (chant x) = true ↔
      AtSplit x t ∧ Mantra x ∧ x.l = "hari" ∧ x.gloss = .sage ∧ w = "hariścandra" := by
  rw [named_iff,chant_iff]
  by_cases h : Mantra x
  · simp [Named,Pair,h,h.2.2.1,and_comm,and_left_comm,and_assoc]
  · simp [h]

theorem single {x : Input} {t : Trace} {w : String} (h : Derives x t w) :
    run x = [(t,w)] := by
  have m := (sound_complete x t w).mpr h
  simp only [run] at m ⊢
  split
  · rename_i h
    rw [if_pos h,List.mem_singleton] at m
    rw [m]
  · rename_i h
    simp [h] at m

def candra (l : Form) : Input :=
  {left := l,onset := .c,tail := [.p .a,.p .n,.p .d,.p .r,.p .a],
   gloss := .other,candraCompound := true,register := .mantra}

def seer := {candra [.p .h,.p .a,.p .r,.p .i] with gloss := .sage}
def reed : Input := {left := [.p .m,.p .a],onset := .k,tail := [.p .a,.p .r,.p .a],gloss := .bamboo}
def wonder : Input :=
  {left := [.aa],onset := .c,tail := [.p .a,.p .r,.p .y,.p .a],gloss := .wonder,history := .carYat}
def cattle : Input :=
  {left := [.p .g,.p .o],onset := .p,tail := [.p .a,.p .d,.p .a],gloss := .measure}
def botanical : Input :=
  {left := [.p .k,.p .u],onset := .t,tail := [.p .u,.p .m,.p .b,.p .u,.p .r,.p .u],
   gloss := .fruitsOfSpecies}

theorem examples :
    named seer (draft seer) "hariścandra" = true ∧
    AccentBases.moon (chant seer) = true ∧
    grammar.outputs seer = ["hariścandra"] ∧
    grammar.outputs {seer with register := .ordinary} = ["hariścandra"] ∧
    grammar.outputs (candra [.p .s,.p .u]) = ["suścandra"] ∧
    grammar.outputs reed = ["maskara"] ∧
    grammar.outputs {reed with gloss := .mendicant} = ["maskarin"] ∧
    grammar.outputs wonder = ["āścarya"] ∧
    grammar.outputs cattle = ["goṣpada"] ∧
    grammar.outputs botanical = ["kustumburu"] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- On the negative cattle reading a belongs to the left member.
The intermediate shows where s was introduced before lexical ṣ. -/
theorem negative_land :
    run {cattle with left := [.p .a,.p .g,.p .o],gloss := .cattleImpossible} =
      [(⟨3,[.p .a,.p .g,.p .o,.p .s,.p .p,.p .a,.p .d,.p .a]⟩,"agoṣpada")] := rfl

theorem controls :
    run {seer with register := .ordinary,gloss := .other} = [] ∧
    run {seer with connected := false} = [] ∧
    run (candra [.p .s,.uu]) = [] ∧
    run (candra [.p .s,.p .ai]) = [] ∧
    run {candra [.p .s,.p .u] with candraCompound := false} = [] ∧
    run {reed with connected := false} = [] ∧
    run {wonder with history := .other} = [] ∧
    run {cattle with gloss := .footprint} = [] ∧
    run {botanical with gloss := .disparagement} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-!
## The ā of pāka and the two classes of kṛṣ

Compare the Kāśikā readings in Certified.AccentBases at 159 and
Batch.B130.karshaAndPaka. These are simple, unprefixed, nonfeminine
action nouns in the ordinary ghañ grant of 3.3.18. The ñ and gh
markers and residue a are fixed. The two analyses apply 7.2.116
(see the pac example in Certified.VerbAlternation) or 7.3.86, then
check the final consonant under 7.3.52 in Certified.RootGrades.
A missing accent proposal here leaves a successful derivation open
to other accent rules. We do not resolve the subsequent competition.
-/

inductive Radical where
  | pac | krs
  deriving DecidableEq

def Radical.initial : Radical → Char
  | .pac => 'p' | .krs => 'k'

def Radical.vowel : Radical → Char
  | .pac => 'a' | .krs => 'f'

def Radical.last : Radical → Char
  | .pac => 'c' | .krs => 'z'

def Radical.key (r : Radical) := String.mk [r.initial,r.vowel,r.last]
def Radical.name : Radical → String
  | .pac => "pac" | .krs => "kṛṣ"

def trial (r : Radical) (change : Char → List Char) : VerbAlternation.Site :=
  {left := [r.initial],trial := r.vowel,right := [r.last],
   a := {cls := .ardha,text := ['a'],marks := [.ny]},
   out := r.initial :: (change r.vowel ++ [r.last])}

def penult (r : Radical) := VerbAlternation.penultRun (trial r VerbAlternation.vrddhi)
def internal (r : Radical) := VerbAlternation.internalRun (trial r B175.guna)

theorem penult_iff (r : Radical) : penult r = true ↔ r = .pac := by
  rw [penult,VerbAlternation.exactPenult.iff_spec]
  cases r <;> simp [VerbAlternation.Penult,VerbAlternation.Marked,trial,
    Radical.vowel,VerbAlternation.vrddhi]

theorem internal_iff (r : Radical) : internal r = true ↔ r = .krs := by
  rw [internal,VerbAlternation.exactInternal.iff_spec]
  cases r with
  | pac =>
    refine iff_of_false (fun h => ?_) (by decide)
    rcases h.2.1 with l|z
    · have a := l.1
      simp [trial,Radical.vowel] at a
    · exact Bool.false_ne_true z.1
  | krs =>
    refine iff_of_true ⟨⟨.inr rfl,by decide,by decide,by decide,by decide⟩,
      .inl ⟨.inr (.inr (.inl rfl)),'z',by decide,rfl⟩,
      ['a','r'],.inr (.inr (.inl ⟨.inl rfl,rfl⟩)),rfl⟩ rfl

def graded (r : Radical) :=
  if penult r then (trial r VerbAlternation.vrddhi).out
  else if internal r then (trial r B175.guna).out else r.key.toList

theorem grade_eq (r : Radical) :
    graded r = (if r = .pac then "pAc".toList else "karz".toList) := by
  simp only [graded,penult_iff,internal_iff]
  cases r <;> rfl

def velar (chars : List Char) : RootGrades.Edge :=
  let c := chars.getLast?.getD ' '
  ⟨chars.dropLast,c,.ghan,chars.dropLast ++ [B173.velar c]⟩

def base (r : Radical) :=
  let q := velar (graded r)
  String.mk (if RootGrades.velarRun q then q.result else graded r)

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.RootGrades | base_eq | The graded penult survives the ghañ velar change on c while ṣ is untouched.
theorem base_eq (r : Radical) :
    base r = if r = .pac then "pAk" else "karz" := by
  simp only [base,grade_eq]
  cases r
  · have h : RootGrades.Velar (velar "pAc".toList) := ⟨.inl rfl,.inl ⟨rfl,rfl⟩⟩
    rw [if_pos rfl,if_pos ((RootGrades.exactVelar.iff_spec _).mpr h)]
    rfl
  · have h : ¬ RootGrades.Velar (velar "karz".toList) := by
      rintro ⟨_,⟨e,_⟩|⟨e,_⟩⟩
      · exact (by decide : 'z' ≠ 'c') e
      · exact (by decide : 'z' ≠ 'j') e
    simp only [reduceCtorEq,if_false]
    rw [if_neg (mt (RootGrades.exactVelar.iff_spec _).mp h)]
    rfl

structure Event where
  root : Radical
  gana : Nat
  meaning : ActionNouns.Meaning := .action
  radicalTone : B130.Tone := .udatta
  affixTone : B130.Tone := .anudatta

def issue (x : Event) : ActionNouns.Query :=
  ⟨{key := x.root.name,sounds := x.root.name,meaning := x.meaning},[],x.root.name,.ghan⟩

def grant (x : Event) :=
  (x.gana == 1 || (x.root == .krs && x.gana == 6)) && ActionNouns.action (issue x)

theorem grant_iff (x : Event) :
    grant x = true ↔ (x.gana = 1 ∨ (x.root = .krs ∧ x.gana = 6)) ∧ x.meaning = .action := by
  simp [grant,ActionNouns.exactAction.iff_spec,ActionNouns.Event,
    ActionNouns.Gives,ActionNouns.Result,issue]

/-- Both bases have one vowel. The placement and its verification
work on an arbitrarily long immediate base ending before the affix a. -/
def previous (x : Event) (b : String) := (B131.nuclei b).map (·,x.radicalTone)

def tier (x : Event) (b : String) : List B130.Seat :=
  let pre := previous x b
  B130.place .acute pre.length (pre ++ [('a',x.affixTone)])

def probe (x : Event) (b : String) : AccentBases.Ask :=
  ⟨{base := b,ending := "a",key := x.root.key,gana := x.gana,suffix := .ghan},
   (tier x b).map AccentBases.readTone⟩

theorem tier_eq (x : Event) (b : String) :
    tier x b = (previous x b).map B130.lower ++ [('a',.udatta)] :=
  LexPitch.lower_at_end _ ('a',x.affixTone)

theorem last_acute (x : Event) (b : String) : AccentBases.Ult (probe x b) := by
  have count : (previous x b).length = B132.nuclei b := by
    rw [previous,List.length_map]
    rfl
  simp only [AccentBases.Ult,AccentBases.Peak,AccentBases.size,probe,
    tier_eq,List.map_append,AccentBases.lowered,count,
    show B132.nuclei "a" = 1 by rfl]
  refine ⟨by omega,?_⟩
  simp only [Nat.add_sub_cancel,Nat.add_sub_cancel_left,Nat.sub_self]
  rfl

-- connects: Panini.Whole.LexPitch | Panini.Certified.AccentBases | final_iff | Apply the clearing operation to the generated vowel tier and test the resulting complete pattern against 159.
theorem final_iff (x : Event) (b : String) :
    AccentBases.ghan (probe x b) = true ↔
      (x.root = .krs ∧ x.gana = 1) ∨ 'A' ∈ b.toList := by
  rw [AccentBases.exactGhan.iff_spec,AccentBases.Ghan,and_iff_left (last_acute x b)]
  have k (r : Radical) : r.key = "kfz" ↔ r = .krs := by cases r <;> decide
  simp only [probe,k,true_and]

abbrev Result := String × Option (List B130.Seat)

def deriveEvent (x : Event) : Option Result :=
  if grant x then
    let b := base x.root
    some (b ++ "a",if AccentBases.ghan (probe x b) then some (tier x b) else none)
  else none

def EventResult (x : Event) (o : Result) :=
  x.meaning = .action ∧
  ((x.root = .pac ∧ x.gana = 1 ∧ o = ("pAka",some [('A',.anudatta),('a',.udatta)])) ∨
   (x.root = .krs ∧ x.gana = 1 ∧ o = ("karza",some [('a',.anudatta),('a',.udatta)])) ∨
   (x.root = .krs ∧ x.gana = 6 ∧ o = ("karza",none)))

-- connects: Panini.Certified.ActionNouns | Panini.Certified.AccentBases | event_iff | Retain the ghañ action noun even where the class prevents a final pitch proposal.
-- connects: Panini.Certified.VerbAlternation | Panini.Certified.AccentBases | event_iff | The grade supplies the long vowel tested by the accent rule while the two guṇa outputs are distinguished by class.
theorem event_iff (x : Event) (o : Result) :
    deriveEvent x = some o ↔ EventResult x o := by
  simp only [deriveEvent,grant_iff,base_eq,final_iff,tier_eq,EventResult]
  have pa : ((previous x "pAk").map B130.lower) = [('A',.anudatta)] := rfl
  have ka : ((previous x "karz").map B130.lower) = [('a',.anudatta)] := rfl
  have long : 'A' ∈ "pAk".toList := by decide
  have short : 'A' ∉ "karz".toList := by decide
  cases x.root <;> by_cases g : x.gana = 1 <;>
    simp [pa,ka,short,long,g,eq_comm (b := o)]
  simp only [and_assoc,and_left_comm]


def cooking : Event :=
  {root := .pac,gana := 1,radicalTone := .svarita,affixTone := .udatta}

theorem event_cases :
    AccentBases.ghan (probe cooking "pac") = false ∧
    AccentBases.ghan (probe cooking (base cooking.root)) = true ∧
    deriveEvent cooking = some ("pAka",some [('A',.anudatta),('a',.udatta)]) ∧
    deriveEvent {cooking with root := .krs} =
      some ("karza",some [('a',.anudatta),('a',.udatta)]) ∧
    deriveEvent {cooking with root := .krs,gana := 6} = some ("karza",none) ∧
    deriveEvent {cooking with meaning := .other} = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.NamedSut
