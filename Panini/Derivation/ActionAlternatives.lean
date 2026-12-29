import Panini.Derivation.Nominalizer
import Panini.Batch.B125
import Panini.Batch.B128
import Panini.Batch.B172
import Panini.Batch.B175
import Panini.Grammar.Paradigm
import Panini.Grammar.VowelJunction

/-!
# Ap and ghañ on a small lexicon of actions and names

The Kāśikā on 3.3.62–75 gives short and long forms with two different
explanations. The optional ap of 62–65 leaves ghañ available. Beginning
with nityam in 66 the special short form can be compulsory. In 74 the
vowel is even strengthened in a form with ap. We recover readings from
unaccented IAST stems, and test the cited masculine nominatives at pause.

The input supplies analysed senses in the domain of 3.3.18–19. Each
constructor fixes a root and the relevant lexical alternatives. Empty
output marks a query outside this comparison. We do not infer that
another stem cannot be made elsewhere in the grammar. No pervasion
reading, competing affixes outside ap and ghañ, Vedic forms or general
compound and preverb sandhi. We use the single boundary spellings saṃy,
samm and unm. Bare and ni with kvaṇ admit either instrument context.
For glaha we take the grah analysis, leaving the separate root glah aside.

Kāśikā on the whole passage and the individual examples
* https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/तृतीयः_पादः
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.63.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.65.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.67.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.69.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.70.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.71.htm
-/

namespace Panini.Derivation.ActionAlternatives

open Batch Grammar
open Nominalizer (Suffix)

inductive Root where
  | svan | has | yam | gad | nad | path | kvan | pan | mad | aj | grah | sr | hve
  deriving DecidableEq, Repr

inductive Initial where
  | bare | ni | pra
  deriving DecidableEq, Repr

def Initial.early : Initial → B051.Preverb
  | .bare => .bare | .ni => .ni | .pra => .pra

inductive Goods where
  | radish | greens
  deriving DecidableEq, Repr

def Goods.text : Goods → String
  | .radish => "mūlaka" | .greens => "śāka"

inductive Member where
  | learning | wealth | family | pra | sam | ud
  deriving DecidableEq, Repr

def Member.left : Member → B052.MadLeft
  | .learning => .nominal "vidyā"
  | .wealth => .nominal "dhana"
  | .family => .nominal "kula"
  | .pra => .pra | .sam => .sam | .ud => .ud

/-- Measure names have a first member. With no goods, take the ordinary
action. Joy is the conventional lexical reading of 68. For aj compare
gathering with sam and driving with ud, for livestock or people.
For upa-sṛ the previous conceptions are those of the cow approached.
The parameter records whether at least one has already occurred. -/
inductive Reading where
  | svan (p : Initial)
  | has (p : Initial)
  | yam (p : B052.Preverb)
  | gad | nad | path
  | kvan (p : B052.Preverb) (vina : Bool)
  | pan (bundle : Option Goods)
  | mad (member : Member) (joy : Bool)
  | aj (p : B052.Preverb) (animals : Bool)
  | grah (dice : Bool)
  | sr (prior conception : Bool)
  | hve (p : B052.Preverb) (use : B052.CallUse)
  deriving DecidableEq, Repr

def Reading.root : Reading → Root
  | .svan _ => .svan | .has _ => .has | .yam _ => .yam
  | .gad => .gad | .nad => .nad | .path => .path
  | .kvan .. => .kvan | .pan _ => .pan | .mad .. => .mad
  | .aj .. => .aj | .grah _ => .grah | .sr .. => .sr | .hve .. => .hve

/-- Consider the five environments of 63 and pra as a contrast.
The vīṇā examples use only four preverb choices. -/
def forYam : B052.Preverb → Option B051.Preverb
  | .bare => some .bare | .ni => some .ni | .pra => some .pra
  | .sam => some .sam | .upa => some .upa | .vi => some .vi
  | _ => none

def forKvan (p : B052.Preverb) : Bool := [.bare, .ni, .pra, .ati].contains p

def ordered (r : B051.Root) (p : B051.Preverb) : List Suffix :=
  ((B051.choices r p .ordinary).filterMap Nominalizer.decode?).reverse

def decode (xs : List B052.Nominal) : List Suffix :=
  xs.filterMap fun x =>
    match x.affix with
    | .ap => some .ap | .ghanj => some .ghan | .ka => none

/-- Only suffix identities are taken from B052. All strings are rebuilt
below. B051 lists ghañ first on the optional roots, so put ap first
throughout for a uniform order without ranking the forms. -/
def select : Reading → List Suffix
  | .svan p => ordered .svan p.early
  | .has p => ordered .has p.early
  | .yam p => (forYam p).toList.flatMap (ordered .yam)
  | .gad => decode (B052.sounds .gad .ni false)
  | .nad => decode (B052.sounds .nad .ni false)
  | .path => decode (B052.sounds .paTh .ni false)
  | .kvan p v => if forKvan p then decode (B052.sounds .kvan p v) else []
  | .pan b => decode (B052.pan ((b.map Goods.text).getD "") b.isSome)
  | .mad m j => decode [B052.mad m.left j]
  | .aj p a => decode (B052.aj p a)
  | .grah d =>
    if d then Nominalizer.choices .bare .stake Nominalizer.patient
    else Nominalizer.choices .bare .ordinary B053.action
  | .sr prior aim => decode (B052.upaSr prior.toNat aim)
  | .hve p u => decode (B052.hve p u)

inductive Outcome where
  | optional | ap | ghan | outside
  deriving DecidableEq, Repr

def Outcome.list : Outcome → List Suffix
  | .optional => [.ap, .ghan]
  | .ap => [.ap] | .ghan => [.ghan] | .outside => []

def result : Reading → Outcome
  | .svan .pra => .ghan
  | .svan _ | .has .bare | .yam .bare | .yam .ni | .yam .sam
  | .yam .upa | .yam .vi | .gad | .nad | .path => .optional
  | .has _ | .yam .pra => .ghan
  | .kvan .bare _ | .kvan .ni _ => .optional
  | .kvan .pra v | .kvan .ati v => if v then .optional else .ghan
  | .pan none => .ghan
  | .pan (some _) => .ap
  | .mad .ud _ => .ghan
  | .mad .pra j | .mad .sam j => if j then .ap else .ghan
  | .mad _ _ => .ap
  | .aj .sam a | .aj .ud a => if a then .ap else .ghan
  | .grah _ | .sr false true => .ap
  | .hve .bare .action | .hve .ni .action | .hve .abhi .action
  | .hve .upa .action | .hve .vi .action
  | .hve .aa .battle | .hve .aa .wateringPlace => .ap
  | .hve .aa .action | .hve .pra .action => .ghan
  | _ => .outside

theorem selection (r : Reading) : select r = (result r).list := by
  cases r with
  | svan p | has p | yam p => cases p <;> rfl
  | kvan p v | aj p v => cases p <;> cases v <;> rfl
  | pan b => cases b <;> rfl
  | mad m j => cases m <;> cases j <;> rfl
  | grah d => cases d <;> rfl
  | sr p a => cases p <;> cases a <;> rfl
  | hve p u => cases p <;> cases u <;> rfl
  | _ => rfl

theorem suffix_iff (r : Reading) (s : Suffix) :
    s ∈ select r ↔ result r = .optional ∨
      (result r = .ap ∧ s = .ap) ∨ (result r = .ghan ∧ s = .ghan) := by
  rw [selection]
  cases result r <;> cases s <;> decide

/-! ## Reconstructing the stem

For a consonant-final root the last sound is one SLP1 code, including
the single W for ṭh. The lexical sample preserves the cited final j in
samāja and udāja. We do not try to settle palatal exceptions in general.
For hve the aorist and present are irrelevant. We use the ec-final root
and an affix without initial ś. The same ā-final stage feeds yuk for
ghañ and the v-to-u contraction for ap. The named trough has exceptional
vṛddhi by 74. Prefixes are attached outside these operations.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.45.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.33.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.108.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
-/

def left : Reading → String
  | .svan .bare | .has .bare | .grah _ => ""
  | .svan .ni | .has .ni | .gad | .nad | .path => "ni"
  | .svan .pra | .has .pra => "pra"
  | .yam .sam => "saṃ"
  | .yam p | .kvan p _ | .aj p _ | .hve p _ => p.text
  | .pan b => (b.map Goods.text).getD ""
  | .mad m _ => match m.left with
    | .nominal name => name
    | .pra => "pra" | .sam => "sam" | .ud => "un"
  | .sr .. => "upa"

def consonant : Reading → List Char
  | .svan _ => "svan".toList
  | .has _ => "has".toList
  | .yam _ => "yam".toList
  | .gad => "gad".toList
  | .nad => "nad".toList
  | .path => "paW".toList
  | .kvan .. => "kvaR".toList
  | .pan _ => "paR".toList
  | .mad .. => "mad".toList
  | .aj .. => "aj".toList
  | .grah d => Nominalizer.base d
  | .sr .. | .hve .. => []

def printSounds (cs : List Char) : String :=
  String.join (cs.map fun
    | 'A' => "ā" | 'W' => "ṭh" | 'R' => "ṇ" | c => String.singleton c)

def shortGrade (xs : List Char) : List Char :=
  B175.regular xs .simple {kind := .ardha, first := 'a', pit := true}

/-- For ap we use the same ec condition as for ghañ. The helper's
non-śit ghañ argument tests only that environment. -/
def longA : List (List Char) :=
  let x : B125.Stem := ⟨"hv","e",""⟩
  ((B125.lexicalA x .ghan).apply x x.longA).map fun form =>
    form.spell.toList.map fun c => if c == 'ā' then 'A' else c

def contracted (cs : List Char) : List Char :=
  match cs with
  | ['h','v',c] => 'h' :: B128.samprasarana .v .root c []
  | _ => []

def call (trough : Bool) (s : Suffix) : List String :=
  longA.flatMap fun cs =>
    match s with
    | .ghan =>
      (B172.forms (String.mk cs) .GaY).map fun b => printSounds (b.toList ++ s.visible)
    | .ap =>
      let hu := contracted cs
      let stem := if trough then hu.dropLast ++ B170.grade (hu.getLast?.getD ' ')
                  else shortGrade hu
      match stem, s.visible with
      | ['h','o'], ['a'] => VowelJunction.surfaces "h" .internal false .o .a ""
      | ['h','O'], ['a'] => VowelJunction.surfaces "h" .internal false .au .a ""
      | _, _ => []

-- coverage: 6.1.45 | call_steps | In the non-śit context the lexical e in hve gives hvā before the split.
-- coverage: 7.3.33 | call_steps | The ā-final stage with ghañ takes y to give hvāya.
-- coverage: 6.1.108 | call_steps | On the ap branch the u replacing v absorbs the next vowel of the same root.
-- coverage: 7.3.84 | call_steps | Ordinary hu becomes ho before ap. Sṛ gives sar.
-- coverage: 6.1.78 | call_steps | The two grades o and au yield av and āv before the surviving a of ap.
-- connects: Panini.Batch.B125 | Panini.Batch.B172 | call_steps | The ec replacement creates the input for yuk.
-- connects: Panini.Batch.B128 | Panini.Batch.B175 | call_steps | Contracting hvā exposes a final u to guṇa.
-- connects: Panini.Batch.B175 | Panini.Grammar.VowelJunction | call_steps | Grading and vowel contact preserve the ordinary and exceptional outcomes.
theorem call_steps :
    longA = ["hvA".toList] ∧ longA.map contracted = ["hu".toList] ∧
    shortGrade "hu".toList = ['h','o'] ∧ shortGrade "sf".toList = "sar".toList ∧
    call false .ghan = ["hvāya"] ∧ call false .ap = ["hava"] ∧
    call true .ap = ["hāva"] := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def rootParts (r : Reading) (s : Suffix) : List String :=
  match r with
  | .hve _ u => call (u == .wateringPlace) s
  | .sr .. => [printSounds (shortGrade "sf".toList ++ s.visible)]
  | _ => [printSounds (B170.strengthen (.ordinary s.grade) (consonant r) ++ s.visible)]

def spell (r : Reading) (s : Suffix) : List String :=
  (rootParts r s).map (left r ++ ·)

def affix : Suffix → B052.Affix
  | .ap => .ap | .ghan => .ghanj

def derive (r : Reading) : List B052.Nominal :=
  (select r).flatMap fun s => (spell r s).map (B052.Nominal.mk (affix s))

def stems (r : Reading) : List String := (derive r).map B052.Nominal.stem

theorem forms_iff (r : Reading) (s : Suffix) (w : String) :
    ⟨affix s,w⟩ ∈ derive r ↔ s ∈ select r ∧ w ∈ spell r s := by
  simp only [derive,List.mem_flatMap,List.mem_map,B052.Nominal.mk.injEq]
  constructor
  · rintro ⟨a,ha,u,hu,he,rfl⟩
    have : a = s := by cases s <;> cases a <;> first | rfl | contradiction
    exact this ▸ ⟨ha,hu⟩
  · rintro ⟨ha,hw⟩
    exact ⟨s,ha,w,hw,rfl,rfl⟩

theorem one_spelling (r : Reading) (s : Suffix) : ∃ w, spell r s = [w] := by
  cases r with
  | hve p u => cases u <;> cases s <;> exact ⟨_,rfl⟩
  | _ => exact ⟨_,rfl⟩

theorem affixes (r : Reading) :
    (derive r).map B052.Nominal.affix = (result r).list.map affix := by
  rw [derive,selection]
  generalize (result r).list = xs
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    obtain ⟨w,hw⟩ := one_spelling r s
    simp only [List.flatMap_cons, hw,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,ih]

theorem optional_iff (r : Reading) :
    (stems r).length = 2 ↔ result r = .optional := by
  have h := congrArg List.length (affixes r)
  simp only [List.length_map] at h
  rw [stems, List.length_map, h]
  cases result r <;> decide

/-! ## Independent checks against the earlier stem calculations -/

def compareEarly (r : B051.Root) (p : B051.Preverb) (pre : String) :=
  (B051.stems r p .ordinary).reverse.map (pre ++ ·)

-- coverage: 3.3.62 | bare_controls | Bare svan and has retain both options. Pra blocks the short stem for both, and ni distinguishes them.
-- coverage: 7.2.116 | bare_controls | In both bare pairs the ñ of ghañ yields ā where ap keeps a.
-- connects: Panini.Batch.B051 | Panini.Batch.B052 | bare_controls | Ni with svan is in both inventories and yields exactly the same two suffix and spelling pairs after reordering.
-- connects: Panini.Derivation.Nominalizer | Panini.Batch.B170 | bare_controls | Removing the actual markers leaves a common a but only ghañ triggers the strong grade.
theorem bare_controls (p : Initial) :
    stems (.svan p) = compareEarly .svan p.early (left (.svan p)) ∧
    stems (.has p) = compareEarly .has p.early (left (.has p)) ∧
    ((stems (.svan p)).length = 2 ↔ p ≠ .pra) ∧
    ((stems (.has p)).length = 2 ↔ p = .bare) ∧
    derive (.svan .ni) = B052.sounds .svan .ni false := by
  cases p <;> decide +kernel

-- coverage: 3.3.63 | yam_choices | Recover the bare or sam, upa, ni, vi environment from the short yam derivative. Pra has just ghañ.
-- connects: Panini.Batch.B051 | Panini.Batch.B170 | yam_choices | Every yam stem agrees with the earlier rendering after marker-driven grading and attaching its actual prefix.
theorem yam_choices (p : B052.Preverb) :
    stems (.yam p) = (forYam p).toList.flatMap (fun x => compareEarly .yam x (left (.yam p))) ∧
    (left (.yam p) ++ "yama" ∈ stems (.yam p) ↔ p ∈ [.bare,.sam,.upa,.ni,.vi]) ∧
    (left (.yam p) ++ "yāma" ∈ stems (.yam p) ↔ p ∈ [.bare,.sam,.upa,.ni,.vi,.pra]) := by
  cases p <;> decide +kernel

-- coverage: 3.3.64 | ni_sounds | The same ap and ghañ marker operations independently reconstruct all four ni pairs, including single-segment ṭh.
-- connects: Panini.Batch.B052 | Panini.Batch.B170 | ni_sounds | The marker computation and the sound frames agree on both vowel lengths for all four roots.
theorem ni_sounds (v : Bool) :
    derive .gad = B052.sounds .gad .ni v ∧
    derive .nad = B052.sounds .nad .ni v ∧
    derive .path = B052.sounds .paTh .ni v ∧
    derive (.svan .ni) = B052.sounds .svan .ni v := by
  cases v <;> exact ⟨rfl,rfl,rfl,rfl⟩

-- coverage: 3.3.65 | strings | The short stem recovers a vīṇā context under pra or ati. The long stem never forces it.
theorem strings (p : B052.Preverb) (v : Bool) (h : forKvan p = true) :
    derive (.kvan p v) = B052.sounds .kvan p v ∧
    (p.text ++ "kvaṇa" ∈ stems (.kvan p v) ↔ p = .bare ∨ p = .ni ∨ v = true) ∧
    p.text ++ "kvāṇa" ∈ stems (.kvan p v) := by
  cases p <;> cases v <;> first | contradiction | decide +kernel

-- coverage: 3.3.66 | bundle | The measured handful excludes ghañ and produces the short final member for either sampled commodity.
theorem bundle (b : Option Goods) :
    derive (.pan b) = B052.pan ((b.map Goods.text).getD "") b.isSome ∧
    (select (.pan b) = [.ap] ↔ b.isSome) ∧
    (select (.pan b) = [.ghan] ↔ b = none) := by
  cases b with
  | none => decide +kernel
  | some g => cases g <;> decide +kernel

-- coverage: 3.3.67 | mad_short | The nominal first members qualify as absence of a preverb. Ud blocks the short form.
-- coverage: 3.3.68 | mad_short | With pra and sam the lexical joy reading alone gives mada.
theorem mad_short (m : Member) (j : Bool) :
    derive (.mad m j) = [B052.mad m.left j] ∧
    (left (.mad m j) ++ "mada" ∈ stems (.mad m j) ↔
      m ∈ [.learning,.wealth,.family] ∨ (m ∈ [.pra,.sam] ∧ j)) := by
  cases m <;> cases j <;> decide +kernel

-- coverage: 3.3.69 | gathering | Sam and ud distinguish aggregation and driving. Only livestock permits the short stem in either.
theorem gathering (p : B052.Preverb) (a : Bool) :
    derive (.aj p a) = B052.aj p a ∧
    (p.text ++ "aja" ∈ stems (.aj p a) ↔ (p = .sam ∨ p = .ud) ∧ a) ∧
    (p.text ++ "āja" ∈ stems (.aj p a) ↔ (p = .sam ∨ p = .ud) ∧ a = false) := by
  cases p <;> cases a <;> decide +kernel

-- coverage: 3.3.70 | stake | Only the dice reading gives l. Both readings have the same affix with no long-vowel counterpart.
-- connects: Panini.Derivation.Nominalizer | Panini.Batch.B052 | stake | Conventional patient name and action independently agree with the two lexical entries.
theorem stake (d : Bool) :
    derive (.grah d) = [B052.grah d] ∧ select (.grah d) = [.ap] ∧
    ("glaha" ∈ stems (.grah d) ↔ d) ∧ "glāha" ∉ stems (.grah d) := by
  cases d <;> decide +kernel

-- coverage: 3.3.71 | first_iff | Only the approach for first conception supplies the upasara reading. A later conception or another purpose fails.
-- connects: Panini.Batch.B052 | Panini.Batch.B175 | first_iff | The lexical test feeds regular final ṛ grading on the permitted branch.
theorem first_iff (n : Nat) (a : Bool) :
    let r := Reading.sr (n != 0) a
    derive r = B052.upaSr n a ∧ ("upasara" ∈ stems r ↔ n = 0 ∧ a) := by
  cases n <;> cases a <;> simp [B052.upaSr] <;> decide +kernel

-- coverage: 3.3.72 | action_call | Only the four cited preverbs admit prefixed hava in the ordinary action comparison. Pra contrasts with all four.
-- coverage: 3.3.75 | action_call | Without a preverb only the action reading supplies hava among these four proposed uses.
-- connects: Panini.Batch.B052 | Panini.Batch.B128 | action_call | The action choices determine where contracted hu can contribute to the actual output.
theorem action_call (p : B052.Preverb) (u : B052.CallUse) :
    derive (.hve p .action) = B052.hve p .action ∧
    (p.text ++ "hava" ∈ stems (.hve p .action) ↔ p ∈ [.bare,.ni,.abhi,.upa,.vi]) ∧
    ("hava" ∈ stems (.hve .bare u) ↔ u = .action) ∧
    stems (.hve .pra .action) = ["prahvāya"] := by
  have hu : "hava" ∈ stems (.hve .bare u) ↔ u = .action := by cases u <;> decide +kernel
  refine ⟨?_,?_,hu,rfl⟩
  · cases p <;> rfl
  · cases p <;> decide +kernel

-- coverage: 3.3.73 | three_calls | The battle reading and only that reading selects āhava. The act of calling gives āhvāya.
-- coverage: 3.3.74 | three_calls | The trough is uniquely recoverable from āhāva, with ap in spite of the strong vowel.
-- connects: Panini.Batch.B052 | Panini.Grammar.VowelJunction | three_calls | Samprasāraṇa with ordinary and exceptional grades matches both lexical forms after vowel expansion.
-- connects: Panini.Batch.B052 | Panini.Batch.B172 | three_calls | The competing ā-prefixed ghañ action instead uses yuk.
theorem three_calls (u : B052.CallUse) :
    derive (.hve .aa u) = B052.hve .aa u ∧
    (⟨.ap,"āhava"⟩ ∈ derive (.hve .aa u) ↔ u = .battle) ∧
    (⟨.ap,"āhāva"⟩ ∈ derive (.hve .aa u) ↔ u = .wateringPlace) ∧
    (⟨.ghanj,"āhvāya"⟩ ∈ derive (.hve .aa u) ↔ u = .action) := by
  cases u <;> decide +kernel

/-! ## Recovering the root, sense and suffix

Enumerate even queries that will be rejected. The lexical inventory is
finite because the cattle query only needs zero versus at least one.
The inverse theorem therefore has no extra lexicon membership hypothesis.
-/

def preverbs : List B052.Preverb :=
  [.bare,.ni,.pra,.ati,.sam,.ud,.abhi,.upa,.vi,.aa,.apa]

def options : Root → List Reading
  | .svan => [.svan .bare,.svan .ni,.svan .pra]
  | .has => [.has .bare,.has .ni,.has .pra]
  | .yam => preverbs.map .yam
  | .gad => [.gad] | .nad => [.nad] | .path => [.path]
  | .kvan => preverbs.flatMap fun p => [.kvan p false,.kvan p true]
  | .pan => [.pan none,.pan (some .radish),.pan (some .greens)]
  | .mad => [Member.learning,.wealth,.family,.pra,.sam,.ud].flatMap
      fun m => [.mad m false,.mad m true]
  | .aj => preverbs.flatMap fun p => [.aj p false,.aj p true]
  | .grah => [.grah false,.grah true]
  | .sr => [.sr false false,.sr false true,.sr true false,.sr true true]
  | .hve => preverbs.flatMap fun p =>
      [.hve p .action,.hve p .battle,.hve p .wateringPlace,.hve p .otherNamedRole]

def roots : List Root :=
  [.svan,.has,.yam,.gad,.nad,.path,.kvan,.pan,.mad,.aj,.grah,.sr,.hve]

def inventory : List Reading := roots.flatMap options

theorem inventory_complete (r : Reading) : r ∈ inventory := by
  have hr : r.root ∈ roots := by cases r.root <;> decide
  apply List.mem_flatMap.mpr
  refine ⟨r.root,hr,?_⟩
  cases r with
  | svan p | has p | yam p => cases p <;> decide +kernel
  | kvan p v | aj p v => cases p <;> cases v <;> decide +kernel
  | pan b => cases b with
    | none => decide
    | some g => cases g <;> decide
  | mad m j => cases m <;> cases j <;> decide
  | grah d => cases d <;> decide
  | sr p a => cases p <;> cases a <;> decide
  | hve p u => cases p <;> cases u <;> decide +kernel
  | _ => decide

def analyzeIn (xs : List Reading) (w : String) : List (Reading × Suffix) :=
  xs.flatMap fun r =>
    ((select r).filter fun s => (spell r s).contains w).map (r, ·)

def analyze := analyzeIn inventory

theorem analyze_in_iff (xs : List Reading) (r : Reading) (s : Suffix) (w : String) :
    (r,s) ∈ analyzeIn xs w ↔ r ∈ xs ∧ ⟨affix s,w⟩ ∈ derive r := by
  simp [analyzeIn,forms_iff]

theorem analyze_iff (r : Reading) (s : Suffix) (w : String) :
    (r,s) ∈ analyze w ↔ ⟨affix s,w⟩ ∈ derive r :=
  (analyze_in_iff inventory r s w).trans (and_iff_right (inventory_complete r))

theorem recover (r : Reading) (w : String) :
    w ∈ stems r ↔ ∃ s, (r,s) ∈ analyze w := by
  simp only [analyze_iff,forms_iff]
  simp only [stems,List.mem_map,derive,List.mem_flatMap]
  constructor
  · rintro ⟨_,⟨s,hs,u,hu,rfl⟩,rfl⟩
    exact ⟨s,hs,hu⟩
  · rintro ⟨s,hs,hw⟩
    exact ⟨_,⟨s,hs,w,hw,rfl⟩,rfl⟩

/-! ## Masculine nominative singular at pause

We supply the masculine reading of the cited forms and use the ordinary
short-a inflection, including on already assembled nominal compounds
whose last member declines that way. Only the nominative singular is
sampled. No claim is made for other genders or a feminine bahuvrīhi.
-/

def citation (w : String) : List String :=
  (Paradigm.derive? w .masc .nom 1).getD []

def nominatives (r : Reading) : List String := (stems r).flatMap citation

-- connects: Panini.Batch.B052 | Panini.Grammar.Paradigm | citation_iff | Every cited word factors through a recoverable stem and an actual inflection of that stem.
theorem citation_iff (r : Reading) (w : String) :
    w ∈ nominatives r ↔ ∃ x s, (r,s) ∈ analyze x ∧ w ∈ citation x := by
  simp only [nominatives,List.mem_flatMap,recover]
  constructor
  · rintro ⟨x,⟨s,h⟩,hw⟩
    exact ⟨x,s,h,hw⟩
  · rintro ⟨x,s,h,hw⟩
    exact ⟨x,⟨s,h⟩,hw⟩

theorem optional_examples :
    nominatives (.svan .bare) = ["svanaḥ","svānaḥ"] ∧
    nominatives (.has .pra) = ["prahāsaḥ"] ∧
    nominatives (.yam .sam) = ["saṃyamaḥ","saṃyāmaḥ"] ∧
    nominatives .path = ["nipaṭhaḥ","nipāṭhaḥ"] ∧
    nominatives (.kvan .ati false) = ["atikvāṇaḥ"] ∧
    nominatives (.kvan .pra true) = ["prakvaṇaḥ","prakvāṇaḥ"] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem lexical_examples :
    nominatives (.pan (some .radish)) = ["mūlakapaṇaḥ"] ∧
    nominatives (.mad .learning false) = ["vidyāmadaḥ"] ∧
    nominatives (.mad .pra true) = ["pramadaḥ"] ∧
    nominatives (.mad .pra false) = ["pramādaḥ"] ∧
    nominatives (.aj .sam true) = ["samajaḥ"] ∧
    nominatives (.aj .sam false) = ["samājaḥ"] ∧
    nominatives (.sr false true) = ["upasaraḥ"] ∧
    nominatives (.hve .aa .battle) = ["āhavaḥ"] ∧
    nominatives (.hve .aa .action) = ["āhvāyaḥ"] ∧
    nominatives (.hve .aa .wateringPlace) = ["āhāvaḥ"] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem inverse_examples :
    analyze "atikvaṇa" = [(.kvan .ati true,.ap)] ∧
    analyze "atikvāṇa" = [(.kvan .ati false,.ghan),(.kvan .ati true,.ghan)] ∧
    analyze "āhāva" = [(.hve .aa .wateringPlace,.ap)] ∧
    analyze "prahava" = [] ∧ analyze "mūlakapāṇa" = [] ∧ analyze "glāha" = [] := by
  repeat' first | apply And.intro | decide +kernel

end Panini.Derivation.ActionAlternatives
