import Panini.Derivation.DerivationalBase
import Panini.Derivation.RootChange
import Panini.Derivation.VerbalStem
import Panini.Grammar.Paradigm
import Panini.Batch.B052
import Panini.Batch.B054
import Panini.Batch.B057
import Panini.Batch.B060
import Panini.Batch.B151
import Panini.Batch.B166
import Panini.Batch.B167
import Panini.Batch.B173
import Panini.Batch.B176
import Panini.Batch.B181
import Panini.Batch.B187
import Panini.Batch.B192
import Panini.Batch.B194
import Panini.Batch.B198
import Panini.Batch.B199

/-!
# Verbal substitutions whose continuations differ

We keep the identity of the original root through the local replacements
of B030. The examples are ordinary, unaccented, third-person forms or
explicitly named kṛt formations. A construction fixes its sense, preverb
and relevant suffix. No unrestricted conjugation of the output root
is assumed. The source for the contrasts and target forms is the Kāśikā
with the Nyāsa on 2.4.47–57, linked by section.
-/

namespace Panini.Derivation.VerbalReplacements

open Batch Grammar
open B030 (Root Following Ardha)
open B063 (Count)

def paths (ps : List String) (r : Root) (a : Ardha) (tail : List Following := []) :
    List B030.Verb :=
  (B030.rewriteVerb ⟨ps, r, .ardha a :: tail⟩).getD []

theorem path_iff (ps : List String) (r : Root) (a : Ardha) (tail : List Following)
    (v : B030.Verb) :
    v ∈ paths ps r a tail ↔ v.preverbs = ps ∧ v.following = .ardha a :: tail ∧
      v.root ∈ (B030.choices r (.ardha a :: tail)).getD [] := by
  rcases v with ⟨qs, t, ys⟩
  cases h : B030.choices r (.ardha a :: tail) <;>
    simp [paths, B030.rewriteVerb, h, eq_comm, and_assoc, and_left_comm, and_comm]

private def iast (xs : List Char) : String :=
  String.join (xs.map fun
    | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'R' => "ṇ" | 'B' => "bh"
    | 'z' => "ṣ" | 'M' => "ṃ" | 'D' => "dh" | 'K' => "kh"
    | c => String.singleton c)

/-- Inputs have a or ā. The copy is isolated before the post-copy
changes to the rest of the stem. -/
def copy (x : B179.Copy) : B180.Copy :=
  let y := B179.reduceCopy .other false x
  let onset := y.onset.map fun sound =>
    B175.code (if sound = .ch then B200.onset true .palatal false true else sound)
  ⟨iast onset, if y.v = .a then .a else .aa⟩

def sanCopy (x : B179.Copy) (next : B180.C) : List String :=
  (B180.sanStage .san (copy x) (.single next) .a).map B180.Copy.text

def ending (p : B018.Pada) (n : Count) : String :=
  let v := match n with
    | .sg => B018.Vacana.eka | .du => .dvi | .pl => .bahu
  VerbalStem.boundary (Personal.realize .lat ⟨.prathama,v⟩ p)

def finish (p : B018.Pada) (n : Count) (s : String) : Option String :=
  Perfect.atPause (s ++ ending p n).toList

/-! ## Choice of san, inherited pada and iṭ

The unprefixed motion reading and the bodhana reading with prati use
parasmaipada. The study root iṅ with adhi keeps ātmanepada in san.
These are supplied lexical readings. B167's positive iṭ requirement
overrides the aniṭ assumption for gam in this specific sample.
The two ṣ sounds in the bodhana example are the copy and the suffix.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.47.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.48.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.58.htm
-/

inductive Desire where
  | go | understand | study
  deriving DecidableEq, Repr

def Desire.root : Desire → Root
  | .go => .iNMotion | .understand => .iNBodhana | .study => .iNg

def Desire.pre : Desire → List String
  | .go => [] | .understand => ["prati"] | .study => ["adhi"]

def Desire.series : Desire → B018.Pada
  | .study => .atmane | _ => .parasmai

def withIt (d : Desire) : Bool :=
  let p := if d.series = .parasmai then B167.Pada.parasmai else .atmane
  decide (B167.choose (B167.plain B167.gam) (.sInitial .san p) = some .required)

def sAfter (x : B194.Phone) : String :=
  iast [B175.code ((B194.internal .affix [x] [.sound .a]).pick false)]

def sanBody (d : Desire) (v : B030.Verb) : List String :=
  match v.root with
  | .gam =>
    let origin := if d.root = .iNg then B151.RootSource.replacesIN else .original
    let stems := B151.verb (.san (withIt d)) "gam" origin
    (sanCopy ⟨[.g], .a, [.m]⟩ .other).flatMap fun ab =>
      stems.map fun stem =>
        let body := if withIt d then iast stem.toList ++ "i" ++ sAfter (.sound .i)
          else
            let m := B192.nasals .internal [] .labial (.sib .dental) []
            iast stem.toList.dropLast ++ (if m = [.anusvara] then "ṃ" else "m") ++
              sAfter .otherAnusvara
        String.join v.preverbs ++ ab ++ body
  | .iNBodhana =>
    (B151.verb (.san false) "i").flatMap fun s =>
      (sanCopy ⟨[.s], .a, []⟩ .s).map fun ab =>
        let p := (String.join v.preverbs).toList.dropLast
        let front := B128.homogeneous p .i .short .i
          (if s = "I" then .long else .short) []
        iast front ++ sAfter (.sound .i) ++ String.mk ab.toList.tail ++ sAfter (.sound .i)
  | _ => []

def direct (d : Desire) (n : Count) : List String :=
  ((paths d.pre d.root .san).flatMap (sanBody d)).filterMap (finish d.series n)

def wish (d : Desire) (r : B032.Role) (a b : Nat) (n : Count) : List String :=
  if some .san ∈ B032.choose .root r (.wish a b) then direct d n else []

def front : Desire → String
  | .go => "jigamiṣ" | .understand => "pratīṣiṣ" | .study => "adhijigāṃs"

-- coverage: 2.4.47 | wish_eq | Direct san gives gam for motion iṇ but preserves iṇ in prati plus the bodhana sense, with separate present forms.
-- coverage: 2.4.48 | wish_eq | Study iṅ also gives gam but its middle series gives a different desiderative even before the personal ending.
-- connects: Panini.Batch.B032 | Panini.Batch.B030 | wish_eq | Only an accepted coreferential wish in the object relation enters the direct san substitutions.
-- connects: Panini.Batch.B151 | Panini.Derivation.VerbalStem | wish_eq | Take the quantity of the marked root into actual third-person thematic forms.
theorem wish_eq (d : Desire) (r : B032.Role) (a b : Nat) (n : Count) :
    wish d r a b n =
      if r = .object ∧ a = b then (finish d.series n (front d)).toList else [] := by
  have h : direct d n = (finish d.series n (front d)).toList := by
    cases d <;> cases n <;> decide +kernel
  simp [wish, B032.wish_san, h]

-- coverage: 7.2.58 | split_gam | Positive iṭ in the motion reading keeps the short vowel. The middle desiderative lacks this augment.
-- coverage: 6.4.16 | split_gam | Only the study replacement lengthens before the unaugmented consonant-initial san.
-- connects: Panini.Batch.B167 | Panini.Batch.B151 | split_gam | Resolve iṭ before testing the onset that governs gam lengthening.
theorem split_gam (tail : List Following) :
    (paths [] .iNMotion .san tail).map B030.Verb.root =
      (paths ["adhi"] .iNg .san tail).map B030.Verb.root ∧
    B151.verb (.san (withIt .go)) "gam" = ["gam"] ∧
    B151.verb (.san (withIt .study)) "gam" .replacesIN = ["gAm"] ∧
    B151.verb (.san (withIt .study)) "gam" = ["gam"] ∧
    direct .go .sg = ["jigamiṣati"] ∧ direct .study .sg = ["adhijigāṃsate"] ∧
    direct .understand .sg = ["pratīṣiṣati"] := by
  exact ⟨rfl, by decide +kernel⟩

/-! ## Perfects

We implement the paired examples of 2.4.55, taking parasmaipada with
khyāñ and ātmanepada with retained cakṣiṅ. There are also middle forms
of khyāñ outside this comparison. We omit the alternative kś onset and
non-telling senses. For brū take the parasmaipada reading. In the
periphrastic example we select just as among the possible auxiliaries.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.52.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.53.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.54.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.55.htm
-/

inductive PerfectUse where
  | study | be | auxiliary | say | tell
  deriving DecidableEq, Repr

def PerfectUse.root : PerfectUse → Root
  | .study => .iNg | .be => .asMain | .auxiliary => .asAux
  | .say => .brU | .tell => .cakshing

def PerfectUse.pre : PerfectUse → List String
  | .study => ["adhi"] | .tell => ["ā"] | _ => []

def middle (n : Count) : String := (B061.middle .lit (Perfect.slot n)).text

/-- Marked gāṅ is still distinguishable here from unrelated gā.
The third-person middle perfect endings have no inherited p. -/
def studyPerfect (n : Count) : String :=
  let e := middle n
  let body := e.toList.map fun c => if c = 'ā' then 'A' else c
  let k := B004.requiredNg [.root ⟨"gA".toList, true⟩] ⟨.lit, .ordinary (body.headD 'e'), []⟩
  let left := B154.beforeVowel ['g'] ⟨body, if k then .ngit else .plain, true, false⟩
  (copy ⟨[.g], .aa, []⟩).text ++ iast left ++ e

/-- For the first series of khyāñ use the same ā test as for veñ.
The k test here reads khyā itself and the marked personal ending. -/
def tellPerfect (n : Count) : List String :=
  let ab := (copy ⟨[.kh,.y], .aa, []⟩).text
  let e := RootChange.edited ⟨"khy","ā",""⟩ n
  let k := B004.asK [.root ⟨"KyA".toList, false⟩] (Perfect.input n)
  let stem := B154.beforeVowel ['K','y']
    ⟨RootChange.asSegments e, if k then .kit else .plain, true, false⟩
  let joined := if stem.getLast? = some 'A' ∧ e = "au" then
      B127.realize (ab ++ iast stem.dropLast) (.internal .long) (.plain .au) ""
    else [ab ++ iast stem ++ e]
  joined.filterMap fun w => Perfect.atPause w.toList

def auxiliary (n : Count) : List String :=
  let base := B033.root "Ih"
  if B033.compound base "as" .liT ∈ B033.constructions base .liT false then
    let onset := B180.perfectStage (.simple ⟨"", .a, ["s"]⟩) (.lit false)
    (Perfect.atPause ("īhām" ++ onset.text ++ "s" ++ (Perfect.ending n).text).toList).toList
  else []

def perfectWords (n : Count) (v : B030.Verb) : List String :=
  let core := match v.root with
    | .gANg => [studyPerfect n]
    | .bhU => Perfect.forms .bhu n
    | .asAux => auxiliary n
    | .vac => ((RootChange.tracks .vac n).flatMap (RootChange.Track.attach n)).filterMap
        fun (w : String) => Perfect.atPause w.toList
    | .khyAJ => tellPerfect n
    | .cakshing => [(copy ⟨[.c], .a, [.k,.«ṣ»]⟩).text ++ "cakṣ" ++ middle n]
    | _ => []
  core.map (String.join v.preverbs ++ ·)

def perfect (p : PerfectUse) (n : Count) : List String :=
  (paths p.pre p.root .lit).flatMap (perfectWords n)

def grid (p : PerfectUse) : List (List String) := [Count.sg,.du,.pl].map (perfect p)

-- coverage: 2.4.49 | perfect_grid | Obligatory gāṅ before liṭ feeds a shortened copy and loss of the original ā before all three middle endings.
-- coverage: 2.4.52 | perfect_grid | Main as proceeds through the bhū paradigm. The selected auxiliary as after īhām retains its own perfect.
-- coverage: 2.4.53 | perfect_grid | The brū replacement supplies vac to the graded active perfect in all three numbers.
-- coverage: 2.4.55 | perfect_grid | Both perfect routes for the telling sense survive in each third-person cell under the specified series choices.
-- connects: Panini.Batch.B030 | Panini.Grammar.Perfect | perfect_grid | Main as selects the independently derived bhū paradigm.
-- connects: Panini.Batch.B030 | Panini.Batch.B033 | perfect_grid | The as auxiliary licensed after ām escapes the main-root replacement.
-- connects: Panini.Batch.B030 | Panini.Derivation.RootChange | perfect_grid | Contrast obligatory vac with the two tell routes using the same perfect slots.
-- connects: Panini.Batch.B061 | Panini.Batch.B154 | perfect_grid | Middle endings condition the loss of ā from the marked study replacement.
theorem perfect_grid :
    grid .study = [["adhijage"],["adhijagāte"],["adhijagire"]] ∧
    grid .be = [["babhūva"],["babhūvatuḥ"],["babhūvuḥ"]] ∧
    grid .auxiliary = [["īhāmāsa"],["īhāmāsatuḥ"],["īhāmāsuḥ"]] ∧
    grid .say = [["uvāca"],["ūcatuḥ"],["ūcuḥ"]] ∧
    grid .tell = [["ācakhyau","ācacakṣe"],["ācakhyatuḥ","ācacakṣāte"],
      ["ācakhyuḥ","ācacakṣire"]] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## Optional replacement in two further environments of iṅ

Luṅ and lṛṅ have their ordinary augment. We supply the middle
third-person material after the s of sic or sya, before ṣatva and
assimilation. In the retained iṅ branch āṭ and i give ai. In the
gāṅ branch, ṅit and a consonant onset determine ī as in the
consonant branch of B154.aBases. The causal comparison below selects
the parasmaipada examples of the Kāśikā, supplying the post-ṇi
sequence ay + i + s in san and the short a + t ending in caṅ.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.51.htm
-/

inductive Past where
  | aorist | conditional
  deriving DecidableEq, Repr

def Past.suffix : Past → Ardha
  | .aorist => .lung | .conditional => .lrng

def Past.tense : Past → B154.Lakara
  | .aorist => .lun | .conditional => .lrn

def Past.tail : Past → Count → String
  | .aorist, .sg => "ta" | .aorist, .du => "ātām" | .aorist, .pl => "ata"
  | .conditional, .sg => "yata" | .conditional, .du => "yetām" | .conditional, .pl => "yanta"

def adhy := iast (B004.glide "aDi".toList ['a'])

def pastFront (t : Past) : Root → List String
  | .iNg =>
    match (B154.augment .ordinary false t.tense 'i' []).1 with
    | ['A','i'] => B127.realize adhy .augmentAat (.root .i) ""
    | _ => []
  | .gANg =>
    let ng := B004.requiredNg [.root ⟨"gA".toList, true⟩] ⟨.other, .ordinary 's', []⟩
    let stem := B154.RootA.ga.onset
    let suffix : B154.Ending := ⟨['s'], if ng then .ngit else .plain, true, false⟩
    let final := if B154.RootA.ga.inGroup && suffix.marked &&
        B154.startsConsonant suffix.body then 'I' else 'A'
    let p := B154.augment .ordinary false t.tense (stem.headD 'g') [final]
    [adhy ++ iast p.1]
  | _ => []

def pastTail (t : Past) (n : Count) (r : Root) : String :=
  let left := if r = .gANg then Sound.i else .ai
  let s := sAfter (.sound left)
  let rest := t.tail n
  if s = "ṣ" ∧ rest.toList.head? = some 't' then
    let pair := B199.contact .internal .retroflex .sib .dental (.stop .first)
    s ++ (if pair.2 = .«ṭ» then "ṭ" else "t") ++ String.mk rest.toList.tail
  else s ++ rest

def past (t : Past) (n : Count) : List String :=
  (paths ["adhi"] .iNg t.suffix).flatMap fun v =>
    (pastFront t v.root).map (· ++ pastTail t n v.root)

-- coverage: 2.4.50 | two_pasts | Gāṅ and retention give distinct augmented forms at each number before luṅ and lṛṅ.
-- connects: Panini.Batch.B030 | Panini.Batch.B004 | two_pasts | The history of the gāṅ substitute feeds ṅit while retained iṅ takes the vowel-initial route.
-- connects: Panini.Batch.B154 | Panini.Batch.B127 | two_pasts | The long augment creates ai only on retention, leaving the consonant-initial alternative distinct.
-- connects: Panini.Batch.B194 | Panini.Batch.B199 | two_pasts | The changed s assimilates the next t only in the singular aorist of this comparison.
theorem two_pasts (t : Past) (n : Count) :
    past t n = ["adhyagī" ++ pastTail t n .gANg, "adhyai" ++ pastTail t n .iNg] ∧
    (past t n).Nodup ∧ pastTail t n .gANg = pastTail t n .iNg ∧
    (pastTail t n .iNg = "ṣṭa" ↔ t = .aorist ∧ n = .sg) := by
  cases t <;> cases n <;> decide

def nestedSan (n : Count) : String → List String
  | "gAp" =>
    (sanCopy ⟨[.g],.aa,[.p]⟩ .other).filterMap fun ab =>
      finish .parasmai n ("adhi" ++ ab ++ "gāpayi" ++ sAfter (.sound .i))
  | "Ap" =>
    (sanCopy ⟨[.p],.a,[]⟩ .p).filterMap fun ab =>
      finish .parasmai n (adhy ++ "ā" ++ ab ++ "payi" ++ sAfter (.sound .i))
  | _ => []

def nestedCang : String → List String
  | "gAp" =>
    (B176.shorten ⟨"g", .longA, 'p'⟩ .ordinary [.ni,.cang]).flatMap fun stem =>
      let r : B181.Base := ⟨["g"], if stem = "gap" then .a else .longA, ["p"]⟩
      let ab := copy ⟨[.g], .aa, [.p]⟩
      (B181.aorist [.nic,.cang] false r ⟨ab.onset,.a⟩).map fun y =>
        adhy ++ "a" ++ y.text ++ stem ++ "at"
  | "Ap" => (sanCopy ⟨[.p],.a,[]⟩ .p).map fun ab => adhy ++ "ā" ++ ab ++ "pat"
  | _ => []

def nested (n : Count) (q : DerivationalBase.Request) : List String :=
  (DerivationalBase.derive .study q).flatMap fun (p, s) =>
    match p with
    | .niSan => nestedSan n s
    | .niCang .tip => if n = .sg then nestedCang s else []
    | _ => []

-- coverage: 2.4.51 | nested_eq | Both marked bases feed the causative desiderative or the agentive tip causative aorist. Bare ṇi and direct san do not license these forms.
-- connects: Panini.Derivation.DerivationalBase | Panini.Derivation.VerbalStem | nested_eq | Realize both post-puk alternatives in each causative desiderative number, preserving the wish condition.
-- connects: Panini.Batch.B176 | Panini.Batch.B181 | nested_eq | Shortening of gāp supplies a light root in the transfer to a long ī copy before caṅ.
theorem nested_eq (n : Count) (q : DerivationalBase.Request) :
    nested n q = match DerivationalBase.licensed q with
      | some .niSan => (finish .parasmai n "adhijigāpayiṣ").toList ++
          (finish .parasmai n "adhyāpipayiṣ").toList
      | some (.niCang .tip) => if n = .sg then ["adhyajīgapat", "adhyāpipat"] else []
      | _ => [] := by
  rw [nested, DerivationalBase.derive_eq]
  cases DerivationalBase.licensed q with
  | none => rfl
  | some p =>
    cases p with
    | niCang e => cases e <;> cases n <;> decide
    | _ => cases n <;> decide +kernel

theorem nested_control :
    nested .sg (.wish true .object 2 2) = ["adhijigāpayiṣati","adhyāpipayiṣati"] ∧
    nested .sg (.wish true .object 2 3) = [] ∧
    nested .sg (.wish false .object 2 2) = [] ∧
    nested .sg (.cli .lung .object .tip) = [] ∧
    past .aorist .sg = ["adhyagīṣṭa","adhyaiṣṭa"] ∧
    past .conditional .du = ["adhyagīṣyetām","adhyaiṣyetām"] := by decide +kernel

/-! ## Tumun

Compare a directive time expression with an independently licensed
governor. B060's target is .other because none of the four original
roots is one of its named targets. Keep each actual identity through
replacement. We take bhū and retained aj as seṭ in this environment,
vac, khyā and substituted vī as aniṭ. For aj follow the Kāśikā's
qualification before val. The alternative spelling of khyā is excluded.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.56.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.66.htm
-/

inductive Infinitive where
  | be | say | tell | drive
  deriving Repr, DecidableEq

def Infinitive.root : Infinitive → Root
  | .be => .asMain | .say => .brU | .tell => .cakshing | .drive => .aj

def Infinitive.pre : Infinitive → List String
  | .tell => ["ā"] | .drive => ["pra"] | _ => []

def krtGrade (s : List Char) (xs : List Char) : List Char :=
  match xs with
  | [] => s
  | x :: rest => B175.regular s .simple {kind := .ardha, first := x, rest := rest}

/-- Only o and e at a following vowel are needed in this sample. -/
def join (s xs : List Char) : List Char :=
  let expansion := fun x => (B126.beforeVowel (.p x)).map (fun p => B175.code p.radical)
  if B154.startsVowel xs then
    match s.getLast? with
    | some 'o' => s.dropLast ++ expansion .o ++ xs
    | some 'e' => s.dropLast ++ expansion .e ++ xs
    | _ => s ++ xs
  else s ++ xs

def tum (r : Root) : List Char :=
  let xs := ["t","u","m"]
  let it := if r = .bhU ∨ r = .aj then B166.usualIt .ardha xs else .zero
  (String.join (B166.place it xs)).toList

def renderTum (v : B030.Verb) : List String :=
  let p := String.join v.preverbs
  let xs := tum v.root
  match v.root with
  | .bhU => [p ++ iast (join (krtGrade "BU".toList xs) xs)]
  | .vI => [p ++ iast (join (krtGrade "vI".toList xs) xs)]
  | .vac => (B187.forms (B187.verb "vac") ⟨['v','a'], 'c', xs⟩).map (p ++ iast ·)
  | .khyAJ => [p ++ "khyā" ++ iast xs]
  | .aj => [iast (B128.homogeneous p.toList.dropLast .a .short .a .short ('j' :: xs))]
  | _ => []

def forms (r : Infinitive) : List String :=
  (paths r.pre r.root .tumun).flatMap renderTum

def expected : Infinitive → List String
  | .be => ["bhavitum"] | .say => ["vaktum"]
  | .tell => ["ākhyātum"] | .drive => ["pravetum", "prājitum"]

-- coverage: 2.4.52 | forms_eq | Main as gives bhū, whose iṭ-augmented infinitive shows guṇa followed by av.
-- coverage: 2.4.53 | forms_eq | The vac replacing brū undergoes palatal to velar change before t in vaktum.
-- coverage: 2.4.54 | forms_eq | Ordinary telling with ā and tumun requires khyāñ in this reading, excluding perfect retention.
-- coverage: 2.4.56 | forms_eq | The Kāśikā's val option gives both pra plus vī without iṭ and pra plus retained aj with iṭ.
-- connects: Panini.Batch.B030 | Panini.Batch.B187 | forms_eq | The replacement vac exposes c at the consonant-initial tumun.
-- connects: Panini.Batch.B175 | Panini.Batch.B126 | forms_eq | Of the grades o and e only the one immediately followed by i expands.
theorem forms_eq (r : Infinitive) : forms r = expected r := by
  cases r <;> decide

inductive Context where
  | time (f : B057.Force) (words : List B057.Word)
  | governed (g : B060.Governor) (s : B060.Reading) (enough : Bool)

def infinitives (r : Infinitive) : Context → List String
  | .time f ws => if .tumun ∈ B057.timeConstruction f ws then forms r else []
  | .governed g s enough =>
    if (B060.infinitive .other g s enough).isSome then forms r else []

def Admits : Context → Prop
  | .time f ws => B057.directiveSense f = true ∧
      (.kala ∈ ws ∨ .samaya ∈ ws ∨ .vela ∈ ws) ∧ .yad ∉ ws
  | .governed g s enough => B060.verbal g s = true ∨
      (g ∈ [B060.Governor.alam,.paryapta,.parayati] ∧ s = .capacity ∧ enough = true)

-- connects: Panini.Batch.B057 | Panini.Batch.B030 | infinitive_iff | In a time directive yad removes the infinitive, including both aj routes.
-- connects: Panini.Batch.B060 | Panini.Batch.B030 | infinitive_iff | A governing predicate licenses the very same tumun replacements, with a distinct capacity test.
theorem infinitive_iff (r : Infinitive) (c : Context) (w : String) :
    w ∈ infinitives r c ↔ Admits c ∧ w ∈ expected r := by
  cases c with
  | time f ws =>
    simp [infinitives, Admits, B057.timeInfinitive, forms_eq, and_assoc]
  | governed g s enough =>
    simp [infinitives, Admits, B060.infinitive, B060.sufficient, forms_eq, and_assoc]

theorem distinct_source (p q : Infinitive) (c d : Context) (w : String)
    (hp : w ∈ infinitives p c) (hq : w ∈ infinitives q d) : p = q := by
  have h := (infinitive_iff _ _ _).mp hp |>.2
  have k := (infinitive_iff _ _ _).mp hq |>.2
  cases p <;> cases q <;> first | rfl | simp_all [expected]

theorem contrast :
    infinitives .tell (.time .due [.kala]) = ["ākhyātum"] ∧
    infinitives .tell (.time .due [.kala,.yad]) = [] ∧
    infinitives .drive (.governed .alam .capacity true) = ["pravetum","prājitum"] ∧
    infinitives .drive (.governed .alam .quantity true) = [] ∧
    infinitives .drive (.governed .alam .capacity false) = [] := by decide

/-! ## The derivatives of aj

Use the action and livestock distinction in the sam and ud examples.
With pra, compare marked ṇvul, anīyar and instrumental lyuṭ as in
the commentary. In the retained aj route, j interrupts the influence of
r on the nasal of ana. We test this on the separated members and
then contract a + a, which leaves j between r and n. For instrument
denotation we restrict the final neuter example to an ordinary common
noun in the direct singular.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.56.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.57.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.29.htm
-/

def herd (p : B052.Preverb) (animals : Bool) : List String :=
  (B052.aj p animals).flatMap fun item =>
    let ghan := item.affix == .ghanj
    let suffix := if ghan then Ardha.ghanj else .ap
    (paths [p.text] .aj suffix).filterMap fun v =>
      if v.root ≠ .aj then none else
      let pre := String.join v.preverbs
      let final := B173.finalSound ⟨"a", 'j', if ghan then .ghan else .other, pre, .ordinary⟩
      let base := B170.strengthen (.ordinary (if ghan then .nyit else .plain)) ['a',final]
      some (pre ++ iast base ++ "a")

-- coverage: 2.4.56 | herd_eq | In the sam and ud contrasts both ap and ghañ block vī. Ghañ retains j while lengthening a.
-- connects: Panini.Batch.B052 | Panini.Batch.B030 | herd_eq | Choosing ap for livestock or ghañ in the contrasted readings supplies both exceptions to root replacement.
-- connects: Panini.Batch.B173 | Panini.Batch.B170 | herd_eq | Independently reconstruct the short and long bases without velarizing the surviving j.
theorem herd_eq (p : B052.Preverb) (animals : Bool) :
    herd p animals = (B052.aj p animals).map B052.Nominal.stem ∧
    herd p animals = if p = .sam ∨ p = .ud then
      [p.text ++ if animals then "aja" else "āja"] else [] := by
  cases p <;> cases animals <;> decide

inductive Derivative where
  | agent | obligation | instrument
  deriving DecidableEq, Repr

def Derivative.affix : Derivative → Ardha
  | .agent => .nvul | .obligation => .aniyar | .instrument => .lyut

def Derivative.body : Derivative → List Char
  | .agent => B159.glideAffix true ['v','u']
  | .obligation => "anIya".toList
  | .instrument => B159.glideAffix true ['y','u']

def beforeKrt (d : Derivative) (r : Root) : List Char :=
  match r with
  | .vI =>
    if d = .agent then
      let z := B170.strengthen (.ordinary .nit) "vI".toList
      if z.getLast? = some 'E' then
        z.dropLast ++ (B126.beforeVowel (.p .ai)).map fun p =>
          if p = .aa then 'A' else B175.code p.radical
      else z
    else krtGrade "vI".toList d.body
  | .aj => "aj".toList
  | _ => []

def pra (w : String) : String :=
  match w.toList with
  | 'p' :: 'r' :: 'a' :: 'a' :: xs =>
    iast (B128.homogeneous ['p','r'] .a .short .a .short xs)
  | xs => iast xs

def drive (d : Derivative) : List String :=
  (paths ["pra"] .aj d.affix).flatMap fun v =>
    let joined := join (beforeKrt d v.root) d.body
    match joined.reverse with
    | 'a' :: 'n' :: xs => (B198.krtN .pra false (String.mk xs.reverse) "a").map pra
    | 'a' :: 'y' :: 'I' :: 'n' :: xs =>
      (B198.krtN .pra false (String.mk xs.reverse) "Iya").map pra
    | _ => [pra (String.join v.preverbs ++ String.mk joined)]

-- coverage: 2.4.56 | drive_eq | The anīyar and ṇvul examples require substitution with distinct grades.
-- coverage: 2.4.57 | drive_eq | Under lyuṭ both vī and aj survive to instrumental stems. The retained root blocks retroflexion.
-- connects: Panini.Batch.B030 | Panini.Batch.B159 | drive_eq | Keep the original identity of lyuṭ for the option before yu expands to ana.
-- connects: Panini.Batch.B175 | Panini.Batch.B198 | drive_eq | In the vī route, guṇa and glide formation leave a transparent path from pra to the kṛt nasal.
theorem drive_eq (d : Derivative) :
    drive d = match d with
      | .agent => ["pravāyaka"]
      | .obligation => ["pravayaṇīya"]
      | .instrument => ["pravayaṇa","prājana"] := by
  cases d <;> decide

def implement (role : B054.Role) : List String :=
  if .lyut ∈ B054.regular .neuter role true then
    (drive .instrument).flatMap fun s => (Paradigm.derive? s .neuter .acc 1).getD []
  else []

-- connects: Panini.Batch.B054 | Panini.Grammar.Paradigm | implement_eq | Restrict to instrumental reference and pass both lyuṭ alternatives to the neuter accusative.
theorem implement_eq :
    implement .instrument = ["pravayaṇam","prājanam"] ∧ implement .agent = [] ∧
    implement .object = [] ∧ herd .sam true = ["samaja"] ∧ herd .sam false = ["samāja"] := by
  decide +kernel

/-! ## Inverse on the finite examples

Fix the positive desire frame for the desideratives, and the agentive
reading for the causative aorist. In this small inventory, despite the
competing replacements, a word identifies both the construction and
number. No inference of the particular wisher's identity is intended.
The periphrastic example includes its first member.
-/

inductive Formation where
  | wish (d : Desire) | perfect (p : PerfectUse) | past (t : Past)
  | causalWish | causalAorist
  deriving Repr, DecidableEq

def readings (n : Count) : Formation → List String
  | .wish d => wish d .object 0 0 n
  | .perfect p => perfect p n
  | .past t => past t n
  | .causalWish => nested n (.wish true .object 0 0)
  | .causalAorist => nested n (.cli .lung .agent .tip)

def formations : List Formation :=
  [.wish .go, .wish .understand, .wish .study,
   .perfect .study, .perfect .be, .perfect .auxiliary, .perfect .say, .perfect .tell,
   .past .aorist, .past .conditional, .causalWish, .causalAorist]

abbrev Entry := String × Formation × Count

def index : List Entry :=
  formations.flatMap fun f =>
    [Count.sg,.du,.pl].flatMap fun n => (readings n f).map fun w => (w,f,n)

def parse (w : String) : List (Formation × Count) :=
  (index.filter fun e => e.1 == w).map Prod.snd

theorem in_index (f : Formation) (n : Count) (w : String) :
    (w,f,n) ∈ index ↔ w ∈ readings n f := by
  have hf : f ∈ formations := by
    cases f with
    | wish d => cases d <;> decide
    | perfect p => cases p <;> decide
    | past t => cases t <;> decide
    | _ => decide
  have hn : n ∈ [Count.sg,.du,.pl] := by cases n <;> decide
  simp only [index, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨f', _, n', _, w', h, rfl, rfl, rfl⟩
    exact h
  · exact fun h => ⟨f,hf,n,hn,w,h,rfl,rfl,rfl⟩

theorem parse_iff (f : Formation) (n : Count) (w : String) :
    (f,n) ∈ parse w ↔ w ∈ readings n f := by
  rw [← in_index]
  simp [parse]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem separation : index.length = 47 ∧ (index.map Prod.fst).Nodup := by
  decide +kernel

-- connects: Panini.Derivation.DerivationalBase | Panini.Derivation.RootChange | recover | The forms of the causative and direct series remain distinguishable even when compared with all perfect and optional past alternatives.
theorem recover (f : Formation) (n : Count) (w : String) (hw : w ∈ readings n f) :
    parse w = [(f,n)] := by
  have he := (in_index f n w).mpr hw
  have h := separation.2
  unfold parse
  generalize index = rows at h he ⊢
  induction rows with
  | nil => contradiction
  | cons e es ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp he with rfl | he
    · have hh : (es.filter fun e => e.1 == w) = [] := by
        rw [List.filter_eq_nil_iff]
        exact fun e hi hi' => h.1 (List.mem_map.mpr ⟨e,hi,beq_iff_eq.mp hi'⟩)
      simp [hh]
    · have hn : e.1 ≠ w := by
        intro h'
        exact h.1 (List.mem_map.mpr ⟨(w,f,n),he,h'.symm⟩)
      rw [List.filter_cons_of_neg (by simpa using hn)]
      exact ih h.2 he

end Panini.Derivation.VerbalReplacements
