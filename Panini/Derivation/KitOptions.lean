import Panini.Derivation.ItAugment
import Panini.Grammar.Perfect
import Panini.Batch.B009
import Panini.Batch.B011
import Panini.Batch.B128
import Panini.Batch.B152
import Panini.Batch.B192

/-!
# What remains audible of kit in a middle verb or a gerund?

Follow a single 1.2.11–17 analysis into two separate aṅga tests. After
the grade and nasal decisions, recompute the neighbors of sic. In this
sample the disappearance of sic can itself diagnose the marking. Compare
seṭ ktvā with its own exceptions using precisely the same grade function.

Finite inputs are selected agentive ātmanepada examples. The frame supplies
an already chosen sic with third singular or dual, or an āśīrliṅ third
singular. No alternative aorist stems, active outputs, māṅ, accent or
optional double consonants. We take the commentary's iṭ decisions as
lexical inputs, and normal saṃhitā in SLP1. The extra pada tests below
vary the arguments for specific constructions. The bare finite procedure
assumes the indicated readings and their middle licences. An empty list
outside the tested frames makes no judgment about other conjugations.

Kāśikā and Nyāsa, especially the contrast of ci and vṛt with bhid, the
restriction to sic from han on, and the three senses of yam
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.11.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.12.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.13.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.15.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.17.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.37.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.26.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.2.27.htm
-/

namespace Panini.Derivation.KitOptions

open Batch
open ItAugment (Frame)

/-- sam + gam, ā + han, ud + ā + yam (disclosing a concealed fault
or lifting), upa + yam (marriage), upa + sthā, otherwise unprefixed.
The last two lexical entries are the ghu roots. -/
inductive Entry where
  | bhid | vrt | ci | kr | gam | han | yam (sense : B005.YamSense)
  | stha | da | dha
  deriving DecidableEq, Repr

def Entry.root : Entry → B005.Root
  | .bhid => Grammar.Perfect.Root.bhid.analysis
  | .vrt => ⟨[.v], .«ṛ», [.t]⟩
  | .ci => ⟨[.c], .i, []⟩
  | .kr => ⟨[.k], .«ṛ», []⟩
  | .gam => B005.gam
  | .han => B005.han
  | .yam _ => B005.yam
  | .stha => ⟨[.s, .th], .«ā», []⟩
  | .da => ⟨[.d], .«ā», []⟩
  | .dha => ⟨[.dh], .«ā», []⟩

def Entry.reading : Entry → B005.YamSense
  | .yam s => s
  | _ => .other

def Entry.augment : Entry → B166.Augment
  | .vrt => .i
  | _ => .zero

def sampled (r : Entry) : Frame → Bool
  | .blessing => r ∈ [.bhid, .vrt, .ci, .kr, .gam]
  | .sicSg => true
  | .sicDu => r ∈ [.kr, .han, .yam .disclose, .stha]

def analyze (r : Entry) (f : Frame) : B005.Root × B005.Status :=
  B005.finite r.root (if f = .blessing then .ling else .sic) true
    (ItAugment.initial r.augment) r.reading

def paths (r : Entry) (f : Frame) : List Bool :=
  if sampled r f then (analyze r f).2.paths else []

def affix (text : List Char) (kit : Bool) : B175.Affix :=
  { kind := .ardha, first := text.headD 's', rest := text.tail
    mark := if kit then .kit else .free }

def grade (r : B005.Root) (text : List Char) (kit : Bool) :=
  B175.regular (Grammar.Perfect.slp r) .simple (affix text kit)

def graded (r : Entry) (f : Frame) (kit : Bool) :=
  grade (analyze r f).1 (ItAugment.insert r.augment ++ f.body) kit

-- connects: Panini.Batch.B005 | Panini.Batch.B175 | strong_iff | The effective mark blocks the regular grade on the substituted base too.
-- coverage: 1.2.11 | strong_iff | Closed bhid stays weak, whereas iṭ before the host in vṛt and the open i of ci allow guṇa.
-- coverage: 1.2.12 | strong_iff | Open kṛ retains short ṛ before bare s in all three frames.
theorem strong_iff (r : Entry) (f : Frame) :
    ∀ k ∈ paths r f, (graded r f k ≠ Grammar.Perfect.slp (analyze r f).1 ↔
      r = .vrt ∨ r = .ci) ∧
      (graded r f k ≠ Grammar.Perfect.slp r.root ↔
        r = .vrt ∨ r = .ci ∨ r.root ∈ B005.sthaGroup) := by
  cases r <;> cases f <;> first | decide | rename_i s; cases s <;> decide

-- coverage: 1.2.17 | double_effect | In the sampled middle aorists the final i substitution requires kit to survive guṇa.
theorem double_effect (r : Entry) (f : Frame) (h : r.root ∈ B005.sthaGroup)
    (hf : sampled r f) :
    paths r f = [true] ∧ (analyze r f).1.vowel = .i ∧
    graded r f true = r.root.onset.map B175.code ++ ['i'] ∧
    graded r f false = r.root.onset.map B175.code ++ ['e'] := by
  revert h hf
  cases r <;> cases f <;> first | decide | rename_i s; cases s <;> decide

def nasalStep (r : Entry) (f : Frame) (kit : Bool) : List String :=
  let aff := affix (ItAugment.insert r.augment ++ f.body) kit
  B152.finalNasal (String.mk (graded r f kit))
    (.other aff.first (if kit then .kit else .neither))

def stem (r : Entry) (f : Frame) (kit : Bool) : List Char :=
  ((nasalStep r f kit).headD "").toList

-- connects: Panini.Batch.B005 | Panini.Batch.B152 | shorter_iff | Exactly the marked paths for the nasal-final roots lose their last phoneme.
-- coverage: 6.4.37 | shorter_iff | Final m of gam and yam and n of han delete before jhal kit in this sample.
theorem shorter_iff (r : Entry) (f : Frame) :
    ∀ k ∈ paths r f, nasalStep r f k = [String.mk (stem r f k)] ∧
      (stem r f k ≠ graded r f k ↔
        k = true ∧ r.root ∈ [B005.gam, B005.han, B005.yam]) := by
  cases r <;> cases f <;> first | decide | rename_i s; cases s <;> decide

/-- The preceding sound is the last sound of the *modified* aṅga unless
an augment intervenes. The default represents a long vowel, namely e
in ce. Only these neighbors are needed in the sampled paths. -/
def leftOfSic (a : B166.Augment) (xs : List Char) : B186.Before :=
  if a ≠ .zero then .it []
  else .anga [] (.basic (match xs.getLast? with
    | some 'a' => .a
    | some 'i' => .i
    | some 'f' => .«ṛ»
    | some 'd' => .d
    | some 'm' => .m
    | some 'n' => .n
    | _ => .e))

def drops (r : Entry) (f : Frame) (k : Bool) : Bool :=
  match f.body, f.ending with
  | ['s'], next :: _ =>
    B186.neighbors (leftOfSic r.augment (stem r f k))
      (.suffix (if next = 'A' then .«ā» else .basic .t) [])
  | _, _ => false

/-- This equivalence depends on the sample. The deletion test itself
has no direct access to the marking. It sees the sounds and boundaries.
In particular, in the singular the i from sthā is in the aṅga whereas
the i of vṛt + iṭ is outside it. -/
-- connects: Panini.Batch.B152 | Panini.Batch.B186 | loss_iff | Nasal loss exposes short a before sic, feeding a second deletion.
-- connects: Panini.Batch.B005 | Panini.Batch.B186 | loss_iff | The kit choices can be read back from the fate of sic in the singular.
-- coverage: 8.2.26 | loss_iff | Sic disappears between d in bhid and the t of ta.
-- coverage: 8.2.27 | loss_iff | The exposed final a, substituted i and original ṛ license loss before ta, unlike iṭ or e.
theorem loss_iff (r : Entry) (f : Frame) :
    ∀ k ∈ paths r f, (drops r f k = true ↔ f = .sicSg ∧ k = true) := by
  cases r <;> cases f <;> first | decide | rename_i s; cases s <;> decide

/-- The ci example adds e as a trigger at the very first boundary.
Retain the existing scan for subsequent sites, including the second s
of the benedictive. -/
def suffixSounds (xs : List Char) (ys : List Char) : List Char :=
  match xs.getLast?, ys with
  | some 'e', 's' :: y :: tail =>
    let z := B175.code ((B194.internal .affix [.sound .e] []).pick false)
    z :: ItAugment.retroflex z (y :: tail)
  | _, _ => ItAugment.retroflex (xs.getLast?.getD 'a') ys

def ending (r : Entry) (f : Frame) (k : Bool) : List Char :=
  let middle := if drops r f k then [] else ItAugment.reduceLing f.body
  ItAugment.agree (suffixSounds (stem r f k)
    (ItAugment.insert r.augment ++ middle ++ f.ending))

/-- Either the surviving s or t from ta devoices d. A retained m of
gam or yam before s yields internal anusvāra. -/
def contact (xs ys : List Char) : List Char :=
  match xs.reverse, ys with
  | 'd' :: rev, 's' :: _ =>
    rev.reverse ++ [B175.code (B200.before .dental true false .s)]
  | 'd' :: rev, 't' :: _ =>
    rev.reverse ++ [B175.code (B200.before .dental true false .t)]
  | 'm' :: rev, 's' :: _ =>
    if B192.nasals .internal [] .labial (.sib .dental) [] = [.anusvara]
    then rev.reverse ++ ['M'] else xs
  | _, _ => xs

def core (r : Entry) (f : Frame) (k : Bool) : List Char :=
  let suffix := ending r f k
  contact (stem r f k) suffix ++ suffix

-- connects: Panini.Batch.B186 | Panini.Batch.B200 | bhid_contact | With or without sic the next khar sound devoices d.
-- coverage: 8.4.55 | bhid_contact | Dental d of bhid before the surviving s in liṅ or the exposed t of ta.
theorem bhid_contact :
    core .bhid .sicSg true = "Bitta".toList ∧
    core .bhid .blessing true = "BitsIzwa".toList := by decide

def withPreverb (r : Entry) (xs : List Char) : List Char :=
  match r, xs with
  | .gam, 'g' :: _ =>
    let m := B192.nasals B192.ordinary [.sib .dental, .vowel .a]
      .labial (.stop .velar .voiced) []
    ['s','a', if m = [.anusvara] then 'M' else 'm'] ++ xs
  | .gam, _ => "sam".toList ++ xs
  | .han, 'a' :: rest => B128.homogeneous [] .a .long .a .short rest
  | .yam .marry, 'a' :: rest | .stha, 'a' :: rest =>
    B128.homogeneous ['u','p'] .a .short .a .short rest
  | .yam _, 'a' :: rest =>
    B128.homogeneous ['u','d'] .a .long .a .short rest
  | _, _ => xs

def word (r : Entry) (f : Frame) (k : Bool) : String :=
  let xs := core r f k
  let augmented := if f = .blessing then xs else
    (B154.augment .ordinary false .lun (xs.headD 'a') xs.tail).1
  String.mk (withPreverb r augmented)

def forms (r : Entry) (f : Frame) : List String :=
  (paths r f).map (word r f)

-- connects: Panini.Batch.B005 | Panini.Batch.B194 | grade_contrasts | Two different failures of the kit test let guṇa and retroflexion apply.
theorem grade_contrasts :
    forms .bhid .blessing = ["BitsIzwa"] ∧ forms .bhid .sicSg = ["aBitta"] ∧
    forms .vrt .blessing = ["vartizIzwa"] ∧ forms .vrt .sicSg = ["avartizwa"] ∧
    forms .ci .blessing = ["cezIzwa"] ∧ forms .ci .sicSg = ["acezwa"] ∧
    forms .kr .blessing = ["kfzIzwa"] ∧ forms .kr .sicSg = ["akfta"] := by decide

-- connects: Panini.Batch.B005 | Panini.Batch.B192 | gam_pair | Internal anusvāra occurs exactly on the branch retaining root-final m.
-- coverage: 1.2.13 | gam_pair | Both the s-initial middle benedictive and middle sic allow the nasal and nasal-less forms.
-- coverage: 8.3.24 | gam_pair | Retained internal m of gam becomes anusvāra before s in both frames.
theorem gam_pair :
    forms .gam .blessing = ["saMgasIzwa", "saMgaMsIzwa"] ∧
    forms .gam .sicSg = ["samagata", "samagaMsta"] := by decide

-- connects: Panini.Batch.B154 | Panini.Batch.B128 | nasal_obligatory | Initial aṭ contracts with ā in both numbers after han or disclosure yam.
-- coverage: 1.2.14 | nasal_obligatory | Kit deletes the final n of han even where the dual ending blocks loss of sic.
-- coverage: 1.2.15 | nasal_obligatory | Under ud + ā the disclosure and lifting readings have opposite effects on m and sic.
theorem nasal_obligatory :
    forms .han .sicSg = ["Ahata"] ∧ forms .han .sicDu = ["AhasAtAm"] ∧
    forms (.yam .disclose) .sicSg = ["udAyata"] ∧
    forms (.yam .disclose) .sicDu = ["udAyasAtAm"] ∧
    forms (.yam .other) .sicSg = ["udAyaMsta"] := by decide

-- connects: Panini.Batch.B175 | Panini.Batch.B186 | short_i | Short i resulting from ā escapes guṇa and feeds loss of sic before ta.
theorem short_i :
    forms .stha .sicSg = ["upAsTita"] ∧ forms .stha .sicDu = ["upAsTizAtAm"] ∧
    forms .da .sicSg = ["adita"] ∧ forms .dha .sicSg = ["aDita"] := by decide

/-! ## Recovering a marker without seeing the derivation

Two ways of revealing an unmarked path suffice in this inventory. A
strong grade leaves e or the r of ar. Otherwise a retained m meets s.
Search for Ms together, since sam itself can contribute an unrelated M.
-/

def hasMs : List Char → Bool
  | 'M' :: 's' :: _ => true
  | _ :: tail => hasMs tail
  | [] => false

def recover (w : String) : Bool :=
  !(w.toList.contains 'e' || w.toList.contains 'r' || hasMs w.toList)

/-- A partial left inverse of realization, independent of the entry
and frame, on the image of all the admitted branches. -/
theorem recovery (r : Entry) (f : Frame) :
    ∀ k ∈ paths r f, recover (word r f k) = k := by
  cases r <;> cases f <;> try (rename_i s; cases s)
  all_goals decide

theorem accepts_iff (r : Entry) (f : Frame) (w : String) :
    w ∈ forms r f ↔ recover w ∈ paths r f ∧ word r f (recover w) = w := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
    rw [recovery r f k hk]
    exact ⟨hk, rfl⟩
  · rintro ⟨hk, hw⟩
    exact List.mem_map.mpr ⟨_, hk, hw⟩

theorem options_observable (r : Entry) (f : Frame) :
    (∃ u ∈ forms r f, ∃ v ∈ forms r f, u ≠ v) ↔
      (r = .gam ∧ f ≠ .sicDu) ∨ (r = .yam .marry ∧ f = .sicSg) := by
  have both : true ∈ paths r f ∧ false ∈ paths r f ↔
      (r = .gam ∧ f ≠ .sicDu) ∨ (r = .yam .marry ∧ f = .sicSg) := by
    cases r <;> cases f <;> first | decide | rename_i s; cases s <;> decide
  rw [← both]
  constructor
  · rintro ⟨u, hu, v, hv, hne⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    cases a <;> cases b
    · exact False.elim (hne rfl)
    · exact ⟨hb, ha⟩
    · exact ⟨ha, hb⟩
    · exact False.elim (hne rfl)
  · rintro ⟨ht, hf⟩
    refine ⟨word r f true, List.mem_map.mpr ⟨true, ht, rfl⟩,
      word r f false, List.mem_map.mpr ⟨false, hf, rfl⟩, ?_⟩
    intro h
    have contra := congrArg recover h
    rw [recovery r f _ ht, recovery r f _ hf] at contra
    contradiction

/-!
## When may either path be entered?

For ud + ā + yam in the lifting sense we assume the independent middle
licence discussed in the Kāśikā on 1.2.15. The Vasu gloss printed at
https://ashtadhyayi.com/sutraani/1/2/15 gives udāyata with long ā in the
disclosure example, agreeing with the dual in the Kāśikā and ā + a.
For the constructions below use the agent and argument tests directly.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.29.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.56.htm
-/

def marriage (frame : B011.Frame) (party : Nat) : List String :=
  if B011.choose .yam { frame with sense := .marriage party } (.finite .lung) = .atmane
  then forms (.yam .marry) .sicSg else []

-- connects: Panini.Batch.B011 | Panini.Batch.B005 | marriage_iff | Both and only the two realized outcomes require the same upa and agent identity.
-- coverage: 1.2.16 | marriage_iff | In the eligible marriage reading middle sic gives both nasal-less and nasal-retaining words.
-- coverage: 1.3.56 | marriage_iff | Either word in this middle analysis requires upa and a marrying agent.
theorem marriage_iff (frame : B011.Frame) (party : Nat) (w : String) :
    w ∈ marriage frame party ↔
      (frame.preverbs = [.upa] ∧ party = frame.actor) ∧
        (w = "upAyata" ∨ w = "upAyaMsta") := by
  have words : forms (.yam .marry) .sicSg = ["upAyata", "upAyaMsta"] := by decide
  unfold marriage
  rw [words]
  split
  · rename_i h
    simp [((B011.upa_yam_iff frame .lung party).mp h).1,
      ((B011.upa_yam_iff frame .lung party).mp h).2]
  · rename_i h
    exact iff_of_false List.not_mem_nil fun hw =>
      h ((B011.upa_yam_iff frame .lung party).mpr hw.1)

def intransitive (gam : Bool) (args : List B009.Argument) : List String :=
  let r : B009.Root := if gam then .gam else .han
  let frame : B009.Frame :=
    { left := [.augment, .upasarga (if gam then .sam else .aa)], args := args }
  if B009.plain r frame ⟨.prathama, .singular⟩ = some .ta then
    forms (if gam then .gam else .han) .sicSg
  else []

-- connects: Panini.Batch.B009 | Panini.Batch.B005 | transitivity | A karman precludes both outputs for sam + gam and the single output for ā + han under these grants.
-- coverage: 1.3.28 | transitivity | For ā + han the intransitive grant is checked before deriving āhata.
-- coverage: 1.3.29 | transitivity | For sam + gam the intransitive grant survives intervening aṭ and licenses both aorists.
theorem transitivity (gam : Bool) (args : List B009.Argument) :
    intransitive gam args =
      if B009.akarmaka args then
        if gam then ["samagata", "samagaMsta"] else ["Ahata"]
      else [] := by
  cases gam <;> cases h : B009.akarmaka args <;>
    simp [intransitive, B009.plain, B009.offer, B009.lexical, B009.independent,
      B009.preverb, B009.conditioned, B009.samSeries, h] <;> decide

/-! ## A control with the same grade site and a different source of kit

Here the caller selects a licensed ktvā and supplies the iṭ decision.
The theorem on arbitrary onsets and a single coda is about the regular
guṇa step only, prior to any other root or contact rules. The complete
spellings below use only seṭ roots with no further change at this site.
This compares the default with obligatory retention for mṛd and mṛḍ
and Kāśyapa's optional treatment of tṛṣ, mṛṣ and kṛś.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.18.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.7.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.25.htm
-/

def gerundGrades (r : B005.Root) (hasIt : Bool) : List (List Char) :=
  let body := if hasIt then "itvA".toList else "tvA".toList
  (B005.ktva r hasIt).paths.map (grade r body)

def closedR (o : List Sound) (last : Sound) : B005.Root := ⟨o, .«ṛ», [last]⟩

def strong (o : List Sound) (last : Sound) : List Char :=
  o.map B175.code ++ ['a', 'r', B175.code last]

-- connects: Panini.Grammar.Perfect | Panini.Batch.B175 | grade_closed | The same root transcription locates the light penultimate regardless of onset size.
-- coverage: 7.3.86 | grade_closed | Regular guṇa of short ṛ before a single consonant in an unmarked ārdhadhātuka environment.
theorem grade_closed (o : List Sound) (last : Sound)
    (hc : B175.consonants.contains (B175.code last)) (text : List Char) (k : Bool) :
    grade (closedR o last) text k =
      if k then Grammar.Perfect.slp (closedR o last) else strong o last := by
  have eqn : Grammar.Perfect.slp (closedR o last) =
      o.map B175.code ++ ['f', B175.code last] := rfl
  unfold grade
  rw [eqn]
  cases k
  · simpa [List.append_assoc, strong, B175.guna] using (B175.lightAndPuk (o.map B175.code) 'f' (B175.code last)
      (affix text false) rfl (by decide) hc).1
  · have other : o.map B175.code ++ ['f', B175.code last] ≠ ['j','A','g','f'] := by
      intro h
      have rev := congrArg List.reverse h
      rw [List.reverse_append] at rev
      change B175.code last :: 'f' :: _ = 'f' :: 'g' :: _ at rev
      exact (by decide : 'f' ≠ 'g') (List.cons.inj (List.cons.inj rev).2).1
    have noGrade : (affix text true).openGrade = false := rfl
    simp [B175.regular, noGrade, B175.jagrLicense, other]

-- connects: Panini.Batch.B005 | Panini.Batch.B175 | only_strong_iff | A unique ar output in the regular grade step recovers the augmented default, excluding both kinds of kit exception.
-- coverage: 1.2.18 | only_strong_iff | Exactly the seṭ default outside the B005 exceptions forces guṇa of closed short ṛ.
theorem only_strong_iff (o : List Sound) (last : Sound)
    (hc : B175.consonants.contains (B175.code last)) (hasIt : Bool) :
    gerundGrades (closedR o last) hasIt = [strong o last] ↔
      hasIt = true ∧ closedR o last ∉ B005.mrdGroup ++ B005.rudGroup ∧
        B005.nasalTail [last] = false ∧
        closedR o last ∉ B005.vancGroup ++ B005.kasyapaGroup := by
  have different : Grammar.Perfect.slp (closedR o last) ≠ strong o last := by
    intro h
    have hl := congrArg List.length h
    simp [Grammar.Perfect.slp, strong, closedR] at hl
  rw [← show (closedR o last).coda = [last] from rfl, ← B005.ktvaLoss]
  unfold gerundGrades
  cases B005.ktva (closedR o last) hasIt <;>
    simp [B005.Status.paths, grade_closed o last hc, different]

def augmentedGerund (r : B005.Root) : List String :=
  (gerundGrades r true).map fun xs => String.mk (xs ++ "itvA".toList)

-- coverage: 1.2.7 | gerund_contrasts | The two m-initial exceptions with dental and retroflex final stops keep ṛ.
-- coverage: 1.2.25 | gerund_contrasts | Under Kāśyapa all three roots permit both grades with the same iṭ.
theorem gerund_contrasts :
    augmentedGerund Entry.vrt.root = ["vartitvA"] ∧
    augmentedGerund (closedR [.m] .d) = ["mfditvA"] ∧
    augmentedGerund (closedR [.m] .«ḍ») = ["mfqitvA"] ∧
    augmentedGerund (closedR [.t] .«ṣ») = ["tfzitvA", "tarzitvA"] ∧
    augmentedGerund B005.mrsh = ["mfzitvA", "marzitvA"] ∧
    augmentedGerund (closedR [.k] .«ś») = ["kfSitvA", "karSitvA"] := by decide

end Panini.Derivation.KitOptions
