import Panini.Grammar.Compound
import Panini.Grammar.Paradigm
import Panini.Batch.B011
import Panini.Batch.B033
import Panini.Batch.B034
import Panini.Batch.B049
import Panini.Batch.B061
import Panini.Batch.B062
import Panini.Batch.B127
import Panini.Batch.B152
import Panini.Batch.B153
import Panini.Batch.B155
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B179
import Panini.Batch.B186
import Panini.Batch.B192
import Panini.Batch.B199

/-!
# Which ending is still present?

Short derivations following the Kāśikā and Nyāsa, with B031 tracking
the identity of the affected affix. The input analysis supplies the
lexical reading, voice eligibility and tense. Word forms are unaccented
and shown at pause, except for the internal contact with an auxiliary.
The different positions of loss are crucial. A deleted cli cannot be
resolved as a vikaraṇa, a deleted sic cannot take iṭ, and the liṭ
suppressed after ām does not suppress the auxiliary's own personal ending.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.79.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.80.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.82.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.83.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.85.htm
-/

namespace Panini.Derivation.SuffixRetention
open Batch Grammar

/-!
## Two distinct ta endings

Positive augmented luṅ. We select the iṭ-bearing treatment of retained
sic for tan and san as in the examples on 79. The second plural active
is a local control for the surface ta of the third singular middle.
No assertion of every pada's availability in each sense is intended.
The B034 initial replacement is independent of the ending in this
ordinary, nonexceptional class. Long ā and aspirated th are A and T
where the earlier batches expect one character per sound.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.44.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.37.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.42.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.41.htm
-/

inductive Root where
  | tan | san
  deriving DecidableEq, Repr

def Root.nasal : Root → B153.NasalRoot
  | .tan => .tan | .san => .san

def Root.sic : Root → B031.SicRoot
  | .tan => .tan | .san => .san

def Root.stem : Root → B034.Stem
  | .tan => .plain [.t,.a,.n] true
  | .san => .plain [.s,.a,.n] true

inductive Position where
  | middleThird | middleSecond | activePlural
  deriving DecidableEq, Repr

def Position.slot : Position → B031.Ending
  | .middleThird => ⟨.atmane,.third,.sg⟩
  | .middleSecond => ⟨.atmane,.second,.sg⟩
  | .activePlural => ⟨.parasmai,.second,.pl⟩

def secondary (e : B031.Ending) : B062.Sounds :=
  B062.secondary (if e.pada = .parasmai then .para else .atma)
    (match e.person with | .third => .prathama | .second => .madhyama | .first => .uttama)
    (match e.number with | .sg => .sg | .du => .du | .pl => .pl)

def retained (r : Root) (aspirated : Bool) : List String :=
  let x : Sound := if aspirated then .th else .t
  let rank : B199.Rank := if aspirated then .second else .first
  if B194.inflect .affix [.sound .i] [.sound x] = [.sound .i,.sound .«ṣ»,.sound x] then
    let joint := B199.contact .internal .retroflex .sib .dental (.stop rank)
    let pre := "a" ++ String.mk r.nasal.bare ++ "i"
    match joint with
    | (.«ṣ», .«ṭ») => [pre ++ "ṣṭa"]
    | (.«ṣ», .«ṭh») => Paradigm.pause (pre ++ "ṣṭhās")
    | _ => []
  else []

/-- The dental is now adjacent. San is in the lengthening group at
6.4.42. Tan instead loses its nasal before the ṅit dental. -/
def exposed (r : Root) (aspirated : Bool) : List String :=
  let onset := if aspirated then 'T' else 't'
  let stems := if r.nasal.trio then [String.mk r.nasal.onset ++ "ā"]
    else B152.finalNasal (String.mk r.nasal.bare) (.other onset .ngit)
  stems.flatMap fun b => Paradigm.pause ("a" ++ b ++ (if aspirated then "thās" else "ta"))

def aorist (r : Root) (p : Position) : List String :=
  if B034.initialReplacement r.stem = .sic then
    let dental := match secondary p.slot with
      | [.t,.a] => some false | [.th,.aa,.s] => some true | _ => none
    (B031.sic r.sic p.slot).flatMap fun a => dental.toList.flatMap fun asp =>
      match a with
      | .keep => retained r asp
      | .luk => exposed r asp
      | _ => []
  else []

-- connects: Panini.Batch.B031 | Panini.Batch.B062 | same_ta | The identical secondary ta has distinct effects on sic according to its place in the personal paradigm.
-- connects: Panini.Batch.B152 | Panini.Batch.B153 | same_ta | Tan loses n and san lengthens when the ṅit dental reaches the root.
-- connects: Panini.Batch.B194 | Panini.Batch.B199 | same_ta | Retaining sic with iṭ yields an internal ṣ followed by a retroflex stop.
-- coverage: 2.4.79 | same_ta | Optional loss after tan and san before middle ta and thās, excluding the second plural active ta.
theorem same_ta (r : Root) :
    secondary Position.middleThird.slot = secondary Position.activePlural.slot ∧
    aorist r .middleThird = aorist r .activePlural ++
      [if r = .tan then "atata" else "asāta"] ∧
    aorist r .activePlural = [if r = .tan then "ataniṣṭa" else "asaniṣṭa"] ∧
    aorist r .middleSecond =
      if r = .tan then ["ataniṣṭhāḥ","atathāḥ"] else ["asaniṣṭhāḥ","asāthāḥ"] := by
  cases r <;> decide

/-- Even for a fixed root, passing only the sounds of the personal ending
to the next step discards information needed for the set of outputs. -/
theorem no_surface_test (r : Root) :
    ¬ ∃ render : B062.Sounds → List String, ∀ p : Position,
      render (secondary p.slot) = aorist r p := by
  rintro ⟨render,h⟩
  have impossible := h .middleThird
  rw [(same_ta r).1, h .activePlural, (same_ta r).2.1] at impossible
  simpa using congrArg List.length impossible

/-!
## Luṅ of gam, third plural active

Mantra versus ordinary speech, excluding the Brāhmaṇa extension and
prohibitions with mā. In the ordinary reading the surviving cli becomes
aṅ. In the mantra the ṅit personal ending directly follows gam. In both
cases we begin with the secondary jh after i loss. The ending becomes
ant and the final cluster loses its t. We represent the augment by a.
The guard that the personal ending is directly adjacent to the root
determines which of two different contexts 6.4.98 actually sees.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.43.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.55.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.98.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.3.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.97.htm
-/

def register : B031.Register → B034.Register
  | .ordinary => .ordinary | .mantra => .vedic

/-- Some a records a resolved substitute, none records early deletion.
An empty outer list means that there is no luṅ frame at this site. -/
def gamPaths (reg : B031.Register) (l : B034.Lakara) : List (Option B034.Substitute) :=
  (B034.insertCli .gam l .jhi).toList.flatMap fun f =>
    if B031.li reg (.cli "gam") = .luk then [none]
    else (B034.resolve f (register reg)).map fun step => some step.infixSlot

def gamEnding : Option (List Char × String) := do
  let slot ← match secondary ⟨.parasmai,.third,.pl⟩ with
    | [.jh] => some ['J'] | _ => none
  let ending := B159.jhEdit (.simple "gam".toList) slot
  let phones ← ending.mapM fun c => match c with
    | 'a' => some (B186.Phone.basic .a)
    | 'n' => some (.basic .n)
    | 't' => some (.basic .t)
    | _ => none
  let result ← (B186.padaLopa phones).mapM fun x => match x with
    | .basic .a => some 'a' | .basic .n => some 'n' | .basic .t => some 't' | _ => none
  return (ending, String.mk result)

def gamForms (reg : B031.Register) (l : B034.Lakara) : List String :=
  (gamPaths reg l).flatMap fun step =>
    gamEnding.toList.flatMap fun (ending, closing) =>
      let stem := fun ending mark => String.mk
        (B155.lopa (if reg = .mantra then .vedic else .ordinary) ['a'] "gam".toList ending mark)
      match step with
      | none => [stem ending .ngit ++ closing]
      | some .ang => B127.realize (stem ['a'] .ang) (.internal .short) (.plain .a) (closing.drop 1)
      | _ => []

-- connects: Panini.Batch.B031 | Panini.Batch.B034 | gam_iff | Early loss in mantras prevents the otherwise obligatory aṅ after gam.
-- connects: Panini.Batch.B155 | Panini.Batch.B159 | gam_iff | Only direct contact with the vowel of ant deletes the penultimate vowel of gam.
-- coverage: 2.4.80 | gam_iff | The augmented third plural of gam contrasts agman with agaman in the two registers.
-- coverage: 6.4.98 | gam_iff | The aṅ route blocks penultimate loss despite a vowel-initial ṅit affix.
theorem gam_iff (reg : B031.Register) (l : B034.Lakara) (w : String) :
    w ∈ gamForms reg l ↔ l = .lung ∧
      ((reg = .mantra ∧ w = "agman") ∨ (reg = .ordinary ∧ w = "agaman")) := by
  have h : gamForms reg l = if l = .lung then
      [if reg = .mantra then "agman" else "agaman"] else [] := by
    cases reg <;> cases l <;> rfl
  rw [h]
  cases reg <;> cases l <;> simp

/-!
## The two disappearances in īkṣāñcakre

The Nyāsa on 81 describes the loss of the first liṭ, then an ordinary
nominal su on the indeclinable ām formation, followed by the auxiliary.
B033 presents the result of auxiliary selection with only the surviving
liṭ. We check the conditions for this compression independently, including
a homophonous root control. Treat ām as in svarādi per the Nyāsa. The
ordinary third singular sample supplies the perfect stems cakr, babhūv and
ās, with B011 deciding pada and B061 supplying the endings. The frame is
used only for voice, with no preverbs inserted by this procedure.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.36.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.40.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.63.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm
-/

def gap (reg : B031.Register) (p : B031.Predecessor) (host : B031.Host) : List (List String) :=
  (B031.external host (.sup .nom .sg)).map fun a =>
    (B031.li reg (.lit p)).visible "liṭ" ++ a.visible "su"

-- coverage: 2.4.81 | empty_gap | The original liṭ fails to remain only after morphological ām, independently of register.
-- coverage: 2.4.82 | empty_gap | The second deletion requires indeclinable status for the first constituent, under the simple host analysis.
theorem empty_gap (reg : B031.Register) (p : B031.Predecessor) (indecl : Bool) :
    [] ∈ gap reg p (if indecl then .simpleAvyaya else .ordinary) ↔
      indecl = true ∧ ∃ stem, p = .withAm stem := by
  cases p <;> cases indecl <;> simp [gap, B031.li, B031.external, B031.Action.visible]

def nasalContact (a : B011.Auxiliary) : List String :=
  let x : B192.Phone := match a with
    | .kr => .stop .palatal .tenuis | .bhu => .stop .labial .voicedAsp | .asRoot => .vowel .aa
  let next : Sound := match a with | .kr => .c | .bhu => .bh | .asRoot => .a
  let left := [B192.Phone.vowel .ii,.stop .velar .tenuis,.sib .retroflex,.vowel .aa]
  (B192.nasals B192.ordinary left .labial x []).flatMap fun result =>
    match result with
    | .nasal .labial => ["m"]
    | .anusvara => (B200.parasavarna .anusvara next true).filterMap fun y =>
      match y with
      | .anusvara => some "ṃ" | .bare .«ñ» => some "ñ" | .bare .m => some "m"
      | _ => none
    | _ => []

def readAux : String → Option B011.Auxiliary
  | "kf" => some .kr | "BU" => some .bhu | "as" => some .asRoot | _ => none

def finiteAux (f : B011.Frame) (a : B011.Auxiliary) : B011.Pada × String :=
  let stem := match a with | .kr => "cakr" | .bhu => "babhūv" | .asRoot => "ās"
  let p := B011.choose .iks f (.am a)
  let aff := match p with
    | .atmane => B061.middle .lit .praSg
    | .parasmai => B061.perfectActive .praSg
  (p,stem ++ aff.text)

def spellPerfect (f : B011.Frame) : B033.Form → List (B011.Pada × String)
  | [.stem (.add (.bare (.verb "Ikz")) .Am),.stem (.bare (.verb aux)),.tense .liT] =>
    if [] ∈ gap .ordinary (.withAm "īkṣ") .simpleAvyaya then
      (readAux aux).toList.flatMap fun a =>
        let (p,verb) := finiteAux f a
        (nasalContact a).map fun m => (p,"īkṣā" ++ m ++ verb)
    else []
  | _ => []

def perfect (f : B011.Frame) : List (B011.Pada × String) :=
  (B033.constructions (B033.root "Ikz") .liT false).flatMap (spellPerfect f)

-- connects: Panini.Batch.B033 | Panini.Batch.B031 | perfect_eq | The licensed ām series checks loss after the first member and retains the suffix on its own auxiliary.
-- connects: Panini.Batch.B011 | Panini.Batch.B061 | perfect_eq | The base's middle voice is transmitted only to kṛ, changing the actual ending after ām.
-- connects: Panini.Batch.B192 | Panini.Batch.B200 | perfect_eq | Pada-final m allows two spellings before c or bh but remains m before the vowel.
-- coverage: 1.3.63 | perfect_eq | Only the kṛ auxiliary receives the middle third singular ending in the īkṣ series.
-- coverage: 2.4.81 | perfect_eq | The ām of īkṣ licenses auxiliary contact after checking the silent original liṭ and su.
theorem perfect_eq (f : B011.Frame) :
    perfect f = [(.atmane,"īkṣāṃcakre"),(.atmane,"īkṣāñcakre"),
      (.parasmai,"īkṣāṃbabhūva"),(.parasmai,"īkṣāmbabhūva"),(.parasmai,"īkṣāmāsa")] := by
  rfl

example : gap .ordinary (.root "śām") .simpleAvyaya = [["liṭ"]] ∧
    gap .ordinary (.withAm "īkṣ") .ordinary = [["su"]] := ⟨rfl,rfl⟩

/-!
## External singular probes of two avyayībhāva readings

Use the ordinary binary route of Grammar.Compound with particle upa or
su. The input supplies already suitable stem spellings with a simple
boundary and no further lexical adjustments. In particular the join of
the two stems is just concatenation here. On the resulting short-a base
we use only the retained ṭā, ṅasi and ṅi, and the independently assigned
am (the same short-a contact as in the accusative singular). An external
probe is a test on a candidate case, not a derivation of that case from
a verb. The possibilities at pause must be distinguished from variation
in the choice of affix.
-/

def caseIndex : B031.Case → Fin 7
  | .nom => 0 | .acc => 1 | .ins => 2 | .dat => 3
  | .abl => 4 | .gen => 5 | .loc => 6

def compoundStem (q : Compound.Pair) (s : Compound.Sense) :=
  Compound.stem (q.ordered s.particle 6)

def outer (q : Compound.Pair) (s : Compound.Sense) (c : B031.Case) : List B031.Action :=
  (Compound.ordinary q s (B018.selectSup (caseIndex c) .eka)).filterMap Compound.Outcome.action?

def spellOuter (stem : String) (c : B031.Case) (a : B031.Action) : List String :=
  let b := String.mk stem.toList.dropLast
  match a, c with
  | .luk, _ => [stem]
  | .keep, .ins => Paradigm.forms b .neuter .instr .sg
  | .keep, .abl => Paradigm.forms b .neuter .abl .sg
  | .keep, .loc => Paradigm.forms b .neuter .loc .sg
  | .replaceAm, _ => Paradigm.forms b .neuter .acc .sg
  | _, _ => []

def compoundForms (q : Compound.Pair) (s : Compound.Sense) (c : B031.Case) : List String :=
  (outer q s c).flatMap (spellOuter (compoundStem q s) c)

theorem outer_eq (q : Compound.Pair) (s : Compound.Sense) (c : B031.Case) :
    outer q s c = if q.eligible s.particle then
      if (compoundStem q s).toList.getLast? = some 'a' then B031.aFinalCases s.kind c
      else [.luk] else [] := by
  unfold outer
  rw [Compound.ordinary_exact]
  have hc : Compound.caseOf (caseIndex c) = c := by cases c <;> rfl
  cases h : q.eligible s.particle <;>
    simp [h, Compound.action_recovery, Compound.actions, Compound.slot_agrees,
      Compound.numberOf, B031.external, hc, compoundStem]

-- coverage: 2.4.82 | non_a | An eligible upa or su compound without final short a retains the full stem with every external singular ending suppressed.
theorem non_a (q : Compound.Pair) (s : Compound.Sense) (c : B031.Case)
    (h : (compoundStem q s).toList.getLast? ≠ some 'a') :
    compoundForms q s c = if q.eligible s.particle then [compoundStem q s] else [] := by
  rw [compoundForms, outer_eq]
  split <;> simp [h, spellOuter]

def keepWords (b : String) (s : Compound.Sense) : B031.Case → List String
  | .ins => Paradigm.forms b .neuter .instr .sg
  | .abl => Paradigm.forms b .neuter .abl .sg
  | .loc => if s = .proximity then Paradigm.forms b .neuter .loc .sg else []
  | _ => []

-- connects: Panini.Grammar.Compound | Panini.Grammar.Paradigm | short_a | Eligible ordered formations proceed from external case alternatives all the way to forms at pause.
-- coverage: 2.4.83 | short_a | The ablative of a short-a avyayībhāva retains the supplied ending, with am available for all other external singular probes.
-- coverage: 2.4.84 | short_a | Instrumental has both routes. Locative retains its own ending as an option only in proximity among these two readings.
theorem short_a (q : Compound.Pair) (s : Compound.Sense) (c : B031.Case)
    (e : q.eligible s.particle = true)
    (h : (compoundStem q s).toList.getLast? = some 'a') :
    let b := String.mk (compoundStem q s).toList.dropLast
    compoundForms q s c =
      keepWords b s c ++ (if c = .abl then [] else Paradigm.forms b .neuter .acc .sg) := by
  simp only [compoundForms, outer_eq, h, e, ↓reduceIte]
  cases c <;> cases s <;> simp [keepWords, B031.aFinalCases, Compound.Sense.kind, spellOuter]

/-- Identify the substitute by its sound even when the input case was
instrumental or locative. Neither pause spelling of the ablative can
be misclassified as a substitute. -/
theorem am_iff (q : Compound.Pair) (s : Compound.Sense) (c : B031.Case)
    (h : (compoundStem q s).toList.getLast? = some 'a') :
    let b := String.mk (compoundStem q s).toList.dropLast
    b ++ "am" ∈ compoundForms q s c ↔ q.eligible s.particle = true ∧ c ≠ .abl := by
  let b := String.mk (compoundStem q s).toList.dropLast
  have hw : b ++ "am" ∈ Paradigm.forms b .neuter .acc .sg := by
    simp only [Paradigm.forms, Paradigm.tails]
    cases Integration.Retroflex.nasalAfter b == 'R' <;> exact List.mem_cons_self
  cases e : q.eligible s.particle
  · simp [compoundForms, outer_eq, e]
  rw [short_a q s c e h]
  change b ++ "am" ∈ keepWords b s c ++
    (if c = .abl then [] else Paradigm.forms b .neuter .acc .sg) ↔ _
  cases s <;> cases c <;>
    simp [keepWords, ← Paradigm.mem_search_iff, Paradigm.search_exact hw, Paradigm.readings]

theorem two_sounds_one_choice (q : Compound.Pair) (s : Compound.Sense) (c : B031.Case)
    (e : q.eligible s.particle = true)
    (h : (compoundStem q s).toList.getLast? = some 'a') :
    (compoundForms q s c).length = 2 ∧ (outer q s c).length = 1 ↔ c = .abl := by
  rw [short_a q s c e h, outer_eq]
  simp only [e, h, ↓reduceIte]
  cases s <;> cases c <;> simp [keepWords, B031.aFinalCases, Compound.Sense.kind,
    Paradigm.alternatives]

example :
    let q := Compound.sample "kumbha" (.sup (B018.selectSup 5 .eka))
    compoundForms q .proximity .ins = ["upakumbhena","upakumbham"] ∧
    compoundForms q .proximity .loc = ["upakumbhe","upakumbham"] ∧
    compoundForms q .proximity .abl = ["upakumbhāt","upakumbhād"] ∧
    compoundForms { q with graph := [] } .proximity .loc = [] := by decide

example :
    compoundForms (Compound.sample "madra" (.sup (B018.selectSup 5 .bahu))) .prosperity .loc =
      ["sumadram"] ∧
    compoundForms (Compound.sample "giri" (.sup (B018.selectSup 5 .eka))) .proximity .abl =
      ["upagiri"] := by decide

/-!
## The future of kṛ and the loss of information about pada

Plain, unprefixed agentive kṛ, excluding independent triggers of a
particular pada. The agent and the intended recipient of the result
determine the ordinary choice. The guṇa stem kar and absence of iṭ are
supplied here. Use the non-bha extension to ḍit in the commentaries on
2.4.85 and 6.4.143. Apply the deletion to the local tās segment, which
contains the final vowel of the whole base. The second singular tests
the unreplaced ending. The forecast has the units and boundary of B049.
No output here on a same-day reading means no luṭ prediction.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.72.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.33.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.143.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.50.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.51.htm
-/

inductive Subject where
  | third (n : B031.Num) | addressee
  deriving DecidableEq, Repr

def Subject.slot (p : B031.Pada) : Subject → B031.Ending
  | .third n => ⟨p,.third,n⟩
  | .addressee => ⟨p,.second,.sg⟩

def surfaceTail (xs : List Char) : List String :=
  let render := fun x => match x with
    | 'A' => "ā" | 'O' => "au" | c => String.singleton c
  Paradigm.pause ("kar" ++ String.join (xs.map render))

def afterTas : B031.LutEnding → List String
  | .da => surfaceTail (B158.ditEdit true "tAs".toList ++ ['A'])
  | .rau => surfaceTail (B179.joinAt (.specialS (.tas [])) false ['r','O'])
  | .ras => surfaceTail (B179.joinAt (.specialS (.tas [])) false ['r','a','s'])
  | .unchanged ⟨p,.second,.sg⟩ =>
    let endSounds := if p = .atmane then B062.middleE .madhyama .sg
      else B062.raw .para .madhyama .sg
    let ending := endSounds.filterMap fun x => match x with
      | .s => some 's' | .e => some 'e' | .i => some 'i' | _ => none
    surfaceTail (B179.joinAt (.specialS (.tas [])) false ending)
  | _ => []

def voice (actor beneficiary : Nat) : B031.Pada :=
  if B011.forAgent .kr {actor, beneficiary} then .atmane else .parasmai

def future (t : B049.Forecast) (lastToday actor beneficiary : Nat)
    (subject : Subject) : List String :=
  if .lut ∈ B049.finite t lastToday .plain then
    match B033.future (B033.root "kf") .luT with
    | some (.add _ .tAsi) =>
      afterTas (B031.lut (subject.slot (voice actor beneficiary)))
    | _ => []
  else []

def prediction (p : B031.Pada) : Subject → String
  | .third .sg => "kartā"
  | .third .du => "kartārau"
  | .third .pl => "kartāraḥ"
  | .addressee => if p = .atmane then "kartāse" else "kartāsi"

-- connects: Panini.Batch.B031 | Panini.Batch.B158 | future_iff | The ḍā replacement alone calls for ṭi deletion in the periphrastic future.
-- connects: Panini.Batch.B031 | Panini.Batch.B179 | future_iff | Replacement by rau or ras and retention of a second singular yield different triggers for s deletion.
-- connects: Panini.Batch.B049 | Panini.Batch.B033 | future_iff | Only a wholly later-day forecast admits luṭ and hence the tāsi series in this plain reading.
-- coverage: 2.4.85 | future_iff | Third-person luṭ in both padas is realized in number order, with a second singular control.
-- coverage: 3.3.15 | future_iff | Plain kṛ requires all proposed times beyond the last tick of today to show these luṭ forms.
-- coverage: 7.4.51 | future_iff | The r of rau and ras removes the preceding s in the dual and plural.
theorem future_iff (t : B049.Forecast) (lastToday actor beneficiary : Nat) (s : Subject)
    (w : String) :
    w ∈ future t lastToday actor beneficiary s ↔
      (∀ d ∈ B049.delays t, lastToday < d) ∧ w = prediction (voice actor beneficiary) s := by
  rw [← B049.later_day_iff, future]
  split
  · rename_i h
    rw [and_iff_right h]
    cases voice actor beneficiary <;> cases s with
    | third n => cases n <;> exact List.mem_singleton
    | addressee => exact List.mem_singleton
  · rename_i h
    simp [h]

private theorem equal_prediction (p q : B031.Pada) (s u : Subject) :
    prediction p s = prediction q u ↔ s = u ∧ (s = .addressee → p = q) := by
  cases p <;> cases q <;> cases s <;> cases u <;>
    repeat' first | rename_i n; cases n
  all_goals decide

/-- Invert a form in a different analysis. The addressee permits
recovery of the relation between agent and beneficiary. In the third
person only number survives, even across different contexts. -/
-- connects: Panini.Batch.B011 | Panini.Batch.B031 | future_recovery | Third-person luṭ hides whether the result was intended for the agent, while the second singular retains this distinction.
theorem future_recovery {t : B049.Forecast} {day a b : Nat} {s : Subject} {w : String}
    (hw : w ∈ future t day a b s) (v : B049.Forecast) (limit x y : Nat) (u : Subject) :
    w ∈ future v limit x y u ↔
      (∀ d ∈ B049.delays v, limit < d) ∧ s = u ∧ (s = .addressee → (a = b ↔ x = y)) := by
  rw [future_iff, ((future_iff ..).mp hw).2, equal_prediction]
  have hv : voice a b = voice x y ↔ (a = b ↔ x = y) := by
    by_cases h : a = b <;> by_cases k : x = y <;>
      simp [voice, B011.forAgent, B011.mark, show (b = a) ↔ (a = b) from eq_comm,
        show (y = x) ↔ (x = y) from eq_comm, h, k]
  simp only [hv]

example :
    future ⟨3, [5]⟩ 2 1 1 (.third .du) = ["kartārau"] ∧
    future ⟨3, [5]⟩ 2 1 2 (.third .du) = ["kartārau"] ∧
    future ⟨3, [5]⟩ 2 1 1 .addressee = ["kartāse"] ∧
    future ⟨3, [5]⟩ 2 1 2 .addressee = ["kartāsi"] ∧
    future ⟨3, [2]⟩ 2 1 1 (.third .pl) = [] := by decide

end Panini.Derivation.SuffixRetention
