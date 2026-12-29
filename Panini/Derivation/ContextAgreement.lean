import Panini.Derivation.LupAgreement
import Panini.Grammar.Personal
import Panini.Grammar.VowelJunction
import Panini.Batch.B022
import Panini.Batch.B023
import Panini.Batch.B068
import Panini.Batch.B072
import Panini.Batch.B081
import Panini.Batch.B169

/-!
# What context contributes to reference and agreement

In 1.2.56–57 we test the Kāśikā's examples of ordinary usage, not new
obligatory affix rules. In 1.2.59–63 separate the referent count from
the **grammatical** number passed to later inflection. Words are given
separately at pause, without accent or external sandhi. Alternative
spellings of Vedic recitation are outside the analysis.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.56.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.57.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.59.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.60.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.61.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.62.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.2.63.htm
-/

namespace Panini.Derivation.ContextAgreement

open Batch Grammar
open B007 (Number TimeWord Star)

/-! ## The requested individual

Take only the compound and patronymic options in the two requests to
bring someone. The relation is genitive possession or descent respectively.
Assume the regular first-member loss of n in rājan, the aṇ spelling
operation of B076 and the fixed imperative ānaya. Extra words represent
ordinary masculine short-a qualities of the requested person, supplied
without their final a. The choice of whom to bring is tested against the
small scene in B007. No inference to an arbitrary social relation is made.
-/

def designations (related : Bool) : B007.Command → List String
  | .rajapurusa =>
    (B022.readings (B022.basic "rājan" 0) (B022.basic "puruṣa" 1)
      .possession .usual related).filterMap fun candidate => do
        let (x, y) ← candidate
        let (sub, head) := B023.dependentOrder x y .left
        guard (sub = "rājan")
        return B076.strip sub ++ head
  | .aupagava =>
    (B068.derive "upagu" {} related (.descent 1) false).filterMap fun path =>
      if path = [.«aṇ»] then some (B076.aStem "upagu") else none

def request (q : B007.Command) (related : Bool) (qualities : List String) : List (List String) :=
  (designations related q).flatMap fun stem =>
    (LupAgreement.phrase .acc B007.district (B076.strip stem)
      (qualities.map LupAgreement.Attribute.quality)).map (· ++ ["ānaya"])

def target : B007.Command → B007.Person
  | .rajapurusa => .servant
  | .aupagava => .descendant

def object : B007.Command → String
  | .rajapurusa => "rājapuruṣam"
  | .aupagava => "aupagavam"

-- connects: Panini.Batch.B022 | Panini.Derivation.LupAgreement | request_iff | A related genitive compound supplies the masculine accusative head and agreeing qualifiers.
-- connects: Panini.Batch.B068 | Panini.Derivation.LupAgreement | request_iff | The genitive descent analysis of Upagu selects aṇ and feeds the same case computation.
theorem request_iff (q : B007.Command) (related : Bool) (qualities words : List String) :
    words ∈ request q related qualities ↔ related = true ∧
      ∃ modifiers, LupAgreement.concord .acc .sg qualities modifiers ∧
        words = object q :: modifiers ++ ["ānaya"] := by
  have hh : designations related q =
      if related then [match q with
        | .rajapurusa => "rājapuruṣa" | .aupagava => "aupagava"] else [] := by
    cases q <;> cases related <;> rfl
  have hd (stem : String) : LupAgreement.phrase .acc B007.district stem
      (qualities.map .quality) =
      (Paradigm.forms stem .masc .acc .sg).flatMap fun w =>
        (LupAgreement.phrases .acc B007.district (qualities.map .quality)).map (w :: ·) := rfl
  have hc (xs : List String) :
      xs ∈ LupAgreement.phrases .acc B007.district (qualities.map .quality) ↔
      LupAgreement.concord .acc .sg qualities xs :=
    LupAgreement.direct_concord .acc .singular qualities xs
  have hr : Paradigm.forms (B076.strip "rājapuruṣa") .masc .acc .sg = ["rājapuruṣam"] := rfl
  have ha : Paradigm.forms (B076.strip "aupagava") .masc .acc .sg = ["aupagavam"] := rfl
  cases q <;> cases related <;>
    simp [request, hh, hd, hr, ha, hc, object, Function.comp_def, eq_comm]

-- coverage: 1.2.56 | response_iff | In both bring-commands the observed related individual excludes the source, the entire head class and a joint reading.
-- connects: Panini.Batch.B007 | Panini.Derivation.LupAgreement | response_iff | Recover the intended command and interpretation jointly from the agreeing request and its observed response.
theorem response_iff (q proposed : B007.Command) (related : Bool)
    (m : B007.Interpretation) (qualities words : List String)
    (h : words ∈ request q true qualities) :
    (words ∈ request proposed related qualities ∧ B007.response proposed m = [target q]) ↔
      proposed = q ∧ related = true ∧ m = .restrictedHead := by
  have he : B007.response proposed m = [target q] ↔ proposed = q ∧ m = .restrictedHead := by
    cases q <;> cases proposed <;> cases m <;> decide
  rw [he]
  constructor
  · rintro ⟨hw, hp, hm⟩
    exact ⟨hp, ((request_iff ..).mp hw).1, hm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨h, rfl, rfl⟩

/-! ## Optional plural of asmad

The number of speakers is a natural number. Zero fails before any option.
An explicit modifier of asmad inhibits the extension, as in the Kāśikā.
An adverb of time is not such a modifier. We use B169 on the selected
grammatical number only. This does not assume the surface pronoun
uniquely determines how many people are speaking. The honorific yuṣmad
extension is outside the example.
-/

def counted (k : Nat) := B014.select (Number.singular, .dual, .plural) k

def speakers (k : Nat) (modified : Bool) : List Number :=
  (counted k).toList.flatMap (B007.numbers false (.asmad modified))

def speakerFits (k : Nat) (modified : Bool) : Number → Prop
  | .singular => k = 1
  | .dual => k = 2
  | .plural => 3 ≤ k ∨ (modified = false ∧ 0 < k)

-- coverage: 1.2.59 | speaker_iff | For every positive referent count, describe exactly when singular, dual or plural is available. The unmodified plural need not mean three or more.
-- connects: Panini.Batch.B014 | Panini.Batch.B007 | speaker_iff | Start with the ordinary count rule before introducing the first-person option.
theorem speaker_iff (k : Nat) (modified : Bool) (n : Number) :
    n ∈ speakers k modified ↔ speakerFits k modified n := by
  match k with
  | 0 | 1 | 2 => cases n <;> cases modified <;> unfold speakerFits <;> decide
  | k + 3 => cases n <;> cases modified <;>
      simp [speakers, counted, B014.select, B014.column, B007.numbers, speakerFits] <;> omega

def pronoun (c : B169.Vibhakti) (n : Number) : String :=
  B169.decline .ordinary .speaker c (match n with
    | .singular => .sg | .dual => .du | .plural => .pl)

def ending (n : Number) : B061.Ending :=
  let person := B018.agree 0 (some ⟨.asmad, 0, .spoken⟩)
  Personal.present ⟨person, match n with
    | .singular => .eka | .dual => .dvi | .plural => .bahu⟩ .parasmai

/-- For the three selected tiṅ endings the audible spelling also serves
as SLP1. Keep p separately for grading and īṭ.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/7/7.3.93.htm
-/
def finiteAffix (n : Number) : Option B175.Affix :=
  let e := ending n
  match e.text.toList with
  | [] => none
  | x :: xs => some { kind := .sarvaTin, first := x, rest := xs, pit := e.pit }

def joinBru (stem affix : List Char) : List String :=
  match stem.reverse, affix with
  | 'o' :: rev, 'I' :: rest =>
    (VowelJunction.primary .internal .o .ii).flatMap fun result =>
      Paradigm.pause (result.surface (String.mk rev.reverse) (String.mk rest))
  | _, _ => Paradigm.pause (String.mk ((stem ++ affix).map fun c => if c = 'U' then 'ū' else c))

def bru (n : Number) : List String :=
  (finiteAffix n).toList.flatMap fun a =>
    (B175.grade "brU".toList .vikLuk a).flatMap fun stem =>
      (B175.endings "brU".toList .vikLuk .ordinary .usual a).flatMap fun e =>
        joinBru stem e.text

def speech (k : Nat) (modified : Bool) : List (String × String) :=
  (speakers k modified).flatMap fun n => (bru n).map (pronoun .nom n, ·)

-- coverage: 7.3.93 | bru_forms | Of the selected first-person present endings only mip is pit and receives īṭ after brū.
-- connects: Panini.Grammar.Personal | Panini.Batch.B175 | bru_forms | The chosen first-person tiṅ supplies both the pronounced ending and the marker test.
-- connects: Panini.Batch.B175 | Panini.Grammar.VowelJunction | bru_forms | In the singular, guṇa o meets the initial ī of the augmented suffix and expands to av.
theorem bru_forms :
    [Number.singular, .dual, .plural].map (fun n => (ending n).citation) =
      ["mip", "vas", "mas"] ∧
    bru .singular = ["bravīmi"] ∧ bru .dual = ["brūvaḥ"] ∧ bru .plural = ["brūmaḥ"] := by
  decide +kernel

-- connects: Panini.Batch.B169 | Panini.Batch.B007 | speech_iff | The same chosen number controls the nominative of asmad and the finite word, with a precise inverse on cardinalities.
theorem speech_iff (k : Nat) (modified : Bool) (p v : String) :
    (p, v) ∈ speech k modified ↔
      (k = 1 ∧ p = "aham" ∧ v = "bravīmi") ∨
      (k = 2 ∧ p = "āvām" ∧ v = "brūvaḥ") ∨
      ((3 ≤ k ∨ (modified = false ∧ 0 < k)) ∧ p = "vayam" ∧ v = "brūmaḥ") := by
  have fixed (n : Number) : (p, v) ∈ (bru n).map (fun w => (pronoun .nom n, w)) ↔
      p = pronoun .nom n ∧ v ∈ bru n := by simp [eq_comm]; exact and_comm
  have hp : pronoun .nom .singular = "aham" ∧ pronoun .nom .dual = "āvām" ∧
      pronoun .nom .plural = "vayam" := by decide
  obtain ⟨_, b₁, b₂, b₃⟩ := bru_forms
  change (p, v) ∈ (speakers k modified).flatMap
    (fun n => (bru n).map (fun w => (pronoun .nom n, w))) ↔ _
  simp only [List.mem_flatMap, speaker_iff, fixed]
  constructor
  · rintro ⟨n, hn, h⟩
    cases n
    · exact Or.inl ⟨hn, by simpa [hp.1, b₁] using h⟩
    · exact Or.inr (Or.inl ⟨hn, by simpa [hp.2.1, b₂] using h⟩)
    · exact Or.inr (Or.inr ⟨hn, by simpa [hp.2.2, b₃] using h⟩)
  · rintro (⟨hn, h⟩ | ⟨hn, h⟩ | ⟨hn, h⟩)
    · exact ⟨.singular, hn, by simpa [hp.1, b₁] using h⟩
    · exact ⟨.dual, hn, by simpa [hp.2.1, b₂] using h⟩
    · exact ⟨.plural, hn, by simpa [hp.2.2, b₃] using h⟩

/-! ## Yesterday, today and tomorrow

Use the two windows in B007 as comparison hypotheses, without assigning
historical clock hours. Retain the instrumental agent also in the
tomorrow and yesterday examples. Assume the fixed neuter patient idam
and the selected stem kṛta for completed work or kartavya for an
obligation. These choices belong to the three examples and are not a
general rule predicting tense or obligation from the day.
-/

def covered (h : Fin 24) : B007.DayWindow → Prop
  | .full => True
  | .waking rise rest => rise ≤ h ∧ h < rest

def relative (now event : Nat) : TimeWord → Prop
  | .hyas => event + 1 = now
  | .adya => event = now
  | .svas => event = now + 1

theorem day_iff (now event : Nat) (h : Fin 24) (window : B007.DayWindow) (t : TimeWord) :
    B007.timeWord now event h window = some t ↔ covered h window ∧ relative now event t := by
  cases window <;> cases t <;> simp [B007.timeWord, covered, relative] <;>
    repeat' first | split | intro
  all_goals simp_all <;> omega

def report (time : TimeWord) (n : Number) : List String :=
  let day := match time with
    | .hyas => "hyas" | .adya => "adya" | .svas => "śvas"
  let predicate := if time = .hyas then "kṛt" else "kartavy"
  ["idam", pronoun .ins n] ++ Paradigm.pause day ++
    [Paradigm.form predicate .neuter .nom .sg]

def reports (now event : Nat) (h : Fin 24) (window : B007.DayWindow)
    (speaking : Nat) : List (List String) :=
  (B007.timeWord now event h window).toList.flatMap fun t =>
    (speakers speaking false).map (report t)

theorem report_unique (t s : TimeWord) (n m : Number) :
    report t n = report s m ↔ t = s ∧ n = m := by
  cases t <;> cases s <;> cases n <;> cases m <;> decide +kernel

-- coverage: 1.2.57 | report_iff | In the three modeled uses, recover the day offset and the selected agreement but not the day convention on their shared interval.
-- connects: Panini.Batch.B007 | Panini.Batch.B169 | report_iff | Select and read back the temporal adverb and the instrumental agent of the same report.
theorem report_iff (now event : Nat) (h : Fin 24) (window : B007.DayWindow)
    (k : Nat) (t : TimeWord) (n : Number) :
    report t n ∈ reports now event h window k ↔
      (covered h window ∧ relative now event t) ∧ speakerFits k false n := by
  rw [← day_iff, ← speaker_iff]
  simp [reports, report_unique]

example : request .rajapurusa true [] = [["rājapuruṣam", "ānaya"]] ∧
    request .aupagava true [] = [["aupagavam", "ānaya"]] ∧
    request .aupagava false [] = [] ∧
    speech 1 false = [("aham", "bravīmi"), ("vayam", "brūmaḥ")] ∧
    speech 2 true = [("āvām", "brūvaḥ")] ∧ speech 0 false = [] ∧
    ("aham", "brūmaḥ") ∉ speech 1 false ∧
    ["idam", "asmābhiḥ", "adya", "kartavyam"] ∈ reports 7 7 12 .full 1 ∧
    reports 7 7 1 (.waking 6 21) 1 = [] ∧ reports 7 9 12 .full 1 = [] := by decide +kernel

/-! ## Number in the cited stellar pairs

Evaluate the dual readings of the four names. Use long ī for phalgunī
and feminine āp for proṣṭhapadā. For the other two use the masculine
u-stem punarvasu and the neuter viśākha in the examples of 1.2.61–62.
The flag for Vedic use governs the **number** reading only. We print
the common sandhi branch, without claiming all Vedic word forms.
Nonastral tests keep the lexical shape and ordinary dual as a control.
-/

inductive PairName where
  | phalguni | prosthapada | punarvasu | visakha
  deriving DecidableEq, Repr

def PairName.star : PairName → Star
  | .phalguni => .phalguni | .prosthapada => .prosthapada
  | .punarvasu => .punarvasu | .visakha => .visakha

/-- The feminine comparison needs only au, its āp replacement śī,
and jas. The given body omits the lexical ī or ā. -/
def feminine (body : String) (ap : Bool) (n : Number) : List String :=
  let last : B127.V := if ap then .aa else .ii
  let citation : B160.Nominal :=
    ⟨(body ++ last.text).toList, if ap then .feminineAp else .common, false⟩
  let endings := B160.directEnding citation .nom
    (match n with | .dual => .du | .plural => .pl | .singular => .sg)
  let contact : List (B127.V × String) := match endings with
    | .replace "śī" => [(.ii, "")]
    | .keep (.direct .nom .du) => [(.au, "")]
    | .keep (.direct .nom .pl) => [(.a, "s")]
    | _ => []
  contact.flatMap fun e =>
    (VowelJunction.primary .internal last e.1).flatMap fun result =>
      Paradigm.pause (result.surface body e.2)

def uWord (body : String) : Number → List String
  | .singular => Paradigm.pause (body ++ "us")
  | .dual => (B128.nominal .u .short .au .masc .ordinary).map fun xs =>
      body ++ String.mk (xs.map fun c => if c = 'U' then 'ū' else c)
  | .plural => PlaceName.uPlural body

def pairForms (vedic sky : Bool) (p : PairName) : List (List String) :=
  (B007.numbers vedic (.namedPair p.star sky) .dual).flatMap fun n =>
    match p with
    | .phalguni | .prosthapada =>
      (feminine "pūrv" true n).flatMap fun adj =>
        (if p = .phalguni then feminine "phalgun" false n else feminine "proṣṭhapad" true n).map
          fun word => [adj, word]
    | .punarvasu => (uWord "punarvas" n).map fun word => [word]
    | .visakha =>
      (Paradigm.forms "viśākh" .neuter .nom (PlaceName.count n)).map fun word => [word]

-- coverage: 1.2.60 | earlier_pairs | Astronomical Phalgunī and Proṣṭhapadā permit plural beside dual, synchronizing the number of pūrva.
-- connects: Panini.Batch.B007 | Panini.Batch.B160 | earlier_pairs | The same dual option requires śī on the āp adjective while the ī noun keeps au.
-- connects: Panini.Batch.B160 | Panini.Grammar.VowelJunction | earlier_pairs | Apply contact after identifying the actual dual and plural exponents.
theorem earlier_pairs (vedic sky : Bool) :
    pairForms vedic sky .phalguni =
      [["pūrve", "phalgunyau"]] ++ (if sky then [["pūrvāḥ", "phalgunyaḥ"]] else []) ∧
    pairForms vedic sky .prosthapada =
      [["pūrve", "proṣṭhapade"]] ++ (if sky then [["pūrvāḥ", "proṣṭhapadāḥ"]] else []) := by
  cases vedic <;> cases sky <;> decide +kernel

-- coverage: 1.2.61 | vedic_pairs | Astronomical Punarvasu adds a singular only in the Vedic register, retaining the short-u dual.
-- coverage: 1.2.62 | vedic_pairs | In the neuter Viśākha example the same conditions admit viśākham beside viśākhe.
-- connects: Panini.Batch.B007 | Panini.Batch.B128 | vedic_pairs | Pass the retained dual to vowel coalescence and compare the singular at pause.
-- connects: Panini.Batch.B007 | Panini.Grammar.Paradigm | vedic_pairs | In the neuter branch the optional reading changes the actual nominal ending.
theorem vedic_pairs (vedic sky : Bool) :
    pairForms vedic sky .punarvasu =
      [["punarvasū"]] ++ (if vedic && sky then [["punarvasuḥ"]] else []) ∧
    pairForms vedic sky .visakha =
      [["viśākhe"]] ++ (if vedic && sky then [["viśākham"]] else []) := by
  cases vedic <;> cases sky <;> decide +kernel

/-! ## Three objects, two stellar names

Follow the contrasts of 1.2.63. One Tiṣya plus two Punarvasus gives
three in the enumerative reading. In the collective reading take the
single neuter aggregate as input. The supplied possessive analysis has
three external possessors, with identifiers disjoint from the stars.
We test the same stem also with people named after star times. For these
assume the time names as input to 4.3.34 and compute the birth derivatives.
No change to the number of the second member in isolation is run first.
The time-suffix comparison is confined to the literal Tiṣya example.

* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.3.34.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/4/4.2.6.htm
-/

inductive FirstName where
  | tisya | pusya | siddhya
  deriving DecidableEq, Repr

def FirstName.word : FirstName → String
  | .tisya => "tiṣya" | .pusya => "puṣya" | .siddhya => "siddhya"

def FirstName.star : FirstName → Star
  | .tisya => .tisya | .pusya => .pusya | .siddhya => .siddhya

inductive Joint where
  | stars (first : FirstName) (sense : B023.Ca)
  | pupils
  | possessive
  deriving DecidableEq

def Joint.first : Joint → FirstName
  | .stars first _ => first
  | _ => .tisya

/-- In the possessive control even a positive test of the two stellar
members cannot replace the separate dvandva requirement. -/
def Joint.astral : Joint → Bool
  | .pupils => false
  | _ => true

def members : Joint → List (String × String)
  | .pupils =>
    let born := fun name => (B081.stems (.born true) name).filterMap id
    (born "tiṣya").flatMap fun x => (born "punarvasu").map (x, ·)
  | j => [(j.first.word, "punarvasu")]

def Joint.semantic (x y : String) : Joint → B023.Request
  | .stars _ sense => .coordination [x, y] sense
  | .pupils => .coordination [x, y] .itaretara
  | .possessive => .description [0, 1, 2] 3 .gen

def Joint.cardinality : Joint → Nat
  | .stars _ .samahara => 1
  | _ => 1 + 2

structure Branch where
  stem : String
  kind : B023.Kind
  stellar : Bool
  number : Number
  deriving DecidableEq, Repr

def branches (vedic : Bool) (j : Joint) : List Branch :=
  (members j).flatMap fun (x, y) =>
    (B023.analyze (j.semantic x y)).toList.flatMap fun (kind, _) =>
      let u := B007.Use.combined j.first.star .punarvasu j.astral (kind == .dvandva)
      (counted j.cardinality).toList.flatMap fun usual =>
        (B007.numbers vedic u usual).map fun n => ⟨x ++ y, kind, j.astral, n⟩

def Branch.nominative (b : Branch) : List String :=
  if b.number = .singular then
    if B160.directEnding ⟨b.stem.toList, .common, true⟩ .nom .sg = .luk then [b.stem] else []
  else uWord (B076.strip b.stem) b.number

def jointForms (vedic : Bool) (j : Joint) := (branches vedic j).flatMap Branch.nominative

-- coverage: 1.2.63 | stellar_compound | For Tiṣya and both listed synonyms, the enumerative stellar dvandva obligatorily takes dual. The collective stays singular and unsupported ca readings fail.
-- connects: Panini.Batch.B023 | Panini.Batch.B007 | stellar_compound | The actual compound classification and the pending number jointly determine the special dual.
-- connects: Panini.Batch.B007 | Panini.Batch.B128 | stellar_compound | The selected dual merges u and au, unlike the bare neuter collective.
theorem stellar_compound (vedic : Bool) (name : FirstName) (sense : B023.Ca) :
    jointForms vedic (.stars name sense) = match sense with
      | .itaretara => [name.word ++ "punarvasū"]
      | .samahara => [name.word ++ "punarvasu"]
      | _ => [] := by
  cases name <;> cases sense <;> rfl

-- coverage: 4.3.34 | controls | The two birth derivatives recover the bare names. Their human dvandva keeps the ordinary plural.
-- connects: Panini.Batch.B081 | Panini.Batch.B023 | controls | Feed the two homophonous personal stems into an enumerative dvandva.
-- connects: Panini.Batch.B007 | Panini.Derivation.PlaceName | controls | Both the human and the possessive controls keep plural, realized with masculine u plus jas.
theorem controls (vedic : Bool) :
    members .pupils = members (.stars .tisya .itaretara) ∧
    branches vedic .pupils = [⟨"tiṣyapunarvasu", .dvandva, false, .plural⟩] ∧
    branches vedic .possessive = [⟨"tiṣyapunarvasu", .bahuvrihi, true, .plural⟩] ∧
    jointForms vedic .pupils = ["tiṣyapunarvasavaḥ"] ∧
    jointForms vedic .possessive = jointForms vedic .pupils := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- In this lexicon the plural cannot distinguish the two failed
conditions. The dual can identify even the alias used. -/
theorem joint_inverse (vedic : Bool) (j : Joint) (name : FirstName) :
    (name.word ++ "punarvasū" ∈ jointForms vedic j ↔ j = .stars name .itaretara) ∧
    ("tiṣyapunarvasavaḥ" ∈ jointForms vedic j ↔ j = .pupils ∨ j = .possessive) := by
  cases j with
  | stars first sense =>
    rw [stellar_compound]
    cases sense <;> cases first <;> cases name <;> decide
  | pupils => rw [(controls vedic).2.2.2.1]; cases name <;> decide
  | possessive =>
    rw [(controls vedic).2.2.2.2, (controls vedic).2.2.2.1]
    cases name <;> decide

def timeSuffix (vedic : Bool) (j : Joint) (period : B072.Interval) (u : B072.Use) :=
  (branches vedic j).flatMap fun b =>
    if b.stem = "tiṣyapunarvasu" ∧ b.stellar ∧ b.kind = .dvandva then
      B072.timeOf (.pair .tisyaPunarvasu) period u
    else []

-- coverage: 4.2.6 | time_suffix | The Tiṣya–Punarvasu stellar dvandva takes cha for a linked time even when undivided. Identical human or possessive stems cannot supply this analysis.
-- connects: Panini.Batch.B023 | Panini.Batch.B072 | time_suffix | Carry the stellar compound classification, independently of the surface ending, into selection for a linked interval.
theorem time_suffix (vedic : Bool) (period : B072.Interval) (u : B072.Use) :
    timeSuffix vedic (.stars .tisya .itaretara) period u = [.keep .cha] ∧
    timeSuffix vedic .pupils period u = [] ∧ timeSuffix vedic .possessive period u = [] := by
  exact ⟨(B072.dvandva_priority .tisyaPunarvasu period u).1, rfl, rfl⟩

end Panini.Derivation.ContextAgreement
