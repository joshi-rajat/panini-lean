import Panini.Batch.B027
import Panini.Batch.B047
import Panini.Batch.B199
import Panini.Derivation.AgentNoun
import Panini.Derivation.AgentNouns
import Panini.Derivation.PlaceName

/-!
# Variable endings of characteristic agents

One input to the four local affix queries is a B047 base, including
any modifier, derivational stage and disambiguating sense. We restrict
inflection to the ordinary masculine nominative and accusative at pause
in all three numbers. A Vedic reading can license the same lexical
rule, but no chandas inflectional variants are added. The intended
reading of the two kṣi roots is an additional lexical distinction.
The analyzer retains both when only a form is supplied.

We use the bare iṇ query alongside ati-i after Nyāsa on 3.2.157. The
exception in 8.4.34 matters before nonfinal ini n in pari-bhū. No global
ranking of agent suffixes, inference of a root's sense from a sentence,
or extension to the vārttika for śīṅ is intended.

Sources are Kāśikā on 3.2.134, 156–159 and 163–164, 6.1.68, 71, 78,
102–107, 6.4.12–13, 7.3.109, 8.2.7, 8.4.1–2, 29, 34 and 37.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.157.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/02/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
* https://www.learnsanskrit.org/guide/nominals/i-and-u-stems/
-/

namespace Panini.Derivation.VariableAgents
open Batch Grammar Integration
open B047 (Base simple joined secondary)
open B160 (Direct Count)

inductive Family where
  | ini | aluc | ru | kvarap
  deriving DecidableEq, Repr

def Family.krt : Family → B047.Krt
  | .ini => .ini | .aluc => .aluc | .ru => .ru | .kvarap => .kvarap

def impel : Base := {text := "sū", pre := "pra", sense := .impel}

/-- The inverse index includes the immediate 3.2.156 antecedent. -/
def entries : Family → List Base
  | .ini => (["ji","dṛ","kṣi","i","vam"].map simple) ++
    [joined "vi" "śri", joined "ati" "i", joined "a" "vyath", joined "abhi" "am",
     joined "pari" "bhū", impel, joined "pra" "ju"]
  | .aluc => (["spṛh","gṛh","pat"].map (secondary .nic)) ++
    [simple "day", joined "ni" "drā", joined "tad" "drā", joined "śrad" "dhā"]
  | .ru => ["dā","dhe","si","śad","sad"].map simple
  | .kvarap => ["i","naś","ji","sṛ","gam"].map simple

def enabled (ctx : B047.Context) :=
  ctx.present && ctx.reading != .episode && ctx.role == .agent

def left (b : Base) (a : Family) : Option String := B047.agentBase false b a.krt

private theorem keyed (b : Base) (ks : List String) (f : String → Base)
    (hf : ∀ s, (f s).text = s) :
    b ∈ ks.map f ↔ b = f b.text ∧ b.text ∈ ks := by
  rw [List.mem_map]
  constructor
  · rintro ⟨s,hs,rfl⟩
    rw [hf]
    exact ⟨rfl,hs⟩
  · rintro ⟨h,hs⟩
    exact ⟨_,hs,h.symm⟩

private theorem ini_test (b : Base) :
    (B047.iniBase b).isSome = true ↔ b ∈ entries .ini := by
  unfold entries
  rw [List.mem_append, keyed b _ simple (fun _ => rfl)]
  by_cases h : b.text = "ju"
  · have neg (p r : String) (hr : r ≠ "ju") : b ≠ joined p r := by
      intro e
      subst b
      exact hr h
    have hi : b ≠ impel := by
      intro e
      subst b
      contradiction
    simp [B047.iniBase, h, guard, hi, neg "vi" "śri" (by decide),
      neg "ati" "i" (by decide), neg "a" "vyath" (by decide), neg "abhi" "am" (by decide),
      neg "pari" "bhū" (by decide)]
    split <;> simp [*]
  · have neg : b ≠ joined "pra" "ju" := fun e => h (e ▸ rfl)
    simp [B047.iniBase, h, neg, B047.bareIn, impel, guard, or_assoc]
    split <;> simp [*]

-- coverage: 3.2.156 | index_exact | Pra-ju supplies the inherited ini antecedent in this lexical index.
-- coverage: 3.2.157 | index_exact | All accepted modifiers and the impelling sense of pra-sū are necessary and sufficient on arbitrary B047 bases.
-- coverage: 3.2.158 | index_exact | Āluc requires ṇic on the first three roots. Day and the three fixed modifier pairs have other analyses.
-- coverage: 3.2.159 | index_exact | Exactly five simple unmodified keys can return ru.
-- coverage: 3.2.163 | index_exact | The four regular kvarap entries are unmodified i, naś, ji and sṛ.
-- coverage: 3.2.164 | index_exact | The special gam input is the only further kvarap key.
theorem index_exact (b : Base) (a : Family) :
    (left b a).isSome = true ↔ b ∈ entries a := by
  cases a with
  | ini => exact ini_test b
  | aluc =>
    change (B047.aluBase b).isSome = true ↔ _
    unfold entries
    rw [List.mem_append, keyed b _ (secondary .nic) (fun _ => rfl)]
    simp [B047.aluBase, or_assoc]
    split
    · exact iff_of_true rfl (.inl (by assumption))
    · rename_i h
      rw [or_iff_right h]
      split
      · exact iff_of_true rfl (.inl (by assumption))
      · rename_i h
        rw [or_iff_right h]
        split
        · exact iff_of_true rfl (by assumption)
        · exact iff_of_false (by decide) (by assumption)
  | ru =>
    unfold entries
    rw [keyed b _ simple (fun _ => rfl)]
    simp [left, B047.agentBase, Family.krt, B047.bareIn]
  | kvarap =>
    change (B047.kvarapBase b).isSome = true ↔ _
    unfold entries
    rw [keyed b _ simple (fun _ => rfl)]
    simp [B047.kvarapBase, B047.bareIn, guard]
    split
    · exact iff_of_true rfl (by assumption)
    · exact iff_of_false (by change false ≠ true; decide) (by assumption)

theorem realize (ctx : B047.Context) (b : Base) (a : Family) :
    B047.derive ctx b a.krt =
      if enabled ctx then (left b a).map (· ++ B047.residue a.krt) else none := by
  obtain ⟨p,r,v,t⟩ := ctx
  cases p <;> cases r <;> cases v <;> cases a <;> rfl


/-! ## Shared direct inflection -/

def shortU (d : Direct) (n : Count) : List String :=
  match d, n with
  | .nom, .pl => PlaceName.uPlural ""
  | _, _ =>
    (B128.nominal .u .short (Paradigm.directSup d n) .masc .ordinary).flatMap fun xs =>
      Paradigm.pause (String.mk (xs.map fun x => if x = 'U' then 'ū' else x))

def uTable : Direct → Count → String
  | .nom, .sg => "uḥ" | .acc, .sg => "um"
  | _, .du => "ū"
  | .nom, .pl => "avaḥ" | .acc, .pl => "ūn"

-- coverage: 6.1.102 | u_endings | Ordinary masculine short u plus either dual vowel gives long ū.
-- coverage: 6.1.103 | u_endings | The same long ū before śas is followed by a dental n in the masculine plural.
-- coverage: 6.1.107 | u_endings | Accusative singular preserves short u before the final m.
-- coverage: 7.3.109 | u_endings | The jas stem passes through o, independently of the simple vowel mergers.
-- connects: Panini.Batch.B128 | Panini.Derivation.PlaceName | u_endings | The short-u merger branch and the existing guṇa plus av branch give one complete direct table.
theorem u_endings (d : Direct) (n : Count) : shortU d n = [uTable d n] := by
  cases d <;> cases n <;> rfl

/-- The ordinary scan covers local triggers. At pari-bhū the effective
trigger would be in the preverb, so consult the preverb-sensitive rule
on the actual root before guṇa. -/
def retro (b : Base) (p : String) : Bool :=
  if b = joined "pari" "bhū" then
    (B199.krtN B199.pari (.ordinary [.bh,.u]) .i).contains .«ṇ»
  else Retroflex.nasalAfter (p ++ "i") == 'R'

-- coverage: 8.4.2 | nasal_choice | The glide y is transparent to ṣ of kṣi and r of śri, but s in pra-sū blocks the preverb trigger.
-- coverage: 8.4.34 | nasal_choice | The lexical bhū exception keeps the n of ini dental despite an otherwise transparent path.
-- connects: Panini.Batch.B199 | Panini.Integration.Retroflex | nasal_choice | The input history corrects the plain scan exactly where the bhū exception is needed.
-- connects: Panini.Batch.B047 | Panini.Batch.B199 | nasal_choice | A post-grade left side still uses the original base for the kṛt exception.
theorem nasal_choice :
    (left (simple "kṣi") .ini).map (retro (simple "kṣi")) = some true ∧
    (left (joined "vi" "śri") .ini).map (retro (joined "vi" "śri")) = some true ∧
    (left impel .ini).map (retro impel) = some false ∧
    Retroflex.nasalAfter "paribhavi" = 'R' ∧
    (left (joined "pari" "bhū") .ini).map (retro (joined "pari" "bhū")) = some false := by
  decide +kernel

/-- Restricted non-su strong positions use B151. Śas is weak and
does not undergo strong-position lengthening. -/
def retainedIn : B128.Sup → List B151.RWord
  | .au => B151.nominal .ordinary .au .lexical ['n','i']
  | .aut => B151.nominal .ordinary .auT .lexical ['n','i']
  | .am => B151.nominal .ordinary .am .lexical ['n','i']
  | .jas => B151.nominal .ordinary .jas .lexical ['n','i']
  | .shas => [['n','i']]
  | _ => []

def inForms (r : Bool) (d : Direct) (n : Count) : List String :=
  let s := Paradigm.directSup d n
  if s = .su then (AgentNouns.nNominal ['i','n'] false).filterMap AgentNouns.spell
  else (retainedIn s).flatMap fun w =>
    let cs := w.reverse ++ s.letters
    Paradigm.pause (String.join (cs.map fun ch =>
      if ch = 'n' ∧ r then "ṇ" else if ch = 'O' then "au" else String.singleton ch))

def iTable (r : Bool) : Direct → Count → String
  | .nom, .sg => "ī"
  | .acc, .sg => if r then "iṇam" else "inam"
  | _, .du => if r then "iṇau" else "inau"
  | _, .pl => if r then "iṇaḥ" else "inaḥ"

-- coverage: 6.4.12 | i_endings | Neither strong dual, jas nor am lengthens the i of the restricted in stem.
-- coverage: 6.4.13 | i_endings | Masculine non-address su still gives long ī.
-- coverage: 8.2.7 | i_endings | Only in the nominative singular does n reach final position after suffix loss.
-- connects: Panini.Batch.B151 | Panini.Derivation.AgentNouns | i_endings | The nominative singular n-loss branch contrasts with strong non-su positions and weak śas.
theorem i_endings (r : Bool) (d : Direct) (n : Count) : inForms r d n = [iTable r d n] := by
  cases r <;> cases d <;> cases n <;> decide +kernel

def count : Count → B063.Count
  | .sg => .sg | .du => .du | .pl => .pl

def aTable : Direct → Count → String
  | .nom, .sg => "aḥ" | .acc, .sg => "am"
  | _, .du => "au"
  | .nom, .pl => "āḥ" | .acc, .pl => "ān"

/-- All material to the right of the original kṛt boundary. -/
def tails (r : Bool) (d : Direct) (n : Count) : Family → List String
  | .ini => inForms r d n
  | .aluc => (shortU d n).map ("āl" ++ ·)
  | .ru => (shortU d n).map ("r" ++ ·)
  | .kvarap => Paradigm.forms "var" .masc (NumberCase.directCase d) (count n)

def ending (r : Bool) (d : Direct) (n : Count) : Family → String
  | .ini => iTable r d n
  | .aluc => "āl" ++ uTable d n
  | .ru => "r" ++ uTable d n
  | .kvarap => "var" ++ aTable d n

-- connects: Panini.Grammar.Paradigm | Panini.Derivation.AgentNouns | tails_eq | All six direct cells have one spelling for a given nasal status in each of the three stem classes.
theorem tails_eq (r : Bool) (d : Direct) (n : Count) (a : Family) :
    tails r d n a = [ending r d n a] := by
  cases a with
  | ini => exact i_endings r d n
  | aluc | ru => simp [tails, ending, u_endings]
  | kvarap => cases d <;> cases n <;> rfl

def output (b : Base) (a : Family) (p : String) (d : Direct) (n : Count) :=
  p ++ ending (retro b p) d n a

def generate (ctx : B047.Context) (b : Base) (a : Family) (d : Direct) (n : Count) :=
  if enabled ctx then (left b a).toList.flatMap fun p =>
    (tails (retro b p) d n a).map (p ++ ·)
  else []

theorem generate_eq (ctx : B047.Context) (b : Base) (a : Family) (d : Direct) (n : Count) :
    generate ctx b a d n =
      if enabled ctx then ((left b a).map fun p => output b a p d n).toList else [] := by
  cases h : left b a <;> simp [generate, h, tails_eq, output]

-- connects: Panini.Batch.B047 | Panini.Grammar.Paradigm | survives | Every licensed stem has exactly one masculine word in every cell, and failed lexical queries never inflect.
theorem survives (ctx : B047.Context) (b : Base) (a : Family) (d : Direct) (n : Count) :
    (generate ctx b a d n).length =
      (if enabled ctx ∧ b ∈ entries a then 1 else 0) ∧
    (generate ctx b a d n ≠ [] ↔ (B047.derive ctx b a.krt).isSome = true) := by
  simp only [realize, generate_eq, ← index_exact]
  cases enabled ctx <;> cases left b a <;> simp


/-! ## Read the right edge before searching the lexical index -/

structure Signal where
  family : Family
  number : Count
  cases : List Direct
  deriving DecidableEq, Repr

def both : List Direct := [.nom,.acc]

def signal (a : Family) (d : Direct) (n : Count) : Signal :=
  ⟨a,n,if n = .du ∨ (a = .ini ∧ n = .pl) then both else [d]⟩

/-- The two u-stem families have a common inflectional ending.
The preceding liquid disambiguates their derivational histories. -/
def uSource (cs : List Char) (n : Count) (ds : List Direct) : Option Signal :=
  match cs with
  | 'l' :: 'ā' :: _ => some ⟨.aluc,n,ds⟩
  | 'r' :: _ => some ⟨.ru,n,ds⟩
  | _ => none

def readRev : List Char → Option Signal
  | 'ī' :: _ => some ⟨.ini,.sg,[.nom]⟩
  | 'm' :: 'a' :: 'n' :: 'i' :: _ | 'm' :: 'a' :: 'ṇ' :: 'i' :: _ =>
    some ⟨.ini,.sg,[.acc]⟩
  | 'u' :: 'a' :: 'n' :: 'i' :: _ | 'u' :: 'a' :: 'ṇ' :: 'i' :: _ =>
    some ⟨.ini,.du,both⟩
  | 'ḥ' :: 'a' :: 'n' :: 'i' :: _ | 'ḥ' :: 'a' :: 'ṇ' :: 'i' :: _ =>
    some ⟨.ini,.pl,both⟩
  | 'ḥ' :: 'a' :: 'r' :: 'a' :: 'v' :: _ => some ⟨.kvarap,.sg,[.nom]⟩
  | 'm' :: 'a' :: 'r' :: 'a' :: 'v' :: _ => some ⟨.kvarap,.sg,[.acc]⟩
  | 'u' :: 'a' :: 'r' :: 'a' :: 'v' :: _ => some ⟨.kvarap,.du,both⟩
  | 'ḥ' :: 'ā' :: 'r' :: 'a' :: 'v' :: _ => some ⟨.kvarap,.pl,[.nom]⟩
  | 'n' :: 'ā' :: 'r' :: 'a' :: 'v' :: _ => some ⟨.kvarap,.pl,[.acc]⟩
  | 'ḥ' :: 'u' :: cs => uSource cs .sg [.nom]
  | 'm' :: 'u' :: cs => uSource cs .sg [.acc]
  | 'ū' :: cs => uSource cs .du both
  | 'ḥ' :: 'a' :: 'v' :: 'a' :: cs => uSource cs .pl [.nom]
  | 'n' :: 'ū' :: cs => uSource cs .pl [.acc]
  | _ => none

def inspect (w : String) := readRev w.data.reverse

/-- No bound or phonological assumption on the left side is needed.
The parser reads exactly enough material to distinguish all four families. -/
theorem inspect_output (b : Base) (a : Family) (p : String) (d : Direct) (n : Count) :
    inspect (output b a p d n) = some (signal a d n) := by
  unfold inspect output
  rw [String.data_append, List.reverse_append]
  cases retro b p <;> cases a <;> cases d <;> cases n <;> rfl

theorem signal_of_word {ctx : B047.Context} {b : Base} {a : Family}
    {d : Direct} {n : Count} {w : String} (hw : w ∈ generate ctx b a d n) :
    inspect w = some (signal a d n) := by
  rw [generate_eq] at hw
  split at hw
  · cases h : left b a with
    | none => simp [h] at hw
    | some p =>
      simp [h] at hw
      rw [hw, inspect_output]
  · contradiction

/-- Even when the bases and reading contexts are unknown, coincidence
forces the same technical suffix and number. In the dual, or in the
plural of ini, swapping cases is invisible. -/
theorem collision {ctx ctx' : B047.Context} {b b' : Base} {a a' : Family}
    {d d' : Direct} {n n' : Count} {w : String}
    (hw : w ∈ generate ctx b a d n) (hw' : w ∈ generate ctx' b' a' d' n') :
    a = a' ∧ n = n' ∧ (d = d' ∨ n = .du ∨ (a = .ini ∧ n = .pl)) := by
  have h := Option.some.inj ((signal_of_word hw).symm.trans (signal_of_word hw'))
  have ha : a = a' := congrArg Signal.family h
  have hn : n = n' := congrArg Signal.number h
  subst a' n'
  refine ⟨rfl,rfl,?_⟩
  by_cases same : n = .du ∨ a = .ini ∧ n = .pl
  · exact .inr same
  · simp [signal, same] at h
    exact .inl h

theorem same_base_cases {ctx : B047.Context} {b : Base} {a : Family}
    {d : Direct} {n : Count} {w : String} (hw : w ∈ generate ctx b a d n)
    (d' : Direct) :
    w ∈ generate ctx b a d' n ↔ d = d' ∨ n = .du ∨ (a = .ini ∧ n = .pl) := by
  constructor
  · intro hw'
    exact (collision hw hw').2.2
  · intro h
    have same (p : String) : output b a p d n = output b a p d' n := by
      rcases h with he | he | ⟨he,hf⟩
      · rw [he]
      · subst n
        cases a <;> cases d <;> cases d' <;> rfl
      · subst a n
        cases d <;> cases d' <;> rfl
    simpa only [generate_eq, same] using hw


inductive Sense where
  | supplied | decay | dwellOrMove
  deriving DecidableEq, Repr

def senses (b : Base) : List Sense :=
  if b = simple "kṣi" then [.decay,.dwellOrMove] else [.supplied]

structure Analysis where
  base : Base
  family : Family
  sense : Sense
  direct : Direct
  number : Count
  deriving DecidableEq, Repr

def candidates (s : Signal) : List Analysis :=
  (entries s.family).flatMap fun b =>
    (senses b).flatMap fun meaning =>
      s.cases.map fun d => ⟨b,s.family,meaning,d,s.number⟩

def recover (w : String) : List Analysis :=
  ((inspect w).toList.flatMap candidates).filter fun x =>
    (generate B047.usual x.base x.family x.direct x.number).contains w

private theorem member {ctx : B047.Context} {b : Base} {a : Family}
    {d : Direct} {n : Count} {w : String} (hw : w ∈ generate ctx b a d n) :
    b ∈ entries a := by
  have h := List.length_pos_of_mem hw
  rw [(survives ctx b a d n).1] at h
  split at h
  · exact (by assumption : enabled ctx = true ∧ b ∈ entries a).2
  · contradiction

/-- The ending limits the search space. A final complete-form check
is still required to exclude a wrong base, grade or nasal. -/
theorem recover_iff (x : Analysis) (w : String) :
    x ∈ recover w ↔ x.sense ∈ senses x.base ∧
      w ∈ generate B047.usual x.base x.family x.direct x.number := by
  obtain ⟨b,a,m,d,n⟩ := x
  simp only [recover, List.mem_filter, List.contains_iff_mem, List.mem_flatMap,
    Option.mem_toList, candidates, List.mem_map, Analysis.mk.injEq]
  constructor
  · rintro ⟨⟨s,_,_,_,_,hm,_,_,rfl,_,rfl,_,_⟩,hw⟩
    exact ⟨hm,hw⟩
  · rintro ⟨hm,hw⟩
    refine ⟨⟨signal a d n,signal_of_word hw,b, member hw,m,hm,d,?_,rfl,rfl,rfl,rfl,rfl⟩,hw⟩
    unfold signal
    split <;> cases d <;> simp [both]

-- coverage: 3.2.157 | inverse | Recover both kṣi entries, with original lexical sense controls on the remaining ini roots.
-- coverage: 3.2.158 | inverse | The āluc histories include the ṇic bases, simple day and fixed modified inputs. Their inflected words share one recovery procedure.
-- coverage: 3.2.159 | inverse | Both śad and sad remain available with their distinct initial segments when testing candidate ru words.
-- coverage: 3.2.163 | inverse | The inverse retests the actual shortness-conditioned t in each inflected kvarap word.
-- coverage: 3.2.164 | inverse | The same full-form test checks the nasal loss and inserted t of gam.
-- connects: Panini.Batch.B047 | Panini.Derivation.PlaceName | inverse | The ordinary lexical query plus the direct masculine inflection, including guṇa at jas in the u classes, is equivalent to recovery and a context test.
theorem inverse (ctx : B047.Context) (x : Analysis) (w : String) :
    (x.sense ∈ senses x.base ∧ w ∈ generate ctx x.base x.family x.direct x.number) ↔
      enabled ctx = true ∧ x ∈ recover w := by
  rw [recover_iff, generate_eq, generate_eq]
  cases enabled ctx <;> simp [enabled, B047.usual]

/-- The overlap concerns two positive local queries for one analysis.
The pair of corresponding full paradigms nevertheless has no common word. -/
-- coverage: 3.2.157 | overlap | Bare ji and i are the only shared ini and kvarap keys on the B047 analysis.
-- coverage: 3.2.163 | overlap | Both kvarap and ini are available on each of these two keys before independent competition.
theorem overlap (ctx : B047.Context) (b : Base) (d : Direct) (n : Count) :
    (generate ctx b .ini d n ≠ [] ∧ generate ctx b .kvarap d n ≠ []) ↔
      enabled ctx = true ∧ (b = simple "ji" ∨ b = simple "i") := by
  have ok (a : Family) : generate ctx b a d n ≠ [] ↔
      enabled ctx = true ∧ b ∈ entries a := by
    rw [← List.length_pos_iff, (survives ctx b a d n).1]
    split <;> simp [*]
  rw [ok, ok]
  constructor
  · rintro ⟨⟨he,hi⟩,_,hk⟩
    refine ⟨he,?_⟩
    change b ∈ [simple "i",simple "naś",simple "ji",simple "sṛ",simple "gam"] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> first
      | decide
      | exact False.elim ((by decide : _ ∉ entries .ini) hi)
  · rintro ⟨he, rfl|rfl⟩ <;> simp only [he, true_and] <;> decide


/-! ## Compare the independently computed kvarap history -/

-- coverage: 3.2.163 | tvara | The marker-driven tuk calculation on i, naś, ji and sṛ gives the same six forms as the direct suffix parser.
-- coverage: 3.2.164 | tvara | The clipped gam enters that same calculation before the shortness test.
-- connects: Panini.Derivation.AgentNoun | Panini.Grammar.Paradigm | tvara | Inflect the complete marker-derived stem, then compare against the common direct model using a separate kṛt boundary.
theorem tvara (e : AgentNoun.Entry) (h : e.kind = .kvarap) (d : Direct) (n : Count) :
    generate B047.usual (AgentNoun.projected e.base) .kvarap d n =
      ((AgentNoun.render? e e.kind).bind Retroflex.base?).toList.flatMap fun p =>
        Paradigm.forms p .masc (NumberCase.directCase d) (count n) := by
  rw [AgentNoun.stem_eq]
  cases e <;> first | contradiction | (cases d <;> cases n <;> rfl)

theorem alternatives :
    generate B047.usual (simple "ji") .ini .nom .sg = ["jayī"] ∧
    generate B047.usual (simple "ji") .kvarap .nom .sg = ["jitvaraḥ"] ∧
    generate B047.usual (simple "i") .kvarap .nom .du = ["itvarau"] ∧
    generate B047.usual (simple "naś") .kvarap .acc .pl = ["naśvarān"] ∧
    generate B047.usual (simple "sṛ") .kvarap .nom .pl = ["sṛtvarāḥ"] ∧
    generate B047.usual (simple "gam") .kvarap .acc .sg = ["gatvaram"] ∧
    generate B047.usual (simple "dṛ") .ini .nom .du = ["dariṇau"] ∧
    generate B047.usual (joined "pari" "bhū") .ini .nom .du = ["paribhavinau"] ∧
    generate B047.usual impel .ini .nom .sg = ["prasavī"] ∧
    generate B047.usual {impel with sense := .giveBirth} .ini .nom .sg = [] := by
  decide +kernel

theorem liquids :
    generate B047.usual (secondary .nic "pat") .aluc .nom .sg = ["patayāluḥ"] ∧
    generate B047.usual (simple "pat") .aluc .nom .sg = [] ∧
    generate B047.usual (joined "ni" "drā") .aluc .acc .du = ["nidrālū"] ∧
    generate B047.usual (joined "tad" "drā") .aluc .acc .sg = ["tandrālum"] ∧
    generate B047.usual (simple "day") .aluc .nom .pl = ["dayālavaḥ"] ∧
    generate B047.usual (simple "si") .ru .nom .pl = ["seravaḥ"] ∧
    generate B047.usual (simple "dhe") .ru .nom .sg = ["dhāruḥ"] ∧
    generate B047.usual (simple "śad") .ru .acc .pl = ["śadrūn"] ∧
    generate B047.usual (simple "sad") .ru .acc .pl = ["sadrūn"] := by
  decide +kernel

theorem lexical_ambiguity :
    recover "kṣayiṇaḥ" =
      [⟨simple "kṣi",.ini,.decay,.nom,.pl⟩,⟨simple "kṣi",.ini,.decay,.acc,.pl⟩,
       ⟨simple "kṣi",.ini,.dwellOrMove,.nom,.pl⟩,⟨simple "kṣi",.ini,.dwellOrMove,.acc,.pl⟩] ∧
    recover "jayī" = [⟨simple "ji",.ini,.supplied,.nom,.sg⟩] ∧
    recover "jitvarau" =
      [⟨simple "ji",.kvarap,.supplied,.nom,.du⟩,⟨simple "ji",.kvarap,.supplied,.acc,.du⟩] := by
  decide +kernel

/-- These pass the suffix test but fail the full-word test. -/
theorem negative_controls :
    ∀ w ∈ ["paribhaviṇau","darinau","patāluḥ","siravaḥ","gamvaraḥ","naśtvaraḥ","gavarau"],
      (inspect w).isSome = true ∧ recover w = [] := by
  decide +kernel


/-! ## A dependent of a ru agent

An additional query presupposes a transitive interpretation and a
still unexpressed object. The Kāśikā explicitly cites the accusative
mātaram with dhāruḥ, by the inclusion of u in the prohibition. Use
B027's u class only for this case feature. The head's own nominative
or accusative inflection is a separate variable. We do not infer
transitivity. The example uses a single open object as in B027.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
-/

def ruObject (head : String) (j : Nat) (siblings : List B027.Link) :=
  (recover head).flatMap fun x =>
    if x.family = .ru then
      (B027.markKrt .u ⟨j,.object⟩ siblings).map (x,·)
    else []

-- coverage: 2.3.69 | ru_object_iff | Apply the u prohibition to an independently supplied open object of the recovered ru agent.
-- connects: Panini.Batch.B047 | Panini.Batch.B027 | ru_object_iff | Recovery of a technical ru suffix feeds the kāraka-genitive exclusion while the agent's own case stays free.
theorem ru_object_iff (x : Analysis) (v : B027.Vibhakti) (w : String)
    (j : Nat) (siblings : List B027.Link) :
    (x,v) ∈ ruObject w j siblings ↔
      x.family = .ru ∧ x.sense ∈ senses x.base ∧
        w ∈ generate B047.usual x.base .ru x.direct x.number ∧ v = .acc := by
  have h : B027.markKrt .u ⟨j,.object⟩ siblings = [.acc] := rfl
  simp only [ruObject, List.mem_flatMap, h, List.map_cons, List.map_nil]
  constructor
  · rintro ⟨y,hy,hx⟩
    split at hx
    · rename_i hr
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hx)
      obtain ⟨hm,hw⟩ := (recover_iff _ _).mp hy
      exact ⟨hr,hm,hr ▸ hw,rfl⟩
    · contradiction
  · rintro ⟨hr,hm,hw,rfl⟩
    exact ⟨x,(recover_iff _ _).mpr ⟨hm,by rw [hr]; exact hw⟩,by simp [hr]⟩

theorem calf (j : Nat) (siblings : List B027.Link) :
    ruObject "dhāruḥ" j siblings =
      [(⟨simple "dhe",.ru,.supplied,.nom,.sg⟩,.acc)] := by
  have h : recover "dhāruḥ" = [⟨simple "dhe",.ru,.supplied,.nom,.sg⟩] := by
    decide +kernel
  rw [ruObject, h]
  rfl

end Panini.Derivation.VariableAgents
