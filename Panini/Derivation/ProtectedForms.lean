import Panini.Batch.B170
import Panini.Grammar.VowelJunction
import Panini.Grammar.Paradigm
import Panini.Grammar.Visarga
import Panini.Batch.B161
import Panini.Batch.B176
import Panini.Batch.B189
import Panini.Batch.B192

/-!
# Recovering a grammatical analysis at a vowel boundary

One non-pluta external junction of already separated padas. The right
word is supplied with its onset segmented. Distinguish quotation by iti
in both registers and the particle uñ from ordinary i- and u-initial
words. A Vedic label identifies a particular input to the designation
test. We compute the effect on the common junction rules, omitting
accent and any additional Vedic sandhi. The comparison of optional
routes is local, without a global commitment to a single school's rules.

Follow the Kāśikā ad 1.1.11–19, in particular the three-form account
of uñ on the page for 1.1.17. Exclude the disputed maṇī + iva reading,
compounds and lexical overrides to the ordinary vowel junction.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.11.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.14.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.15.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.16.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.125.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.127.htm
-/

namespace Panini.Derivation.ProtectedForms

open Batch Grammar Pragrhya
open B127 (V)
open VowelJunction (analysisPhone vowelOf? fromReading)

inductive Next where
  | ordinary (first : V) (tail : String)
  | iti (vedic : Bool)
  | un
  deriving DecidableEq

def Next.onset : Next → V
  | .ordinary y _ => y | .iti _ => .i | .un => .u

def Next.tail : Next → String
  | .ordinary _ xs => xs | .iti _ => "ti" | .un => ""

def Next.context : Next → Following
  | .iti true => .vedicIti
  | .iti false => .nonVedicIti
  | _ => .other

def spell : Phone → String
  | .listed x => Visarga.iast x
  | .longA => "ā" | .longI => "ī" | .longU => "ū" | .longR => "ṝ"

def rightVowel : V → B192.Vowel
  | .a => .a | .aa => .aa | .i => .i | .ii => .ii | .u => .u | .uu => .uu
  | .r => .vocalicR | .rr => .longR | .l => .vocalicL
  | .e => .e | .o => .o | .ai => .ai | .au => .au

def Next.later : Next → B192.Following
  | .un => .unj []
  | n => .plain (.vowel (rightVowel n.onset)) []

/-- The glide annotation is present precisely for the post-expansion
step. Light and full articulation have identical IAST. The operation
distinguishes preservation from a competing short hiatus. -/
structure Output where
  op : VowelJunction.Operation
  style : Option B192.Reading
  text : String
  deriving DecidableEq, Repr

/-!
Run 8.3.18–19 and 21 on the final y/v produced by ec expansion.
Only the adjacent a/ā is needed for this test. There is no second
application of the earlier vowel rules to a hiatus from glide loss.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.18.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.19.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.3.21.htm
-/

def afterExpansion (x : Phone) (n : Next) (full : String) : List Output :=
  let long := x == .listed .ai || x == .listed .au
  let g : B192.Glide := if x == .listed .e || x == .listed .ai then .y else .v
  let v : B192.Vowel := if long then .aa else .a
  (B192.readings [.vowel v] (.glide g) n.later).map fun style =>
    ⟨.expand, some style,
     if style = .deleted then (if long then "ā" else "a") ++ n.onset.text else full⟩

def finish (r : Reading) (n : Next) (o : VowelJunction.Result) : List Output :=
  if o.operation = .expand then afterExpansion r.last n o.text
  else [⟨o.operation, none, if r.nasalFinal then "ū̐" ++ n.onset.text else o.text⟩]

def contacts (w : Form) (n : Next) : List Output :=
  (readings w n.context).flatMap fun r =>
    (fromReading r n.onset).flatMap (finish r n)

/-- Use an opaque prefix only for projections where the designation
cannot inspect it. For a multi-sound particle and adas supply the
relevant initial phones in w itself. -/
def phrase (pre : String) (w : Form) (n : Next) : List String :=
  let xs := pre ++ String.join (w.initial.map spell)
  (contacts w n).map fun o => xs ++ o.text ++ n.tail

private theorem finish_op {r : Reading} {n : Next} {o : VowelJunction.Result}
    {x : Output} (h : x ∈ finish r n o) : x.op = o.operation := by
  unfold finish at h
  split at h
  · rename_i he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    exact he.symm
  · rw [List.mem_singleton] at h
    rw [h]

private theorem preserved_result (x y : V) (p : Bool) (o : VowelJunction.Result)
    (h : o ∈ VowelJunction.enumerate .word p x y) (ho : o.operation = .preserve) :
    p = true ∧ o.text = x.text ++ y.text := by
  rcases VowelJunction.mem_enumerate_iff.mp h with ⟨hp, _, rfl⟩ | ⟨_, h'⟩
  · exact ⟨hp, rfl⟩
  · rcases h' with rfl | ⟨_, _, rfl⟩
    · have ne : (VowelJunction.target .word x y).operation ≠ .preserve := by
        cases x <;> cases y <;> decide
      contradiction
    · contradiction

/-- Detect the oral preservation path even when nasal replacement or
an ordinary sandhi path is also licensed. -/
def kept (x : Phone) (n : Next) : Output :=
  ⟨.preserve, none, spell x ++ n.onset.text⟩

private theorem printed {x : Phone} {v : V} (h : vowelOf? x = some v) :
    spell x = v.text := by
  cases x with
  | listed sound => cases sound <;> simp [vowelOf?] at h <;> subst v <;> rfl
  | _ => simp [vowelOf?] at h <;> subst v <;> rfl

-- coverage: 6.1.125 | kept_iff | The original oral vowels occur with the preserve operation exactly when a designation ground holds, even after subsequent glide edits.
-- connects: Panini.Pragrhya | Panini.Grammar.VowelJunction | kept_iff | A designation ground is necessary and sufficient for the unaltered pair to be returned as protected.
-- connects: Panini.Grammar.VowelJunction | Panini.Batch.B192 | kept_iff | No subsequent deletion or weakening of a glide invents a protected branch.
theorem kept_iff (w : Form) (n : Next) :
    kept w.last n ∈ contacts w n ↔ ∃ t, Ground w n.context t := by
  constructor
  · intro h
    obtain ⟨r, hr, ho⟩ := List.mem_flatMap.mp h
    obtain ⟨o, hh, hout⟩ := List.mem_flatMap.mp ho
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hh
    have hp := (preserved_result _ _ _ _ hx (finish_op hout).symm).1
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
    cases d with
    | plain => contradiction
    | marked => exact mem_outcomes_iff.mp hd
    | nasalU => exact ⟨.nasal, mem_outcomes_iff.mp hd⟩
  · intro h
    have hm : Outcome.marked ∈ outcomes w n.context := mem_outcomes_iff.mpr h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
      ((VowelJunction.vowelOf_domain _).mpr (marked_vowel hm))
    let r : Reading := ⟨w.initial, w.last, false, true⟩
    apply List.mem_flatMap.mpr
    refine ⟨r, List.mem_map.mpr ⟨.marked, hm, rfl⟩, ?_⟩
    simp [fromReading, r, hv, VowelJunction.protected_word, finish, kept, printed hv]

/-! ## An actual three-way inflectional ambiguity

The final e of a regular neuter a-stem can realize a direct dual
or the locative singular. In the latter case it fails the quantity
and quality test of 1.1.19. Compare the pūrvarūpa rule on ordinary e
at https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.1.109.htm .
-/

def eForm (cell : Paradigm.Cell) : Form :=
  .word [] (.listed .e) {ending := if cell.2 = .du then .nominalDual else .other,
                         locativeSense := cell.1 == .loc}

/-- Recover cells from a continuous spelling, given the underlying
neuter stem, the isolated ending e and the complete following word. -/
def analyzeE (stem : String) (n : Next) (heard : String) : List Paradigm.Cell :=
  match Integration.Retroflex.base? stem with
  | none => []
  | some b =>
    (Paradigm.analyze stem .neuter (b ++ "e")).filter fun cn =>
      decide (heard ∈ phrase b (eForm cn) n)

def separate (b : String) (n : Next) := b ++ ("e" ++ n.onset.text) ++ n.tail

/-- The non-dual's possible contact spellings, collapsing full and
light y to one spelling. A following uñ blocks retention of the glide. -/
def locativeTexts (n : Next) : List String :=
  if n.onset = .a then ["e"]
  else if n = .un then ["au"]
  else ["ay" ++ n.onset.text, "a" ++ n.onset.text]

private theorem locative_eq (n : Next) :
    (contacts (eForm (.loc, .sg)) n).map Output.text =
      if n.onset = .a then ["e"]
      else if n = .un then ["au"]
      else ["ay" ++ n.onset.text, "ay" ++ n.onset.text, "a" ++ n.onset.text] := by
  cases n with
  | ordinary y xs => cases y <;> rfl
  | iti vedic => cases vedic <;> rfl
  | un => rfl

-- coverage: 6.1.109 | locative_spellings | Short a is absorbed after the locative e, precluding later glide operations.
-- coverage: 8.3.19 | locative_spellings | Deletion gives a second spelling for expanded e before an ordinary non-a onset.
-- coverage: 8.3.21 | locative_spellings | Among the expanded e outcomes only deletion survives before the following particle uñ.
-- connects: Panini.Grammar.VowelJunction | Panini.Batch.B192 | locative_spellings | Pūrvarūpa excludes the glide stage, expansion supplies it and the following lexical context controls its deletion.
theorem locative_spellings (b w : String) (n : Next) :
    w ∈ phrase b (eForm (.loc, .sg)) n ↔
      ∃ x ∈ locativeTexts n, b ++ x ++ n.tail = w := by
  have h : phrase b (eForm (.loc, .sg)) n =
      ((contacts (eForm (.loc, .sg)) n).map Output.text).map (fun x => b ++ x ++ n.tail) := by
    simp [phrase, eForm, Form.initial, Function.comp_def, String.join]
  rw [h, locative_eq]
  by_cases ha : n.onset = .a <;> by_cases hu : n = .un <;>
    simp [locativeTexts, ha, hu, eq_comm, or_assoc]

private theorem different (b : String) (n : Next) :
    separate b n ∉ phrase b (eForm (.loc, .sg)) n := by
  rw [locative_spellings]
  rintro ⟨x, hx, he⟩
  have data := congrArg String.data he
  simp only [separate, String.data_append] at data
  have eq : x = "e" ++ n.onset.text :=
    congrArg String.mk (List.append_cancel_left (List.append_cancel_right data))
  rw [eq] at hx
  have ne : "e" ++ n.onset.text ∉ locativeTexts n := by
    cases n with
    | ordinary y xs => cases y <;> simp [locativeTexts, Next.onset, B127.V.text] <;> decide
    | iti vedic => cases vedic <;> decide
    | un => decide
  exact ne hx

private theorem dualE (b : String) (n : Next) :
    phrase b (eForm (.nom, .du)) n = [separate b n] ∧
    phrase b (eForm (.acc, .du)) n = [separate b n] := by
  have h : contacts (eForm (.nom, .du)) n = [kept (.listed .e) n] := by rfl
  have h' : eForm (.acc, .du) = eForm (.nom, .du) := rfl
  rw [h']
  simp [phrase, h, kept, separate, spell, Visarga.iast,
    show (eForm (.nom, .du)).initial = [] by rfl, String.join]

-- coverage: 1.1.11 | analyzeE_exact | On parsed neuter a-stems the unmodified pair leaves both direct dual readings and rules out the locative singular.
-- connects: Panini.Grammar.Paradigm | Panini.Pragrhya | analyzeE_exact | External contact separates the two protected dual cells from the third reading of the very same word in isolation.
-- connects: Panini.Grammar.Paradigm | Panini.Batch.B192 | analyzeE_exact | Even after optional or obligatory y deletion the singular can never mimic a dual in this frame.
theorem analyzeE_exact {stem b : String} (hb : Integration.Retroflex.base? stem = some b)
    (n : Next) (w : String) :
    analyzeE stem n w =
      if w = separate b n then [(.nom, .du), (.acc, .du)]
      else if w ∈ phrase b (eForm (.loc, .sg)) n then [(.loc, .sg)] else [] := by
  have hw : b ++ "e" ∈ Paradigm.forms b .neuter .nom .du := by
    unfold Paradigm.forms
    cases (Integration.Retroflex.nasalAfter b == 'R') <;> exact List.mem_singleton.mpr rfl
  have ha := Paradigm.analyze_exact hb hw
  change Paradigm.analyze stem .neuter (b ++ "e") =
    [(.nom, .du), (.acc, .du), (.loc, .sg)] at ha
  obtain ⟨hn, hc⟩ := dualE b n
  by_cases h : w = separate b n
  · subst w
    simp [analyzeE, hb, ha, hn, hc, different]
  · by_cases hl : w ∈ phrase b (eForm (.loc, .sg)) n <;>
      simp [analyzeE, hb, ha, hn, hc, h, hl]

theorem phale :
    analyzeE "phala" (.ordinary .a "tra") "phaleatra" = [(.nom, .du), (.acc, .du)] ∧
    analyzeE "phala" (.ordinary .a "tra") "phalayatra" = [] ∧
    analyzeE "phala" (.ordinary .a "tra") "phaletra" = [(.loc, .sg)] ∧
    analyzeE "phala" (.iti false) "phalayiti" = [(.loc, .sg)] ∧
    analyzeE "phala" (.iti false) "phalaiti" = [(.loc, .sg)] ∧
    analyzeE "phala" (.ordinary .u "") "phalayu" = [(.loc, .sg)] ∧
    analyzeE "phala" .un "phalayu" = [] ∧
    analyzeE "phala" .un "phalau" = [(.loc, .sg)] ∧
    analyzeE "vāri" (.iti false) "vāreiti" = [] := by
  decide +kernel

/-! ## Adas

Masculine principal pronoun in the nominative dual or plural. In the
Nyāsa on 1.1.12 the earlier dual test sees adau, ending in au. The
specific adas provision lets the changed sequence m + ū or ī count
despite 8.2.1. We keep the two stages apart. This is a local treatment
of visibility. Singular asau and further suffixes are outside this API.
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.80.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.81.htm
-/

def adasBase : B160.Nominal :=
  ⟨B170.tyadBase (.dental .adas) .principal true, .deictic .adas false, false⟩

def adasJunction (k : B160.Count) : List VowelJunction.Result :=
  match adasBase.stem, B160.directEnding adasBase .nom k with
  | ['a', 'd', 'a'], .keep (.direct .nom .du) => VowelJunction.primary .internal .a .au
  | ['a', 'd', 'a'], .replace "śī" => VowelJunction.primary .internal .a .ii
  | _, _ => []

def fused (k : B160.Count) : B189.WordForm :=
  match adasJunction k with
  | [⟨.vrddhi, "au"⟩] => [B189.shortV .a, .c .d, B189.longV .au]
  | [⟨.guna, "e"⟩] => [B189.shortV .a, .c .d, B189.longV .e]
  | _ => []

/-- Project just the output of the specific adas rule. The dual
designation has been tested at the earlier, unaltered stage. -/
def adas (k : B160.Count) : Option Form :=
  let num : B189.Number := match k with
    | .sg => .singular | .du => .dual | .pl => .plural
  match B189.inflectAdas num (fused k) [] with
  | [.v .a .short _, .c middle, .v .u .long _] =>
      some (.word [.listed .a, .listed middle] .longU {adas := true})
  | [.v .a .short _, .c middle, .v .i .long _] =>
      some (.word [.listed .a, .listed middle] .longI {adas := true})
  | _ => none

-- coverage: 7.2.102 | adas_stages | Principal adas supplies ada to the pronominal ending test.
-- coverage: 7.1.17 | adas_stages | Pronominal jas becomes śī whereas masculine dual au survives.
-- coverage: 8.2.80 | adas_stages | The fused dual au yields ū together with d to m.
-- coverage: 8.2.81 | adas_stages | The plural e formed by internal guṇa yields ī after m.
-- connects: Panini.Batch.B170 | Panini.Batch.B160 | adas_stages | The actual a-final output of the tyadādi operation controls the pronominal plural replacement.
-- connects: Panini.Batch.B160 | Panini.Grammar.VowelJunction | adas_stages | Dual au and the residue of śī give two different internal junctions.
-- connects: Panini.Grammar.VowelJunction | Panini.Batch.B189 | adas_stages | Send those junctions through the number-sensitive change of d and the vowel of adas.
theorem adas_stages :
    adasBase.stem = "ada".toList ∧
    B160.directEnding adasBase .nom .du = .keep (.direct .nom .du) ∧
    B160.directEnding adasBase .nom .pl = .replace "śī" ∧
    adasJunction .du = [⟨.vrddhi, "au"⟩] ∧ adasJunction .pl = [⟨.guna, "e"⟩] ∧
    adas .du = some (.word [.listed .a, .listed .m] .longU {adas := true}) ∧
    adas .pl = some (.word [.listed .a, .listed .m] .longI {adas := true}) ∧
    adas .sg = none := by decide

-- coverage: 1.1.12 | adas_phrases | For both fused nominatives only the changed adas form gives protected m plus a high vowel, before any represented onset.
-- connects: Panini.Batch.B189 | Panini.Pragrhya | adas_phrases | Show that adau fails the dual test and the actual post-change amū and amī are protected by the adas designation alone.
theorem adas_phrases (n : Next) :
    triggers (.word [.listed .a, .listed .d] (.listed .au) {ending := .nominalDual})
      n.context = [] ∧
    (adas .du).map (fun w => triggers w n.context) = some [.adas] ∧
    (adas .pl).map (fun w => triggers w n.context) = some [.adas] ∧
    (adas .du).map (fun w => phrase "" w n) = some ["amū" ++ n.onset.text ++ n.tail] ∧
    (adas .pl).map (fun w => phrase "" w n) = some ["amī" ++ n.onset.text ++ n.tail] := by
  have eq (x y z : String) : x ++ (y ++ z) = (x ++ y) ++ z := (String.append_assoc _ _ _).symm
  rw [show "amū" = "am" ++ "ū" from rfl, show "amī" = "am" ++ "ī" from rfl,
    ← eq "am" "ū", ← eq "am" "ī"]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem adas_controls :
    phrase "" (.word [.listed .a, .listed .m, .listed .u, .listed .k]
      (.listed .e) {adas := true}) (.ordinary .a "tra") = ["amuketra"] ∧
    phrase "śam" (.word [] .longI {}) (.ordinary .a "tra") = ["śamyatra", "śamiatra"] := by
  decide

/-!
## The Vedic śe substitute and the locative sense

We use the śe and instrumental pūrvasavarṇa examples of 7.1.39.
The special branch is an available reading. The final ī in dhītī
gives no evidence of locative sense. That sense has to be supplied
independently in examples such as gaurī and tanū.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.39.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.13.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/1/1.1.19.htm
-/

def special (reg : B161.Register) (head : B161.VedicHead)
    (c : B161.Case) (k : B161.Count) : Option (String × Form) := do
  let w ← B161.specialSup reg head (B161.source c k)
  let b := String.mk w.toList.dropLast
  match w.toList.getLast?, head with
  | some 'e', .personal _ => some (b, .word [] (.listed .e) {ending := .she})
  | some 'ī', .mati | some 'ī', .dhiti | some 'ī', .sustuti =>
      some (b, .word [] .longI {})
  | _, _ => none

def specialPhrase (reg : B161.Register) (head : B161.VedicHead)
    (c : B161.Case) (k : B161.Count) (n : Next) : Option (List String) :=
  (special reg head c k).map fun p => phrase p.1 p.2 n

-- coverage: 7.1.39 | she_phrase | The śe variant on the two unchanged personal trunks reaches the contact only in the Vedic nominative plural.
-- coverage: 1.1.13 | she_phrase | The e from śe survives before every supplied onset, with both personal pronouns.
-- connects: Panini.Batch.B161 | Panini.Pragrhya | she_phrase | The register and source slot select the śe substitute, which supplies the designation together with its generated final e.
theorem she_phrase (reg : B161.Register) (p : B161.Personal)
    (c : B161.Case) (k : B161.Count) (n : Next) :
    specialPhrase reg (.personal p) c k n =
      if reg = .vedic ∧ c = .nom ∧ k = .pl then
        some [separate p.pluralTrunk n] else none := by
  cases reg <;> cases c <;> cases k <;> first | rfl | cases p <;> rfl

def longFinal (x : B176.IU) (loc : Bool) : Form :=
  .word [] (match x with | .i => .longI | .u => .longU) {locativeSense := loc}

-- coverage: 1.1.19 | locative_high | Supplied locative sense preserves final ī and ū at all thirteen onsets where the unmarked readings cannot retain those vowel pairs.
-- connects: Panini.Pragrhya | Panini.Grammar.VowelJunction | locative_high | The unmarked primary rule and any shortened hiatus both miss the locative's full pair.
theorem locative_high (x : B176.IU) (n : Next) :
    (contacts (longFinal x true) n).map Output.text = [x.long ++ n.onset.text] ∧
    x.long ++ n.onset.text ∉ (contacts (longFinal x false) n).map Output.text := by
  cases n with
  | ordinary v tail =>
    have trim : (Next.ordinary v tail).onset = v := rfl
    rw [trim]
    change (contacts (longFinal x true) (.ordinary v "")).map Output.text = _ ∧
      _ ∉ (contacts (longFinal x false) (.ordinary v "")).map Output.text
    cases x <;> cases v <;> decide
  | un => cases x <;> decide
  | iti vedic => cases x <;> cases vedic <;> decide

-- connects: Panini.Batch.B161 | Panini.Grammar.VowelJunction | instrumental | Instrumental pūrvasavarṇa supplies the same final ī but never licenses the protected locative pair.
theorem instrumental (n : Next) (head : B161.VedicHead)
    (h : head ∈ [.mati, .dhiti, .sustuti]) :
    special .vedic head .ins .sg =
      some (String.mk head.stem.toList.dropLast, longFinal .i false) ∧
    "ī" ++ n.onset.text ∉
      ((special .vedic head .ins .sg).toList.flatMap fun x => contacts x.2 n).map Output.text := by
  have he : special .vedic head .ins .sg =
      some (String.mk head.stem.toList.dropLast, longFinal .i false) := by
    simp at h
    rcases h with rfl | rfl | rfl <;> rfl
  rw [he]
  simpa [B176.IU.long] using (locative_high .i n).2

theorem vedic_examples :
    specialPhrase .vedic (.personal .asmad) .nom .pl (.ordinary .i "ndrābṛhaspatī") =
      some ["asmeindrābṛhaspatī"] ∧
    specialPhrase .vedic (.personal .yusmad) .nom .pl (.iti false) = some ["yuṣmeiti"] ∧
    specialPhrase .ordinary (.personal .yusmad) .nom .pl (.iti false) = none ∧
    phrase "gaur" (longFinal .i true) (.ordinary .a "dhi") = ["gaurīadhi"] ∧
    phrase "tan" (longFinal .u true) (.iti true) = ["tanūiti"] ∧
    specialPhrase .vedic .dhiti .ins .sg (.ordinary .a "tra") =
      some ["dhītyatra", "dhītiatra"] := by decide

/-!
## From short i/u to a vocative e/o

The residue of vocative su is s. Test its loss *after* guṇa, then
carry the identity of the conditioning ending across that loss.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.108.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.69.htm
-/

def vocative (v : V) : Form := .word [] (analysisPhone v) {ending := .sambuddhi}

def afterSu (voc : Bool) (f : B176.Form) : Option (String × Form) := do
  let v ← match f.last with
    | "e" => some V.e
    | "o" => some V.o
    | _ => none
  if f.ending = "s" ∧ f.aug = "" ∧
      B126.vocativeResidue voc (VowelJunction.phone v) (.p .s) [] = [] then
    some (f.base, vocative v)
  else none

def address (b : String) (x : B176.IU) (g : B176.Gender) :=
  (B176.decline (.short b x g) .voc).filterMap (afterSu true)

def sayAddress (b : String) (x : B176.IU) (g : B176.Gender) (n : Next) :=
  (address b x g).flatMap fun p => phrase p.1 p.2 n

-- coverage: 7.3.108 | address_eq | The short i and u nouns supply guṇa e and o in the vocative for both modeled genders.
-- coverage: 6.1.69 | address_eq | The vocative ending loses its s after those guṇa vowels, with a negative control for the ending's identity.
-- connects: Panini.Batch.B176 | Panini.Batch.B126 | address_eq | A graded address supplies the e or o on which vocative residue deletion depends.
theorem address_eq (b : String) (x : B176.IU) (g : B176.Gender) :
    address b x g = [(b, vocative (if x = .i then .e else .o))] ∧
    (B176.decline (.short b x g) .voc).filterMap (afterSu false) = [] := by
  cases x <;> cases g <;> exact ⟨rfl, rfl⟩

-- coverage: 1.1.16 | address_protected_iff | For short i/u vocatives only the u-stem before non-Vedic iti has the extra preservation branch.
-- connects: Panini.Batch.B176 | Panini.Pragrhya | address_protected_iff | Recover the underlying short u and following non-Vedic iti from a preserved address vowel.
theorem address_protected_iff (b : String) (x : B176.IU) (g : B176.Gender) (n : Next) :
    (∃ p ∈ address b x g, kept p.2.last n ∈ contacts p.2 n) ↔
      x = .u ∧ n = .iti false := by
  rw [(address_eq b x g).1]
  simp only [List.mem_singleton, exists_eq_left, kept_iff]
  rw [← show Outcome.marked ∈ outcomes (vocative (if x = .i then .e else .o)) n.context ↔
    ∃ t, Ground (vocative (if x = .i then .e else .o)) n.context t from mem_outcomes_iff]
  cases x <;> cases n with
  | ordinary y tail => simp [Next.context] <;> decide
  | iti vedic => cases vedic <;> decide
  | un => decide

-- coverage: 8.3.18 | address_choices | At the expansion of vocative o before iti, light v coexists with full v and deletion.
-- connects: Panini.Batch.B126 | Panini.Batch.B192 | address_choices | At the o exposed by s loss, full v, light v and deletion from av coexist with preservation only before non-Vedic iti.
theorem address_choices (b : String) (g : B176.Gender) (vedic : Bool) :
    let changed : List Output :=
      [⟨.expand, some (.full (.glide .v)), "avi"⟩,
       ⟨.expand, some (.light .v), "avi"⟩, ⟨.expand, some .deleted, "ai"⟩]
    ((address b .u g).flatMap fun p => contacts p.2 (.iti vedic)) =
      changed ++ (if vedic then [] else [⟨.preserve, none, "oi"⟩]) := by
  cases g <;> cases vedic <;> rfl

theorem address_examples :
    sayAddress "vāy" .u .masc (.iti false) =
      ["vāyaviti", "vāyaviti", "vāyaiti", "vāyoiti"] ∧
    sayAddress "vāy" .u .masc (.ordinary .a "tra") = ["vāyotra"] ∧
    sayAddress "bhān" .u .masc (.iti true) =
      ["bhānaviti", "bhānaviti", "bhānaiti"] ∧
    sayAddress "agn" .i .masc (.iti false) =
      ["agnayiti", "agnayiti", "agnaiti"] := by decide

/-! ## Particles

A single oral vowel is not by itself a lexical analysis. Supply .ang
and .un separately. Nasalized ū is printed with a combining candrabindu.
-/

-- coverage: 1.1.14 | particle_iff | Every single-vowel ordinary particle preserves its vowel, with āṅ and uñ represented by separate constructors.
-- coverage: 1.1.15 | particle_iff | For an ordinary multi-sound particle, a protected contact exists exactly for final o, including before short a.
theorem particle_iff (xs : List Phone) (v : V) (n : Next) :
    kept (analysisPhone v) n ∈ contacts (.particle xs (analysisPhone v)) n ↔
      xs = [] ∨ v = .o := by
  let w := Form.particle xs (analysisPhone v)
  change kept w.last n ∈ contacts w n ↔ _
  rw [kept_iff, ← show Outcome.marked ∈ outcomes w n.context ↔ ∃ t, Ground w n.context t
      from mem_outcomes_iff]
  unfold w
  cases xs with
  | nil =>
    rw [single_iff]
    have hv := (VowelJunction.vowelOf_domain (analysisPhone v)).mp
      (by rw [VowelJunction.vowelOf_roundtrip]; rfl)
    simp [hv]
  | cons p ps =>
    rw [particleO_iff]
    cases v <;> simp [analysisPhone] <;> decide

-- coverage: 1.1.14 | ang_exception | Homophonous unmarked ā and āṅ differ in preservation before every onset in the model.
theorem ang_exception (n : Next) :
    kept .longA n ∈ contacts (.particle [] .longA) n ∧
    kept .longA n ∉ contacts .ang n := by
  constructor
  · exact (particle_iff [] .aa n).mpr (.inl rfl)
  · change kept Form.ang.last n ∉ contacts .ang n
    rw [kept_iff, ← show Outcome.marked ∈ outcomes .ang n.context ↔
      ∃ t, Ground .ang n.context t from mem_outcomes_iff, ang_plain]
    decide

theorem particle_examples :
    phrase "" (.particle [] .longA) (.ordinary .u "dakāntāt") = ["āudakāntāt"] ∧
    phrase "" .ang (.ordinary .u "dakāntāt") = ["odakāntāt"] ∧
    phrase "" (.particle [.listed .p, .listed .r] (.listed .a))
      (.ordinary .a "gnaye") = ["prāgnaye"] ∧
    phrase "" (.particle [.listed .a, .listed .h] (.listed .o))
      (.ordinary .a "tra") = ["ahoatra"] ∧
    phrase "" (.particle [.longA, .listed .h] (.listed .o))
      (.iti false) = ["āhoiti"] := by decide

-- coverage: 1.1.17 | un_alternatives | Every onset except non-Vedic iti has just the protected reading of uñ. Quotation allows the extra oral branches.
theorem un_alternatives (n : Next) :
    contacts .un n =
      if n = .iti false then
        [⟨.yan, none, "vi"⟩, ⟨.hiatus, none, "ui"⟩,
         ⟨.preserve, none, "ui"⟩, ⟨.preserve, none, "ū̐i"⟩]
      else [kept (.listed .u) n] := by
  cases n with
  | ordinary y tail => rfl
  | iti vedic => cases vedic <;> rfl
  | un => rfl

-- coverage: 1.1.18 | un_contrast | The nasal long ū replacement is retained with its nasal mark in the rendered phrase.
-- coverage: 6.1.127 | un_contrast | The unprotected u plus i branch admits a short hiatus distinct in provenance from protected u.
-- connects: Panini.Pragrhya | Panini.Grammar.VowelJunction | un_contrast | The four contact paths give three distinct spellings after nasalization is printed, collapsing only the two oral ui paths.
theorem un_contrast :
    contacts .un (.iti false) =
      [⟨.yan, none, "vi"⟩, ⟨.hiatus, none, "ui"⟩,
       ⟨.preserve, none, "ui"⟩, ⟨.preserve, none, "ū̐i"⟩] ∧
    (phrase "" .un (.iti false)).eraseDups = ["viti", "uiti", "ū̐iti"] ∧
    phrase "" .un (.iti true) = ["uiti"] ∧
    phrase "" .un (.ordinary .i "ha") = ["uiha"] := by decide

end Panini.Derivation.ProtectedForms
