import Panini.Batch.B069
import Panini.Batch.B070
import Panini.Batch.B112
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Grammar.Phonemes
import Panini.Grammar.Paradigm

/-!
# Recovering the source of a descendant noun

This is a closed sample of the *apatya* reading at 4.1.129–140.
It assumes descent and the choice of a derivative. A technical gotra
generation is not required. We take the Kāśikā's godhā alternatives
together, including ārak without a restriction on the speaker. The
kṣudrā flag is an input to the rule in the commentary, never inferred
about a person. We assume the jāti qualification on rājan and kṣatra,
the -srīya spelling for both aunt forms and the indicated members of
gṛṣṭyādi. Empty output means no choice within this fragment. In
particular we do not supply a general fallback for a nonanimal jambu.

We compute the initial grade, final loss, suffix substitutions and
unaccented masculine nominative singular at pause. The affix inventory
has only the indicated final markers. The technical initials of 7.1.2
are supplied as such. The two bahu readings differ in their structure
even where they have identical sounds. Compound first members are
already prepared for attachment. No other compound boundary operations,
accent, further descent or external sandhi are attempted.

Kāśikāvṛtti on 4.1.129–140, 6.1.66, 6.4.147–148, 7.1.2 and 7.2.117–118
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/03/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
-/

namespace Panini.Derivation.GotraLoss

open Batch Grammar

inductive Left where
  | bare | bahuc | memberBahu | adhya
  deriving DecidableEq, Repr

def Left.structureOf : Left → B070.Left
  | .bare => .bare
  | .bahuc => .bahuc
  | .memberBahu => .member "bahu"
  | .adhya => .member "āḍhya"

inductive Input where
  | godha
  | kana (ksudra : Bool) | dasi (ksudra : Bool)
  | aunt (maternal : Bool)
  | kamandalu (animal : Bool) | jambu (animal : Bool) | grsti (animal : Bool)
  | hrsti | hali | bali
  | rajan (jati : Bool) | svasura | ksatra (jati : Bool)
  | kula (left : Left)
  deriving DecidableEq, Repr

def Input.head : Input → String
  | .godha => "goDA"
  | .kana _ => "kARA"
  | .dasi _ => "dAsI"
  | .aunt true => "mAtfzvasf"
  | .aunt false => "pitfzvasf"
  | .kamandalu _ => "kamaRqalu"
  | .jambu _ => "jambu"
  | .grsti _ => "gfzwi"
  | .hrsti => "hfzwi"
  | .hali => "hali"
  | .bali => "bali"
  | .rajan _ => "rAjan"
  | .svasura => "SvaSura"
  | .ksatra _ => "kzatra"
  | .kula _ => "kula"

def Input.left : Input → B070.Left
  | .kula l => l.structureOf
  | _ => .bare

def Input.sounds (x : Input) : String :=
  match x with
  | .kula .bahuc => B112.Piece.bahuc.attach x.head
  | .kula .memberBahu => "bahu" ++ x.head
  | .kula .adhya => "AQya" ++ x.head
  | _ => x.head

def Input.context : Input → B070.Context
  | .kana k | .dasi k => { ksudra := k }
  | .kamandalu q | .jambu q | .grsti q => { quadruped := q }
  | .rajan j | .ksatra j => { jati := j }
  | _ => {}

inductive Affix where
  | dhak | dhrak | arak | chan | dhanj | yat | gha | inj | an | kha | dhakanj
  deriving DecidableEq, Repr

def earlier : B069.Affix → Option Affix
  | .dhak => some .dhak
  | .dhrak => some .dhrak
  | .arak => some .arak
  | _ => none

def later : B070.Affix → Option Affix
  | .dhak => some .dhak
  | .dhrak => some .dhrak
  | .chan => some .chan
  | .dhanj => some .dhanj
  | .yat => some .yat
  | .gha => some .gha
  | .inj => some .inj
  | .an => some .an
  | .kha => some .kha
  | .dhakanj => some .dhakanj
  | _ => none

/-- Use the affix selectors, without consulting their output spellings. -/
def choices (x : Input) : List Affix :=
  (Phonemes.slpToIAST? x.head).toList.flatMap fun w =>
    if x = .godha then (B069.namePlans w false).filterMap (fun p => earlier p.affix)
    else (B070.choices w x.context x.left).filterMap later

def Affix.citation : Affix → String
  | .dhak => "Qak"
  | .dhrak => "Qrak"
  | .arak => "Arak"
  | .chan => "CaR"
  | .dhanj => "QaY"
  | .yat => "yat"
  | .gha => "Ga"
  | .inj => "iY"
  | .an => "aR"
  | .kha => "Ka"
  | .dhakanj => "QakaY"

def Affix.marker (a : Affix) : B170.Marker :=
  match a.citation.data.getLast? with
  | some 'k' => .kit
  | some 'Y' => .nyit
  | some 'R' => .nit
  | _ => .plain

/-- The t of yat is indicatory but plays no role in initial grade. -/
def Affix.expanded (a : Affix) : List Char :=
  let cs := a.citation.data
  B159.expandInitial (if cs.getLast? = some 'a' then cs else cs.dropLast)

/-- Of the expanded suffixes here only ḍhrak has y before r. -/
def Affix.exponent (a : Affix) : List Char :=
  match a.expanded with
  | 'e' :: 'y' :: 'r' :: rest =>
    if B126.glideResidue (.p .y) [.p .r] = [] then 'e' :: 'r' :: rest else a.expanded
  | cs => cs

-- coverage: 6.1.66 | dhrak_loss | In this suffix inventory only expanded ḍhrak loses the y before r.
-- coverage: 7.1.2 | dhrak_loss | The initial ḍh replacement yields eyr before y deletion and ey in all three other ḍh types.
-- connects: Panini.Batch.B159 | Panini.Batch.B126 | dhrak_loss | Expansion of ḍh creates the glide deletion site in ḍhrak.
theorem dhrak_loss (a : Affix) :
    (a.exponent ≠ a.expanded ↔ a = .dhrak) ∧
    Affix.dhrak.expanded = "eyra".data ∧ Affix.dhrak.exponent = "era".data ∧
    Affix.dhak.exponent = "eya".data ∧ Affix.dhanj.exponent = "eya".data ∧
    Affix.dhakanj.exponent = "eyaka".data := by
  cases a <;> decide

/-- Two different markers have the same realization and strengthening
on ordinary inputs. The choice cannot be made from eya alone. -/
theorem eya_neutralization (w : List Char) :
    Affix.dhak.marker ≠ Affix.dhanj.marker ∧
    B170.strengthen (.taddhita Affix.dhak.marker false) w ++ Affix.dhak.exponent =
    B170.strengthen (.taddhita Affix.dhanj.marker false) w ++ Affix.dhanj.exponent :=
  ⟨by decide, rfl⟩

/-- The only ṛ-final inputs are the two aunts. With chaṇ the vowel
meets ī and leaves r. With ḍhak it has already disappeared. -/
def boundary (w : List Char) (a : Affix) : List Char :=
  if w.getLast? = some 'f' then
    if a = .dhak then w.dropLast
    else if a.exponent.head? = some 'I' ∧ B126.beforeVowel (.p .«ṛ») = [.p .r]
      then w.dropLast ++ ['r'] else w
  else if a = .dhanj ∧ w.getLast? = some 'u' then B158.uEdit (.tad .dha) w
  else B158.aiEdit (.tad .other) w

-- coverage: 4.1.133 | aunt_boundary | In the two licensed ṛ-final inputs the ḍhak deletion removes precisely the last vowel.
-- coverage: 4.1.134 | aunt_boundary | The same final contrast applies to the maternal as to the paternal member.
theorem aunt_boundary (pre : List Char) :
    boundary (pre ++ ['f']) .dhak = pre ∧
    boundary (pre ++ ['f']) .chan = pre ++ ['r'] := by
  simp [boundary, show Affix.chan.exponent.head? = some 'I' from rfl,
    show B126.beforeVowel (.p .«ṛ») = [.p .r] from rfl]

def bases (x : Input) (a : Affix) : List (List Char) :=
  match x, a with
  | .rajan _, .yat => B159.nBases (.a x.sounds.data.dropLast.dropLast) (.ya .other)
  | .rajan _, .an => B159.nBases (.a x.sounds.data.dropLast.dropLast) (.an .descendant)
  | _, _ => [boundary x.sounds.data a]

def render (x : Input) (a : Affix) : List String :=
  (bases x a).filterMap fun base =>
    let grade := B170.strengthen (.taddhita a.marker false) base
    Phonemes.slpToIAST? (String.mk (grade ++ a.exponent))

def stems (x : Input) : List (Affix × String) :=
  (choices x).flatMap fun a => (render x a).map (a, ·)


/-- Independent IAST outputs from both affix models, including the
original order and multiplicity irrespective of marker translation. -/
def earlierForms (x : Input) : List String :=
  (Phonemes.slpToIAST? x.head).toList.flatMap fun w =>
    if x = .godha then B069.nameForms w
    else (B070.forms w x.context x.left).map Prod.snd

def table : Input → List (Affix × String)
  | .godha => [(.dhak, "gaudheya"), (.dhrak, "gaudhera"), (.arak, "gaudhāra")]
  | .kana k => (if k then [(.dhrak, "kāṇera")] else []) ++ [(.dhak, "kāṇeya")]
  | .dasi k => (if k then [(.dhrak, "dāsera")] else []) ++ [(.dhak, "dāseya")]
  | .aunt false => [(.chan, "paitṛṣvasrīya"), (.dhak, "paitṛṣvaseya")]
  | .aunt true => [(.chan, "mātṛṣvasrīya"), (.dhak, "mātṛṣvaseya")]
  | .kamandalu q => if q then [(.dhanj, "kāmaṇḍaleya")] else []
  | .jambu q => if q then [(.dhanj, "jāmbeya")] else []
  | .grsti _ => [(.dhanj, "gārṣṭeya")]
  | .hrsti => [(.dhanj, "hārṣṭeya")]
  | .hali => [(.dhanj, "hāleya")]
  | .bali => [(.dhanj, "bāleya")]
  | .rajan true => [(.yat, "rājanya")]
  | .rajan false => [(.an, "rājana")]
  | .svasura => [(.yat, "śvaśurya")]
  | .ksatra true => [(.gha, "kṣatriya")]
  | .ksatra false => [(.inj, "kṣātri")]
  | .kula .bare => [(.kha, "kulīna"), (.yat, "kulya"), (.dhakanj, "kauleyaka")]
  | .kula .bahuc => [(.kha, "bahukulīna"), (.yat, "bahukulya"), (.dhakanj, "bāhukuleyaka")]
  | .kula .memberBahu => [(.kha, "bahukulīna")]
  | .kula .adhya => [(.kha, "āḍhyakulīna")]

-- coverage: 4.1.129 | agreement | Godhā has both ḍhrak with y loss and the śubhrādi ḍhak form.
-- coverage: 4.1.130 | agreement | The ārak alternative gives gaudhāra in addition to both ḍh paths.
-- coverage: 4.1.131 | agreement | The marked readings of kāṇā and dāsī gain ḍhrak and keep ḍhak without ārak.
-- coverage: 4.1.132 | agreement | Paternal aunt with chaṇ retains the glide r after vṛddhi of the initial i.
-- coverage: 4.1.133 | agreement | The paternal aunt's distinct ḍhak choice loses ṛ altogether and yields paitṛṣvaseya.
-- coverage: 4.1.134 | agreement | The maternal aunt has both alternatives and the same final contrast.
-- coverage: 4.1.135 | agreement | The quadruped readings of kamaṇḍalu and jambu license ḍhañ and lose u.
-- coverage: 4.1.136 | agreement | The four listed gṛṣṭyādi inputs take ḍhañ, with just one result on the gṛṣṭi overlap.
-- coverage: 4.1.137 | agreement | Rājan takes yat in the jāti reading and aṇ otherwise, preserving an both ways. Śvaśura gives śvaśurya.
-- coverage: 4.1.138 | agreement | The jāti condition distinguishes kṣatriya with gha from kṣātri with iñ.
-- coverage: 4.1.139 | agreement | Simple kula, bahuc and the two compound inputs all preserve the kha form.
-- coverage: 4.1.140 | agreement | Yat and ḍhakañ supplement kha for simple kula and preposed bahuc only.
-- connects: Panini.Batch.B069 | Panini.Batch.B170 | agreement | The three godhā derivatives agree with first-vowel strengthening by their k marker.
-- connects: Panini.Batch.B070 | Panini.Batch.B158 | agreement | Ḍhañ on the two u stems and the four i stems grades the base after final loss.
-- connects: Panini.Batch.B070 | Panini.Batch.B159 | agreement | The rājan choices both preserve an, and the two aunt suffixes undergo distinct initial expansions.
-- connects: Panini.Batch.B070 | Panini.Batch.B126 | agreement | The aunts show the r glide on the chaṇ branch, and the ḍhrak choices on feminine sources lose y.
theorem agreement (x : Input) :
    stems x = table x ∧ (stems x).map Prod.fst = choices x ∧
    (stems x).map Prod.snd = earlierForms x := by
  cases x with
  | kana b | dasi b | aunt b | kamandalu b | jambu b | grsti b | rajan b | ksatra b =>
    cases b <;> decide +kernel
  | kula l => cases l <;> decide +kernel
  | _ => decide +kernel

theorem stems_iff (x : Input) (a : Affix) (s : String) :
    (a,s) ∈ stems x ↔ a ∈ choices x ∧ s ∈ render x a := by
  simp [stems]

/-- Exact preconditions for *producing* the bahuc input, retaining the
affix analysis separately from an identically spelled compound. -/
def afterBahu (e : B112.Ending) (r : B112.Reading) : List (Affix × String) :=
  (B112.realize e r "kula").flatMap fun p =>
    if p = (.bahuc, (Input.kula .bahuc).sounds) then stems (.kula .bahuc) else []

-- connects: Panini.Batch.B112 | Panini.Batch.B070 | bahu_source | The preceding nominal bahuc operation supplies no first compound member and hence preserves both options alongside kha.
theorem bahu_source (e : B112.Ending) (r : B112.Reading) :
    afterBahu e r =
      (if e = .sup ∧ r = .slightShortfall then table (.kula .bahuc) else []) ∧
    (Input.kula .bahuc).sounds = (Input.kula .memberBahu).sounds ∧
    stems (.kula .memberBahu) = [(.kha, "bahukulīna")] := by
  simp only [afterBahu, (agreement _).1]
  cases e <;> cases r <;> decide


/-! ## Nominative singular and recovery

Both the ordinary a stems and the short i of kṣātri retain the single
s from su. The actual vowel has to be seen by the ending-loss test.
The search space contains every input, including the negative controls. -/

def shortFinal (s : String) : Prop := s.data.getLast? ∈ [some 'a', some 'i']

instance (s : String) : Decidable (shortFinal s) := by unfold shortFinal; infer_instance

def nominal (s : String) : List String :=
  let v : Option B126.Phone := match s.data.getLast? with
    | some 'a' => some (.p .a)
    | some 'i' => some (.p .i)
    | _ => none
  v.toList.flatMap fun p =>
    if B126.endingResidue p .neither .su [.p .s] = [.p .s] then
      Paradigm.pause (String.mk (s.data ++ B128.Sup.su.letters))
    else []

theorem short_su (s : String) (h : shortFinal s) : nominal s = [s ++ "ḥ"] := by
  simp only [shortFinal, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h <;> unfold nominal <;> rw [h] <;>
    change Paradigm.pause (String.mk (s.data ++ ['s'])) ++ [] = _ <;>
    rw [List.append_nil, (Paradigm.final_s s.data).2.2] <;> rfl

theorem short_outputs (x : Input) : ∀ p ∈ stems x, shortFinal p.2 := by
  rw [(agreement x).1]
  cases x with
  | kana b | dasi b | aunt b | kamandalu b | jambu b | grsti b | rajan b | ksatra b =>
    cases b <;> decide
  | kula l => cases l <;> decide
  | _ => decide

def words (x : Input) : List (Affix × String) :=
  (stems x).flatMap fun p => (nominal p.2).map (p.1, ·)

def atPause (p : Affix × String) := (p.1, p.2 ++ "ḥ")

-- connects: Panini.Batch.B070 | Panini.Grammar.Paradigm | words_eq | All selected descendant nouns retain their suffix and receive visarga at pause, including kṣātri.
-- connects: Panini.Batch.B069 | Panini.Batch.B126 | words_eq | Each godhā derivative survives the final consonant test for nominative su.
theorem words_eq (x : Input) : words x = (stems x).map atPause := by
  unfold words
  have h := short_outputs x
  generalize stems x = ps at *
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons, short_su _ (h p (by simp)),
      ih (fun q hq => h q (List.mem_cons_of_mem p hq))]
    rfl

def inputs : List Input :=
  [.godha, .kana false, .kana true, .dasi false, .dasi true,
   .aunt false, .aunt true, .kamandalu false, .kamandalu true,
   .jambu false, .jambu true, .grsti false, .grsti true,
   .hrsti, .hali, .bali, .rajan false, .rajan true, .svasura, .ksatra false, .ksatra true,
   .kula .bare, .kula .bahuc, .kula .memberBahu, .kula .adhya]

theorem input_mem (x : Input) : x ∈ inputs := by
  cases x with
  | kana b | dasi b | aunt b | kamandalu b | jambu b | grsti b | rajan b | ksatra b =>
    cases b <;> decide
  | kula l => cases l <;> decide
  | _ => decide

abbrev Row := Input × Affix × String

def index : List Row := inputs.flatMap fun x => (words x).map (x, ·)

def recover (w : String) : List (Input × Affix) :=
  (index.filter fun p => p.2.2 = w).map fun p => (p.1,p.2.1)

theorem index_iff (x : Input) (a : Affix) (w : String) :
    (x,a,w) ∈ index ↔ (a,w) ∈ words x := by
  simp [index, input_mem]

theorem recover_index (x : Input) (a : Affix) (w : String) :
    (x,a) ∈ recover w ↔ (x,a,w) ∈ index := by
  simp [recover]

/-- No assumption on the query string. Both the selected affix and
the stem it produced must be present. -/
theorem inverse (x : Input) (a : Affix) (w : String) :
    (x,a) ∈ recover w ↔
      a ∈ choices x ∧ ∃ s ∈ render x a, w = s ++ "ḥ" := by
  rw [recover_index, index_iff, words_eq]
  simp only [List.mem_map, Prod.exists, atPause, Prod.mk.injEq, stems_iff]
  constructor
  · rintro ⟨b,s,⟨hb,hs⟩,rfl,hw⟩
    exact ⟨hb,s,hs,hw.symm⟩
  · rintro ⟨ha,s,hs,rfl⟩
    exact ⟨a,s,⟨ha,hs⟩,rfl,rfl⟩

private def checked : List Row := inputs.flatMap fun x => ((table x).map atPause).map (x, ·)

private theorem index_eq : index = checked := by
  have h : words = fun x => (table x).map atPause :=
    funext fun x => by rw [words_eq, (agreement x).1]
  rw [index, h]
  rfl


/-! ## Exhaustive ambiguity classification

Except for the four spellings below an observed word has a singleton
analysis. This is a property of the derived search index, with both
directions checked over arbitrary strings. -/

def ambiguous : List String := ["kāṇeyaḥ", "dāseyaḥ", "gārṣṭeyaḥ", "bahukulīnaḥ"]

def alternatives (x : Input) (a : Affix) (w : String) : List (Input × Affix) :=
  if w = "kāṇeyaḥ" then [(.kana false,.dhak), (.kana true,.dhak)]
  else if w = "dāseyaḥ" then [(.dasi false,.dhak), (.dasi true,.dhak)]
  else if w = "gārṣṭeyaḥ" then [(.grsti false,.dhanj), (.grsti true,.dhanj)]
  else if w = "bahukulīnaḥ" then [(.kula .bahuc,.kha), (.kula .memberBahu,.kha)]
  else [(x,a)]

/-- One comparison for each generated row suffices, even though the
query word is unbounded. -/
private theorem exhaustive :
    ∀ p ∈ index, recover p.2.2 = alternatives p.1 p.2.1 p.2.2 := by
  unfold recover
  rw [index_eq]
  decide +kernel

theorem recovered (x : Input) (a : Affix) (w : String) (hw : (x,a) ∈ recover w) :
    recover w = alternatives x a w := exhaustive _ ((recover_index x a w).mp hw)

/-- Even the four ambiguous spellings recover the affix. In particular
the neutralization at eya does not force the whole word to be ambiguous. -/
theorem affix_unique {x y : Input} {a b : Affix} {w : String}
    (ha : (x,a) ∈ recover w) (hb : (y,b) ∈ recover w) : a = b := by
  have h := recovered x a w ha
  rw [h] at ha hb
  have h₁ : a ∈ (alternatives x a w).map Prod.snd := List.mem_map_of_mem ha
  have h₂ : b ∈ (alternatives x a w).map Prod.snd := List.mem_map_of_mem hb
  unfold alternatives at h₁ h₂
  repeat' first | split at h₁ | split at h₂
  all_goals simp_all

theorem readings (w : String) (h : recover w ≠ []) :
    (recover w).Nodup ∧ (recover w).length = (if w ∈ ambiguous then 2 else 1) := by
  obtain ⟨⟨x,a⟩,hw⟩ := List.exists_mem_of_ne_nil _ h
  rw [recovered x a w hw]
  unfold alternatives
  split
  · rename_i e; subst w; decide
  split
  · rename_i e; subst w; decide
  split
  · rename_i e; subst w; decide
  split
  · rename_i e; subst w; decide
  · simp_all [ambiguous]

theorem ambiguity_iff (w : String) : 1 < (recover w).length ↔ w ∈ ambiguous := by
  constructor
  · intro h
    have hn : recover w ≠ [] := by intro he; simp [he] at h
    rw [(readings _ hn).2] at h
    split at h <;> simp_all
  · intro h
    simp only [ambiguous, List.mem_cons, List.not_mem_nil, or_false] at h
    unfold recover
    rw [index_eq]
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

theorem controls :
    recover "gaudhāraḥ" = [(.godha, .arak)] ∧
    recover "kāṇeraḥ" = [(.kana true, .dhrak)] ∧
    recover "paitṛṣvasrīyaḥ" = [(.aunt false, .chan)] ∧
    recover "mātṛṣvaseyaḥ" = [(.aunt true, .dhak)] ∧
    recover "jāmbeyaḥ" = [(.jambu true, .dhanj)] ∧
    recover "rājanyaḥ" = [(.rajan true, .yat)] ∧
    recover "kṣātriḥ" = [(.ksatra false, .inj)] ∧
    recover "bāhukuleyakaḥ" = [(.kula .bahuc, .dhakanj)] ∧
    recover "gaudheyraḥ" = [] ∧ recover "paitṛṣvasreyaḥ" = [] ∧
    recover "jāmbaveyaḥ" = [] ∧ recover "bahukauleyakaḥ" = [] := by
  unfold recover
  rw [index_eq]
  decide +kernel

end Panini.Derivation.GotraLoss
