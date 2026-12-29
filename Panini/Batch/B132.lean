import Std

/-!
# Local word accents, Aṣṭādhyāyī 6.1.181–200

The numbering follows the project's pinned ashtadhyayi-com/data sūtra table.
References are the Kāśikāvṛtti and Nyāsa under the matching sūtra headings at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.181.htm
through 6.1.200.htm (some page headers use an alternative numbering).
For 6.1.194–196 see also the Kāśikā scan
https://sanskritlibrary.org/kasikaImages/kasika-p646.pdf and the commentary at
https://sanskritdictionary.com/panini/6-1-196 . For 6.1.199 see
https://sanskritdictionary.com/panini/6-1-199 .

Each inner list is a single pattern in vowel order. Multiple outer entries
are alternative readings. Low means no independent accent at this stage.
No dependent svarita, sentence deaccentuation, or segmental derivation.
Inputs use SLP1. Morphological boundaries, lexical sense, marker status and
pre-existing accents are supplied where needed. Inputs must describe the
same analysis. Each function has its own domain, specified below.
-/

namespace Panini.Batch.B132

inductive Tone where
  | low | udatta | svarita
  deriving Repr, DecidableEq

abbrev Pattern := List Tone

def lows (n : Nat) : Pattern := List.replicate n .low

/-- The two numbers count vowels to either side of the marked nucleus. -/
def acute (l r : Nat) : Pattern := lows l ++ .udatta :: lows r

theorem one_peak (l r : Nat) :
    (acute l r).length = l + (r + 1) ∧
    (acute l r).idxOf .udatta = l ∧ (acute l r).count .udatta = 1 := by
  simp [acute, lows, List.idxOf_append, List.mem_replicate, List.count_replicate]

theorem different_sites {l r a b : Nat} (h : l ≠ a) : acute l r ≠ acute a b := by
  intro eq
  have same := congrArg (fun xs : Pattern => xs.idxOf .udatta) eq
  change (acute l r).idxOf .udatta = (acute a b).idxOf .udatta at same
  rw [(one_peak l r).2.1, (one_peak a b).2.1] at same
  exact h same

def isVowel (c : Char) : Bool := "aAiIuUfFxXeEoO".toList.contains c

def nuclei (s : String) : Nat := (s.toList.filter isVowel).length

/-- The relevant jhal onsets in this ending inventory are bh and s.
An ending is represented after marker deletion, before external sandhi. -/
inductive Oblique where
  | aa | datSg | bhyaam | bhis | bhyas | su | naam
  deriving DecidableEq

def Oblique.jhal : Oblique → Bool
  | .bhyaam | .bhis | .bhyas | .su => true
  | _ => false

/-- 6.1.179–181, one-syllable consonant-initial plural endings of a
ṣaṭ numeral, tri (including tisṛ), or catur. The first argument distinguishes
ordinary speech from Vedic use. The upottama condition requires at least
three vowels in the word (Kāśikā 6.1.180, ṣaḍbhiḥ). -/
def numeral (bhaashaa : Bool) (stem : String) (e : Oblique) : List Pattern :=
  let n := nuclei stem
  let byEnding := acute n 0
  if e.jhal && n ≥ 2 then
    let penult := acute (n - 1) 1
    if bhaashaa then [penult, byEnding] else [penult]
  else [byEnding]

-- coverage: 6.1.181 | optional_penult | Ordinary speech adds the final reading for qualifying numeral forms with a single-vowel jhal ending.
theorem optional_penult (s : String) (e : Oblique) (hj : e.jhal = true)
    (hn : nuclei s ≥ 2) :
    numeral true s e = [acute (nuclei s - 1) 1, acute (nuclei s) 0] ∧
    numeral false s e = [acute (nuclei s - 1) 1] ∧
    acute (nuclei s - 1) 1 ≠ acute (nuclei s) 0 := by
  refine ⟨?_, ?_, different_sites (by omega)⟩ <;> simp [numeral, hj, hn]

example : numeral true "paYca" .bhis = [[.low,.udatta,.low], [.low,.low,.udatta]] ∧
    numeral true "zaw" .bhis = [[.low,.udatta]] ∧
    numeral true "saptA" .naam = [[.low,.low,.udatta]] := by decide

/-- Selected bases of 6.1.182–184. For añc the nasal must actually
survive. For the residual class supply the stem before nominative singular
su, excluding a final ā that appears only after loss of n. This models
the case-ending target, omitting compound analysis and non-case suffixes.
See also Vasu at https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.182/ . -/
inductive Base where
  | go | shvan | raaj | anc (nasal : Bool) | krunc | krt | div | nr
  | other (beforeSu : String)

/-- Effect on a single ending vowel proposed by earlier rules.
Prohibiting udātta cannot by itself introduce an accent. -/
def oblique (b : Base) (e : Oblique) (proposal : Tone) : List Tone :=
  if proposal != .udatta then [proposal] else
  match b with
  | .go | .shvan | .raaj | .anc true | .krunc | .krt => [.low]
  | .div => if e.jhal then [.low] else [proposal]
  | .nr => if e.jhal then [.low, proposal] else [proposal]
  | .other pre =>
    match pre.toList.getLast? with
    | some 'a' | some 'A' => [.low]
    | _ => [proposal]
  | _ => [proposal]

-- coverage: 6.1.182 | selected_blockers | Suppress an earlier oblique ending accent on selected simple bases, with the nasal-retention contrast for añc.
theorem selected_blockers (e : Oblique) :
    oblique .go e .udatta = [.low] ∧ oblique .shvan e .udatta = [.low] ∧
    oblique .raaj e .udatta = [.low] ∧ oblique .krunc e .udatta = [.low] ∧
    oblique .krt e .udatta = [.low] ∧ oblique (.anc true) e .udatta = [.low] ∧
    oblique (.anc false) e .udatta = [.udatta] ∧
    oblique (.other "ta") .bhyas .udatta = [.low] ∧
    oblique (.other "ka") .bhyas .udatta = [.low] ∧
    oblique (.other "ya") .bhyas .udatta = [.low] := by
  repeat' first | constructor | rfl

-- coverage: 6.1.183 | div_blocks_iff | The div prohibition on a proposed case-ending accent holds precisely with jhal onsets in the inventory.
theorem div_blocks_iff (e : Oblique) :
    oblique .div e .udatta = [.low] ↔ e.jhal = true := by
  cases e <;> decide

-- coverage: 6.1.184 | nr_optional | With nṛ, only a proposed acute on a jhal-initial ending can produce two alternatives.
theorem nr_optional (e : Oblique) (t : Tone) :
    (oblique .nr e t = [.low, .udatta] ↔ e.jhal = true ∧ t = .udatta) ∧
    t ∈ oblique .nr e t := by
  cases e <;> cases t <;> decide

/-! ## Nominal initial accent

The strong endings for masculine pathin and mathin are the first five
under 1.1.43, see https://sanskritdictionary.com/panini/1-1-43 .
The visible/elided distinction follows the separate Kāśikā comments on
6.1.191, 198 and 199. This stage precedes 8.1.19.
-/

inductive Number where
  | sg | du | pl
  deriving DecidableEq

inductive CaseRow where
  | nom | acc | oblique
  deriving DecidableEq

inductive Next where
  | sup (row : CaseRow) (num : Number) (visible : Bool)
  | address (num : Number) (visible : Bool)
  | degree

inductive Noun where
  | sarva (akac : Bool) | pathin | mathin | other

def strong (c : CaseRow) (n : Number) : Bool :=
  c == .nom || (c == .acc && n != .pl)

def nominal (s : Noun) (next : Next) (prior : Pattern) : Pattern :=
  let first := if prior.isEmpty then [] else acute 0 (prior.length - 1)
  match next with
  | .address .. => first
  | .degree => prior
  | .sup c n seen =>
    match s with
    | .sarva false => first
    | .pathin | .mathin => if seen && strong c n then first else prior
    | _ => prior

-- coverage: 6.1.191 | sarva_scope | Initial accent survives sup elision on plain sarva, excluding akac and comparative or superlative derivation.
theorem sarva_scope (c : CaseRow) (n : Number) (v : Bool) (x : Tone) (xs : Pattern) :
    nominal (.sarva false) (.sup c n v) (x :: xs) = .udatta :: lows xs.length ∧
    nominal (.sarva true) (.sup c n v) (x :: xs) = x :: xs ∧
    nominal (.sarva false) .degree (x :: xs) = x :: xs := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 6.1.198 | vocative_resets | A nonempty vocative resets all prior word accents to a single initial peak even with an elided ending.
theorem vocative_resets (s : Noun) (n : Number) (v : Bool) (x : Tone) (xs : Pattern) :
    nominal s (.address n v) (x :: xs) = .udatta :: lows xs.length := rfl

-- coverage: 6.1.199 | pathin_mathin | For both masculine nouns only overt nominatives and overt nonplural accusatives override an earlier noninitial accent.
theorem pathin_mathin (c : CaseRow) (n : Number) (v : Bool) (xs : Pattern) :
    let test := fun s => nominal s (.sup c n v) (.low :: xs)
    test .pathin = test .mathin ∧
    (test .pathin = .udatta :: lows xs.length ↔
      v = true ∧ (c = .nom ∨ (c = .acc ∧ n ≠ .pl))) := by
  cases c <;> cases n <;> cases v <;> simp [nominal, strong, acute, lows]

example : nominal .pathin (.sup .nom .pl true) (acute 2 0) = [.udatta,.low,.low] ∧
    nominal .pathin (.sup .acc .pl true) (acute 1 0) = [.low,.udatta] ∧
    nominal .mathin (.sup .nom .sg false) (acute 1 0) = [.low,.udatta] := by decide

/-! ## Realized affixes

The nominal and verbal suffixes here are a small, fixed inventory.
The stem has k+1 vowels, counted after relevant deletions. For thaL the
iṭ augment counts with the affix. In particular the preceding peak can
still fall on the last stem vowel. Elision tests concern yaÑ and kan.
-/

inductive Affix where
  | yat | nyat | nvul | vidhal | bhaktal | namul | thal (itAug : Bool)
  | yan | vun | kan | tavai
  deriving DecidableEq

/-- Citation with markers, followed by the portion contributing vowels. -/
def Affix.pair : Affix → String × String
  | .yat => ("yat", "ya")
  | .nyat => ("Ryat", "ya")
  | .nvul => ("Rvul", "aka")
  | .vidhal => ("viDal", "viDa")
  | .bhaktal => ("Baktal", "Bakta")
  | .namul => ("Ramul", "am")
  | .thal withIt => ("Tal", if withIt then "iTa" else "Ta")
  | .yan => ("yaY", "ya")
  | .vun => ("vun", "aka")
  | .kan => ("kan", "ka")
  | .tavai => ("tavE", "tavE")

/-- For the finite inventory the last character of each marked citation
is the relevant it. The fallback is initial accent on the affix. -/
def byMarker (k n : Nat) (citation : String) : Pattern :=
  match citation.toList.getLast? with
  | some 't' => lows (k + 1) ++ .svarita :: lows (n - 1)
  | some 'l' => acute k n
  | some 'Y' | some 'n' => acute 0 (k + n)
  | _ => acute (k + 1) (n - 1)

/-- Return distinct alternatives. On a monosyllabic base, initial and
pre-affix positions coincide. An absent override is represented by []. -/
def derive (k : Nat) (a : Affix) (visible : Bool := true) : List Pattern :=
  let n := nuclei a.pair.2
  let defaultPitch := byMarker k n a.pair.1
  let withInitial := if k = 0 then [defaultPitch] else [acute 0 (k + n), defaultPitch]
  if !visible then [] else
  match a with
  | .namul => withInitial
  | .thal true => withInitial ++ [acute (k + 1) 1, acute (k + 2) 0]
  | .tavai => [.udatta :: (lows (k + 1) ++ [.udatta])]
  | _ => [defaultPitch]

-- coverage: 6.1.185 | tit_falling | The single vowel of overt yat or ṇyat gets svarita in place of an ordinary suffix acute.
theorem tit_falling (k : Nat) :
    derive k .yat = [lows (k + 1) ++ [.svarita]] ∧
    derive k .nyat = derive k .yat ∧
    derive k .yat ≠ [acute (k + 1) 0] := by
  refine ⟨rfl, rfl, ?_⟩
  change [lows (k + 1) ++ [.svarita]] ≠ [lows (k + 1) ++ [.udatta]]
  simp

-- coverage: 6.1.193 | lit_preceding | For ṇvul, vidhal, bhaktal and unaugmented thal, the acute stays on the final stem vowel regardless of affix length.
theorem lit_preceding (k : Nat) :
    derive k .nvul = [acute k 2] ∧ derive k .vidhal = [acute k 2] ∧
    derive k .bhaktal = [acute k 2] ∧ derive k (.thal false) = [acute k 1] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 6.1.194 | namul_alternants | Initial and l-it placements differ only on a polysyllabic stem before ṇamul.
theorem namul_alternants (m : Nat) :
    derive 0 .namul = [acute 0 1] ∧
    derive (m + 1) .namul = [acute 0 (m + 2), acute (m + 1) 1] ∧
    acute 0 (m + 2) ≠ acute (m + 1) 1 :=
  ⟨rfl, rfl, different_sites (by omega)⟩

-- coverage: 6.1.196 | thal_four | After two or more stem vowels, thal with iṭ gives four distinct placements and thal alone gives one.
theorem thal_four (m : Nat) :
    derive (m + 1) (.thal true) =
      [acute 0 (m + 3), acute (m + 1) 2, acute (m + 2) 1, acute (m + 3) 0] ∧
    (derive (m + 1) (.thal true)).Nodup ∧
    derive (m + 1) (.thal false) = [acute (m + 1) 1] := by
  refine ⟨rfl, ?_, rfl⟩
  change [acute 0 (m + 3), acute (m + 1) 2, acute (m + 2) 1, acute (m + 3) 0].Nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_or, not_false_eq_true, and_true]
  repeat' first | constructor | apply different_sites <;> omega

-- coverage: 6.1.197 | nasal_markers | Overt yañ, vun and kan give a single initial peak, with no such transfer from elided yañ or kan.
theorem nasal_markers (k : Nat) :
    derive k .yan = [acute 0 (k + 1)] ∧ derive k .vun = [acute 0 (k + 2)] ∧
    derive k .kan = [acute 0 (k + 1)] ∧
    derive k .yan false = [] ∧ derive k .kan false = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 6.1.200 | tavai_simultaneous | A nonempty stem with tavai gives exactly one reading with both the initial and final vowel high.
theorem tavai_simultaneous (k : Nat) :
    derive k .tavai = [.udatta :: (lows (k + 1) ++ [.udatta])] ∧
    (derive k .tavai).map (fun p => p.count .udatta) = [2] := by
  have form : derive k .tavai = [.udatta :: (lows (k + 1) ++ [.udatta])] := rfl
  refine ⟨form, ?_⟩
  rw [form]
  simp [lows, List.count_replicate]

/-- Count independent marks in a single reading, including svarita. -/
def marks (p : Pattern) : Nat := p.count .udatta + p.count .svarita

theorem acute_marks (l r : Nat) : marks (acute l r) = 1 := by
  simp [marks, acute, lows, List.count_replicate]

theorem marker_marks (k n : Nat) (c : String) : marks (byMarker k n c) = 1 := by
  unfold byMarker
  split <;> simp [marks, acute, lows, List.count_replicate]

/-- In this inventory, even an optional choice always has a single
independent mark per reading, with the one simultaneous-accent exception. -/
theorem derived_marks (k : Nat) (a : Affix) :
    ∀ p ∈ derive k a, marks p = if a = .tavai then 2 else 1 := by
  cases a
  case thal i =>
    cases i <;> by_cases hk : k = 0 <;> simp [derive, hk, acute_marks, marker_marks]
  case namul =>
    by_cases hk : k = 0 <;> simp [derive, hk, acute_marks, marker_marks]
  case tavai => simp [derive, marks, lows, List.count_replicate]
  all_goals simp [derive, marker_marks]

/-- Lulavitha and kartavai show the distinction between alternative and
simultaneous peaks. -/
example : derive (nuclei "lulav" - 1) (.thal true) =
      [[.udatta,.low,.low,.low], [.low,.udatta,.low,.low],
       [.low,.low,.udatta,.low], [.low,.low,.low,.udatta]] ∧
    derive (nuclei "kar" - 1) .tavai = [[.udatta,.low,.udatta]] := by decide

/-! ## Verbal environments

The lead is the immediate grammatical predecessor of the ending. Use its
upadeśa body after marker removal, before later lengthening or consonant
loss. The special citation "tAsi" denotes the future formative. Where a
root is the predecessor, its identity survives reduplication. Its actual
vowel count is supplied by the stem pattern. The seven lexical abhyastas
follow the Kāśikā on 6.1.6, https://sanskritdictionary.com/panini/6-1-6 .
The evidence for 6.1.190 includes a suffix with no surviving vowel.
-/

structure Lead where
  body : String
  lowIt : Bool := false
  ngIt : Bool := false
  doubled : Bool := false

structure Ending where
  sound : String
  fromL : Bool := true
  sarva : Bool := true
  itAug : Bool := false
  ngIt : Bool := false
  pit : Bool := false

def Ending.core (e : Ending) : Bool := e.fromL && e.sarva

def Ending.vowelAnit (e : Ending) : Bool :=
  !e.itAug && e.sound.toList.head?.any isVowel

def Lead.abhyasta (s : Lead) : Bool :=
  s.doubled || ["jakz", "jAgf", "daridrA", "cakAs", "SAs", "dIDI", "vevI"].contains s.body

def lower (s : Lead) (e : Ending) (old : Pattern) : Pattern :=
  let trigger := s.body == "tAsi" || s.lowIt || s.ngIt ||
    s.body.toList.getLast? == some 'a'
  let excepted := s.ngIt && (s.body == "hnu" || s.body == "i")
  if e.core && trigger && !excepted then lows old.length else old

theorem lower_length (s : Lead) (e : Ending) (p : Pattern) :
    (lower s e p).length = p.length := by
  simp only [lower]
  split <;> simp [lows]

-- coverage: 6.1.186 | lowering_environments | Four triggering contexts lower the whole l-sārvadhātuka ending with exclusions for hnuṅ, iṅ and nonqualifying endings.
theorem lowering_environments (p : Pattern) :
    lower {body := "tAsi"} {sound := "rO"} p = lows p.length ∧
    lower {body := "As", lowIt := true} {sound := "te"} p = lows p.length ∧
    lower {body := "SI", ngIt := true} {sound := "te"} p = lows p.length ∧
    lower {body := "a"} {sound := "vas"} p = lows p.length ∧
    lower {body := "hnu", ngIt := true} {sound := "te"} p = p ∧
    lower {body := "i", ngIt := true} {sound := "te"} p = p ∧
    lower {body := "han"} {sound := "tas"} p = p ∧
    lower {body := "a"} {sound := "mAna", fromL := false} p = p ∧
    lower {body := "SI", ngIt := true} {sound := "e", sarva := false} p = p := by
  repeat' first | constructor | rfl

/-- Only the unaugmented-by-aṭ siC aorist with tām (mā hi kārṣṭām,
mā hi lāviṣṭām). The default peak lies on iṭ if present, else on tām. -/
def sicTaam (k : Nat) (itAug : Bool) : List Pattern :=
  let extra := if itAug then 1 else 0
  [acute 0 (k + 1 + extra), acute (k + 1) extra]

-- coverage: 6.1.187 | sic_option | For sic with tām and no initial aṭ, initial accent alternates with the ending or with inserted iṭ.
theorem sic_option (k : Nat) (i : Bool) :
    sicTaam k false = [acute 0 (k + 1), acute (k + 1) 0] ∧
    sicTaam k true = [acute 0 (k + 2), acute (k + 1) 1] ∧
    (sicTaam k i).Nodup := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [sicTaam, List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, not_false_eq_true, and_true]
  apply different_sites
  omega

/-- First lower the ending where 6.1.186 applies. Then resolve the
initial-accent rules, giving 6.1.192 priority on the specified p-it forms.
The ordinary reading is the supplied stem and ending with any lowering.
Here 6.1.188 uses the Kāśikā's additional ṅit restriction. -/
def verbal (s : Lead) (e : Ending) (stem old : Pattern) : List Pattern :=
  let ending := lower s e old
  let keep := stem ++ ending
  let k := stem.length - 1
  let initial := acute 0 (k + ending.length)
  let special := ["BI", "hrI", "Bf", "hu", "mad", "jan", "Dan", "daridrA", "jAgf"]
  if !e.core || stem.isEmpty then [keep]
  else if s.abhyasta && e.pit && special.contains s.body then [acute k ending.length]
  else if s.abhyasta && (e.vowelAnit || !ending.contains .udatta) then [initial]
  else if e.vowelAnit && e.ngIt && ["svap", "Svas", "an", "hiMs"].contains s.body then
    [initial, keep]
  else [keep]

/-- Overrides can move a peak or add a reading without changing the
number of vowel positions, even when an ending loses its last vowel. -/
theorem verbal_lengths (s : Lead) (e : Ending) (stem old : Pattern) :
    ∀ p ∈ verbal s e stem old, p.length = stem.length + old.length := by
  cases stem <;> simp only [verbal, List.isEmpty_nil, List.isEmpty_cons,
    Bool.or_true, Bool.or_false, if_true]
  all_goals repeat' split
  all_goals simp [acute, lows, lower_length] <;> omega

def anti : Ending := {sound := "anti", ngIt := true}
def ati : Ending := {sound := "ati", ngIt := true}
def ti : Ending := {sound := "ti", pit := true}

-- coverage: 6.1.188 | svapadi_options | Svap, śvas and hiṃs before anti allow both initial and inherited suffix accent, with seṭ and consonant controls.
theorem svapadi_options :
    let two : List Pattern := [[.udatta,.low,.low], [.low,.udatta,.low]]
    verbal {body := "svap"} anti [.low] (acute 0 1) = two ∧
    verbal {body := "Svas"} anti [.low] (acute 0 1) = two ∧
    verbal {body := "hiMs"} anti [.low] (acute 0 1) = two ∧
    verbal {body := "svap"} {sound := "itas", ngIt := true, itAug := true}
      [.low] (acute 1 0) = [[.low,.low,.udatta]] ∧
    verbal {body := "hiMs"} {sound := "yAt", ngIt := true}
      [.low] [.udatta] = [[.low,.udatta]] ∧
    verbal {body := "svap"} {sound := "Ani", pit := true}
      [.udatta] (lows 2) = [[.udatta,.low,.low]] := by decide

-- coverage: 6.1.189 | abhyasta_ati | Before ati, reduplicated dā and lexical jakṣ necessarily replace the inherited pattern by an initial acute.
theorem abhyasta_ati (x : Tone) (xs old : Pattern) :
    verbal {body := "dA", doubled := true} ati (x :: xs) old =
      [acute 0 (xs.length + old.length)] ∧
    verbal {body := "jakz"} ati (x :: xs) old =
      [acute 0 (xs.length + old.length)] := ⟨rfl, rfl⟩

example : verbal {body := "jakz"} {sound := "itas", ngIt := true, itAug := true}
    [.low] (acute 1 0) = [[.low,.low,.udatta]] ∧
    verbal {body := "dA", doubled := true} {sound := "yAt"}
      [.low] [.udatta] = [[.low,.udatta]] := by decide

-- coverage: 6.1.190 | abhyasta_no_acute | Initial acute applies with low ti, with vowel loss, and when a previous lowering removes the suffix acute.
theorem abhyasta_no_acute (x : Tone) (xs : Pattern) :
    verbal {body := "dA", doubled := true} ti (x :: xs) [.low] =
      [acute 0 (xs.length + 1)] ∧
    verbal {body := "DA", doubled := true} {sound := "t", pit := true} (x :: xs) [] =
      [acute 0 xs.length] ∧
    verbal {body := "mA", doubled := true, ngIt := true} {sound := "te"}
      (x :: xs) [.udatta] = [acute 0 (xs.length + 1)] := ⟨rfl, rfl, rfl⟩

-- coverage: 6.1.192 | pit_priority | The final stem vowel wins over the initial on selected p-it forms, with dā and a non-p-it daridrā as contrasts.
theorem pit_priority (x : Tone) (xs : Pattern) :
    verbal {body := "BI", doubled := true} ti (x :: xs) [.low] = [acute xs.length 1] ∧
    verbal {body := "hu", doubled := true} ti (x :: xs) [.low] = [acute xs.length 1] ∧
    verbal {body := "daridrA"} ti (x :: xs) [.low] = [acute xs.length 1] ∧
    verbal {body := "daridrA"} ati (x :: xs) (acute 0 1) = [acute 0 (xs.length + 2)] ∧
    verbal {body := "dA", doubled := true} ti (x :: xs) [.low] = [acute 0 (xs.length + 1)] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example : verbal {body := "hu", doubled := true} ti (lows 2) [.low] =
      [[.low,.udatta,.low]] ∧
    verbal {body := "dA", doubled := true} ti (lows 2) [.low] =
      [[.udatta,.low,.low]] := by decide

/-- Before yak + te, k+1 vowels survive in the base. The test is on the
effective citation. The default leaves ya accented and lowers te after ya. -/
def yakTe (citation : String) (kartari : Bool) (k : Nat) : List Pattern :=
  let ordinary := acute (k + 1) 0 ++ lower {body := "ya"} {sound := "te"} [.udatta]
  if kartari && citation.toList.getLast?.any isVowel then
    [acute 0 (k + 2), ordinary]
  else [ordinary]

-- coverage: 6.1.195 | yak_condition | In yak plus te, the optional initial accent requires agent use and a vowel-final effective citation.
theorem yak_condition (c : String) (agent : Bool) (k : Nat) :
    ((yakTe c agent k).length = 2 ↔
      agent = true ∧ c.toList.getLast?.any isVowel = true) ∧
    yakTe "lU" true 0 = [[.udatta,.low,.low], [.low,.udatta,.low]] ∧
    yakTe "lU" false 0 = [[.low,.udatta,.low]] := by
  refine ⟨?_, rfl, rfl⟩
  unfold yakTe
  split <;> simp_all

/-- For jan, khan and san the selected 6.4.43 substitution counts at
the citation stage. See https://ashtadhyayi.com/sutraani/6/1/195 . -/
def yakCitation (c : String) (aaSelected : Bool) : String :=
  if aaSelected then
    match c with
    | "jan" => "jA"
    | "Kan" => "KA"
    | "san" => "sA"
    | _ => c
  else c

theorem yak_substitution :
    yakTe (yakCitation "jan" true) true 0 = [acute 0 2, acute 1 1] ∧
    yakTe (yakCitation "Kan" true) true 0 = [acute 0 2, acute 1 1] ∧
    yakTe (yakCitation "san" true) true 0 = [acute 0 2, acute 1 1] ∧
    yakTe (yakCitation "jan" false) true 0 = [acute 1 1] ∧
    yakTe (yakCitation "jan" true) false 0 = [acute 1 1] := by decide

end Panini.Batch.B132
