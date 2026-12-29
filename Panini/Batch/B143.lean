import Std

/-!
# End accent in analysed compounds, Aṣṭādhyāyī 6.2.178–197

Source text, rows 2841–2860 of the pinned data
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt

The readings and contrasts below follow the Kāśikā and S. C. Vasu as
reproduced at VedicReader. In particular we distinguish antar as a first
member (179) from anta as a second member (180), and carry vibhāṣā from
196 into 197, with a change of compound class.

The input consists of two already analysed members in SLP1 before
cross-boundary sandhi, with the compound class and a disambiguating reading.
The output is a list of possible **one-based vowel indices** in that
representation. An incoming index represents the accent supplied by the
rest of the grammar. Leaving that index alone makes no assertion that some
other rule cannot change it. No surface sandhi, svarita, word formation,
identification of senses or determination of compound class is attempted.
Only the indicated lexical readings and gaṇa samples are in scope.
-/

namespace Panini.Batch.B143

inductive First where
  | pra | nir | ni | vi | pari | abhi | apa | adhi | anu | ati | prati | upa | su | ud
  | antar | dvi | tri | catur | ku | kalyana
  deriving DecidableEq, Repr

def First.form : First → String
  | .pra => "pra" | .nir => "nir" | .ni => "ni" | .vi => "vi"
  | .pari => "pari" | .abhi => "aBi" | .apa => "apa" | .adhi => "aDi"
  | .anu => "anu" | .ati => "ati" | .prati => "prati" | .upa => "upa"
  | .su => "su" | .ud => "ud" | .antar => "antar" | .dvi => "dvi"
  | .tri => "tri" | .catur => "catur" | .ku => "ku" | .kalyana => "kalyARa"

def First.upasarga : First → Bool
  | .antar | .dvi | .tri | .catur | .ku | .kalyana => false
  | _ => true

inductive Kind where
  | tat | bahu | avy
  deriving DecidableEq, Repr

/-- For the corresponding prefixes, read a designation, something on top,
an accusative dependent in the paraphrase, a repeated mention, an implicit
verb of crossing, something put away, or censure in the sentence. -/
inductive Sense where
  | ordinary | designation | onTop | object | recalled | crossed | hidden | censure
  deriving DecidableEq, Repr

/-- A single SLP1 character also represents each diphthong. -/
def vowels (w : String) : Nat :=
  (w.toList.filter fun c => "aAiIuUfFxXeEoO".toList.contains c).length

inductive Choice where
  | retain | finalOnly | optional
  deriving DecidableEq, Repr

def grant (b : Bool) : Choice := if b then .finalOnly else .retain

def Choice.indices (c : Choice) (old last : Nat) : List Nat :=
  match c with
  | .retain => [old]
  | .finalOnly => [last]
  | .optional => [old, last]

/-!
6.2.182–187. The bank terms stand for things naturally occurring on
both sides. The two body words contrast with names for parts of a house.
For nirudakādi we take the illustrated nir and pari subgroups. The
plough terms include synonyms rather than just the literal sīra.
https://vedicreader.com/v/s/6.2.182
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.2.183.htm
https://vedicreader.com/v/s/6.2.184
https://vedicreader.com/v/s/6.2.185
https://vedicreader.com/v/s/6.2.186
https://jyotisha.vedicreader.com/v/s/6.2.187
-/

def banks := ["kUla", "tIra"]
def namedParts := ["kozWa", "gfha", "dvAra", "pIWa", "hasta", "pada"]
def anatomical := ["hasta", "pada"]
def nirudakaGroup (p : First) (w : String) : Bool :=
  match p with
  | .nir => ["udaka", "makzika", "maSaka", "ajina"].contains w
  | .pari => ["hasta", "pAda", "keSa", "karza"].contains w
  | _ => false

def ploughs := ["sIra", "hala", "lANgala"]
def apaWords := ["sPiga", "pUta", "vIRA", "aYjas", "aDvan", "kukzi", "nAman"]

/-!
6.2.188–195. We use the prādi tatpuruṣa readings where relevant.
For ati the model takes the overlap of the sūtra's non-kṛt or pada
condition with the commentary's elided-verb condition. It leaves out the
further extension to kāraka with an elided verb. For ni the contrast is
sampled on mūla, akṣa, tṛṇa versus vāc, daṇḍa. For upa the exclusion list
uses the Kāśikā spellings on the cited page, without resolving variants.
https://vedicreader.com/v/s/6.2.188
https://jyotisha.vedicreader.com/v/s/6.2.189
https://vedicreader.com/v/s/6.2.190
https://vedicreader.com/v/s/6.2.191
https://vedicreader.com/v/s/6.2.192
https://vedicreader.com/v/s/6.2.193
https://vedicreader.com/v/s/6.2.194
https://vedicreader.com/v/s/6.2.195
-/

def amsuGroup :=
  ["aMSu", "jana", "rAjan", "uzwra", "Kewaka", "ajira", "ArdrA",
   "SravaRa", "kfttikA", "arDa", "pura"]

def gauraGroup :=
  ["gOra", "tEza", "tEwa", "lawa", "lowa", "jihvA", "kfzRA", "kanyA",
   "guqa", "kalpa", "pAda"]

def upaEligible (w : String) : Bool :=
  (vowels w == 2 || w == "ajina") && !gauraGroup.contains w

/-- Prefix-specific instructions after dealing with vana and anta.
The nirudakādi entries apply as a separate class, independently of a
designation. Only apa inherits the extra list after the two mukha rules. -/
def special (p : First) (w : String) (k : Kind) (s : Sense) : Choice :=
  if nirudakaGroup p w then .finalOnly else
  match p with
  | .pari => grant (banks.contains w || w == "maRqala")
  | .pra => grant (s == .designation && namedParts.contains w && !anatomical.contains w)
  | .abhi => grant (w == "muKa")
  | .apa => grant (w == "muKa" || apaWords.contains w || ploughs.contains w)
  | .adhi => grant (s == .onTop && ["danta", "karRa", "keSa"].contains w)
  | .anu => grant (s == .object || w == "kanIyas" || (w == "puruza" && s == .recalled))
  | .ati => grant (s == .crossed && (["aNkuSa", "kaSa"].contains w || w == "pada"))
  | .ni => grant (s != .hidden && ["mUla", "akza", "tfRa", "vAc", "daRqa"].contains w)
  | .prati => grant (k == .tat && amsuGroup.contains w)
  | .upa => grant (k == .tat && upaEligible w)
  | .su => grant (k == .tat && s == .censure)
  | .ud => if k == .tat && w == "pucCa" then .optional else .retain
  | .dvi | .tri =>
      if k == .bahu && ["pAd", "dat", "mUrDan"].contains w then .optional else .retain
  | _ => .retain

/-- The prohibition for ni and vi is confined to the second member anta. -/
def select (p : First) (w : String) (k : Kind) (s : Sense) : Choice :=
  if w == "vana" then grant (p.upasarga || p == .antar)
  else if w == "anta" then grant (p.upasarga && p != .ni && p != .vi)
  else special p w k s

def accents (p : First) (w : String) (k : Kind) (s : Sense := .ordinary)
    (old : Nat := 1) : List Nat :=
  (select p w k s).indices old (vowels p.form + vowels w)

theorem grant_iff (b : Bool) : grant b = .finalOnly ↔ b = true := by
  cases b <;> decide

/-- If the incoming udātta is on the first member and the second has a
vowel, every path either preserves it or moves it strictly into the second. -/
theorem accent_range (p : First) (w : String) (k : Kind) (s : Sense)
    (old n : Nat) (h₁ : 0 < old) (h₂ : old ≤ vowels p.form) (h₃ : 0 < vowels w)
    (hn : n ∈ accents p w k s old) :
    0 < n ∧ n ≤ vowels p.form + vowels w ∧ (n = old ∨ vowels p.form < n) := by
  have poss : n = old ∨ n = vowels p.form + vowels w := by
    unfold accents at hn
    cases hc : select p w k s <;> simp [hc, Choice.indices] at hn
    · exact Or.inl hn
    · exact Or.inr hn
    · exact hn
  rcases poss with h | h
  · subst n
    exact ⟨h₁, Nat.le_trans h₂ (Nat.le_add_right _ _), Or.inl rfl⟩
  · subst n
    have lt : vowels p.form < vowels p.form + vowels w := Nat.lt_add_of_pos_right h₃
    exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) lt, Nat.le_refl _, Or.inr lt⟩

/-- The two optional branches cannot coincide when the prior accent is
on the first member and the second contributes a vowel. -/
theorem optional_distinct (p : First) (w : String) (k : Kind) (s : Sense)
    (old : Nat) (h : old ≤ vowels p.form) (hw : 0 < vowels w)
    (hc : select p w k s = .optional) :
    (accents p w k s old).Nodup ∧ (accents p w k s old).length = 2 := by
  simp [accents, hc, Choice.indices]
  omega

/-!
The first four rules and the distinct uses of anta and antar
https://vedicreader.com/v/s/6.2.178
https://vedicreader.com/v/s/6.2.179
https://vedicreader.com/v/s/6.2.180
https://vedicreader.com/v/s/6.2.181
-/

-- coverage: 6.2.178 | vanaCompound | All three represented compound types with a sampled preverb before vana
theorem vanaCompound (p : First) (k : Kind) (s : Sense) (old : Nat)
    (hp : p.upasarga = true) :
    accents p "vana" k s old = [vowels p.form + 2] := by
  have hv : vowels "vana" = 2 := by decide
  simp [accents, select, hp, grant, Choice.indices, hv]

-- coverage: 6.2.179 | antarVana | Non-preverb antar extends the vana rule independently of compound type
theorem antarVana (k : Kind) (old : Nat) :
    First.antar.upasarga = false ∧ accents .antar "vana" k .ordinary old = [4] ∧
    accents .antar "anta" k .ordinary old = [old] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 6.2.180 | antaAfter | The final of anta after a represented preverb other than ni or vi
theorem antaAfter (p : First) (k : Kind) (old : Nat) (hp : p.upasarga = true)
    (hn : p ≠ .ni) (hv : p ≠ .vi) :
    accents p "anta" k .ordinary old = [vowels p.form + 2] := by
  have ha : vowels "anta" = 2 := by decide
  simp [accents, select, hp, hn, hv, grant, Choice.indices, ha]

-- coverage: 6.2.181 | niViBlock | The two exclusions preserve an arbitrary prior accent on anta but leave vana active
theorem niViBlock (k : Kind) (old : Nat) :
    accents .ni "anta" k .ordinary old = [old] ∧
    accents .vi "anta" k .ordinary old = [old] ∧
    accents .ni "vana" k .ordinary old = [3] ∧
    accents .vi "vana" k .ordinary old = [3] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 6.2.182 | pariBanks | The two bank words and maṇḍala with pari include the avyayībhāva
theorem pariBanks (k : Kind) :
    accents .pari "kUla" k = [4] ∧ accents .pari "tIra" k = [4] ∧
    accents .pari "maRqala" k = [5] ∧ accents .pari "gfha" k = [1] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 6.2.183 | praNames | Test both the designation and the non-body condition in prādi compounds
theorem praNames :
    accents .pra "kozWa" .tat .designation = [3] ∧
    accents .pra "dvAra" .tat .designation = [3] ∧
    accents .pra "hasta" .tat .designation = [1] ∧
    accents .pra "pada" .tat .designation = [1] ∧
    accents .pra "pIWa" .tat .ordinary = [1] := by decide

-- coverage: 6.2.184 | nirudakaPairs | Prefix-sensitive nirudakādi subset including pari with a body word
theorem nirudakaPairs :
    accents .nir "udaka" .tat = [4] ∧ accents .nir "maSaka" .bahu = [4] ∧
    accents .pari "hasta" .tat = [4] ∧ accents .nir "hasta" .tat = [1] ∧
    accents .pari "udaka" .tat = [1] := by decide

-- coverage: 6.2.185 | abhiMukha | Abhi with mukha in prādi and bahuvrīhi without a permanent-body condition
theorem abhiMukha :
    accents .abhi "muKa" .tat = [4] ∧ accents .abhi "muKa" .bahu = [4] ∧
    accents .abhi "vIRA" .tat = [1] := by decide

-- coverage: 6.2.186 | apaMukha | Apa with mukha also displaces the prior accent in an avyayībhāva
theorem apaMukha (old : Nat) :
    accents .apa "muKa" .avy .ordinary old = [4] ∧
    accents .apa "muKa" .tat .ordinary old = [4] := by exact ⟨rfl, rfl⟩

-- coverage: 6.2.187 | apaExtension | Additional words and plough synonyms after apa alone
theorem apaExtension :
    accents .apa "vIRA" .tat = [4] ∧ accents .apa "nAman" .tat = [4] ∧
    accents .apa "sIra" .tat = [4] ∧ accents .apa "hala" .tat = [4] ∧
    accents .apa "lANgala" .tat = [5] ∧ accents .abhi "lANgala" .tat = [1] := by decide

-- coverage: 6.2.188 | adhiPosition | Adhi with an explicitly superposed tooth or ear and the non-spatial control
theorem adhiPosition :
    accents .adhi "danta" .tat .onTop = [4] ∧
    accents .adhi "karRa" .tat .onTop = [4] ∧
    accents .adhi "danta" .tat .ordinary = [1] ∧
    accents .adhi "karaRa" .tat .ordinary = [1] := by decide

-- coverage: 6.2.189 | anuDependency | Dependent versus principal jyeṣṭha and the special principal kanīyas
theorem anuDependency :
    accents .anu "jyezWa" .tat .object = [4] ∧
    accents .anu "jyezWa" .tat .ordinary = [1] ∧
    accents .anu "kanIyas" .tat .ordinary = [5] := by decide

-- coverage: 6.2.190 | anuReference | Puruṣa as a principal second member with and without renewed mention
theorem anuReference :
    accents .anu "puruza" .tat .recalled = [5] ∧
    accents .anu "puruza" .tat .ordinary = [1] ∧
    accents .anu "jyezWa" .tat .recalled = [1] := by decide

-- coverage: 6.2.191 | atiCrossing | Elided crossing verb with sampled non-kṛt words and pada contrasted with ordinary uses
theorem atiCrossing :
    accents .ati "aNkuSa" .tat .crossed = [5] ∧
    accents .ati "kaSa" .tat .crossed = [4] ∧
    accents .ati "pada" .tat .crossed = [4] ∧
    accents .ati "kAraka" .tat .ordinary = [1] ∧
    accents .ati "gArgya" .tat .ordinary = [1] := by decide

-- coverage: 6.2.192 | niConcealment | The non-nidhāna reading in the sampled ni compounds
theorem niConcealment :
    accents .ni "mUla" .tat = [3] ∧ accents .ni "tfRa" .bahu = [3] ∧
    accents .ni "mUla" .tat .hidden = [1] ∧
    accents .ni "vAc" .bahu .hidden = [1] ∧
    accents .ni "daRqa" .bahu .hidden = [1] := by decide

-- coverage: 6.2.193 | pratiTat | The same prati and aṃśu in a tatpuruṣa and a bahuvrīhi plus list controls
theorem pratiTat :
    accents .prati "aMSu" .tat = [4] ∧ accents .prati "aMSu" .bahu = [1] ∧
    accents .prati "jana" .tat = [4] ∧ accents .prati "rAjan" .tat = [4] ∧
    accents .prati "muKa" .tat = [1] := by decide

/-! Outside the earlier head-specific rules, all three instructions share
the same compound restriction. This also checks their interaction with the
dispatcher and the independent gaṇa and syllable tests. -/

theorem tatConditions (w : String) (k : Kind) (s : Sense)
    (hv : w ≠ "vana") (ha : w ≠ "anta") :
    (select .prati w k s = .finalOnly ↔ k = .tat ∧ w ∈ amsuGroup) ∧
    (select .upa w k s = .finalOnly ↔
      k = .tat ∧ (vowels w = 2 ∨ w = "ajina") ∧ w ∉ gauraGroup) ∧
    (select .su w k s = .finalOnly ↔ k = .tat ∧ s = .censure) := by
  simp [select, hv, ha, special, nirudakaGroup, upaEligible, grant_iff,
    List.contains_iff_mem, and_assoc]

-- coverage: 6.2.194 | upaCount | Count vowels before sandhi with ajina inclusion and sampled gaurādi exclusions
theorem upaCount :
    accents .upa "deva" .tat = [4] ∧ accents .upa "soma" .tat = [4] ∧
    accents .upa "soma" .bahu = [1] ∧ accents .upa "ajina" .tat = [5] ∧
    accents .upa "udaka" .tat = [1] ∧ vowels "gOra" = 2 ∧
    accents .upa "gOra" .tat = [1] ∧ accents .upa "tEza" .tat = [1] := by decide

-- coverage: 6.2.195 | suCensure | Sentence-level censure interacts with su and tatpuruṣa status
theorem suCensure :
    accents .su "pratyavasita" .tat .censure = [6] ∧
    accents .su "pratyavasita" .tat .ordinary = [1] ∧
    accents .su "pratyavasita" .bahu .censure = [1] ∧
    accents .ku "brAhmaRa" .tat .censure = [1] := by decide

/-!
The optional cases use an incoming first-syllable accent. We take the
utkrāntaḥ pucchāt analysis of utpuccha. For 197 the supplied stems
already reflect a-lopa in pād and replacement of danta by dat. Mūrdhan
is the form without a compound-final suffix.
https://vedicreader.com/v/s/6.2.196
https://vedicreader.com/v/s/6.2.197
-/

-- coverage: 6.2.196 | utpucchaChoice | Ud with puccha has two accent positions only in the tatpuruṣa analysis
theorem utpucchaChoice (k : Kind) :
    accents .ud "pucCa" k = if k = .tat then [1, 3] else [1] := by
  cases k <;> decide

-- coverage: 6.2.197 | numeralChoice | Two or three with pād, dat and mūrdhan in bahuvrīhi versus other analyses
theorem numeralChoice (p : First) (k : Kind) (hp : p = .dvi ∨ p = .tri) :
    accents p "pAd" k = (if k = .bahu then [1, 2] else [1]) ∧
    accents p "dat" k = (if k = .bahu then [1, 2] else [1]) ∧
    accents p "mUrDan" k = (if k = .bahu then [1, 3] else [1]) ∧
    accents p "hasta" k = [1] := by
  rcases hp with rfl | rfl <;> cases k <;> decide

theorem numeralControls :
    accents .kalyana "mUrDan" .bahu .ordinary 2 = [2] ∧
    accents .catur "pAd" .bahu = [1] ∧ accents .dvi "danta" .bahu = [1] := by decide

end Panini.Batch.B143
