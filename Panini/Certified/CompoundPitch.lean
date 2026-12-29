import Panini.RuleExact

/-!
# Primary pitches within a compound

Follow the [Puṣpā Kāśikā, 6.2](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/)
with the project's numbering. In particular see 1 on retaining a
udātta or independent svarita, 64 on the scope of initial udātta
and 92 on the switch to final udātta of the first member.

These are local proposals at an analyzed compound boundary. Its
two constituents may themselves be complex. Their unbounded vowel
sequences precede junction sandhi. Each vowel comes with its
lexical analysis and the prior pitch that applies on declining
the local option. The latter is the output of a separate analysis,
usually the compound-final accent. No particular pitch is presumed
in either input. The strings are normalized IAST lexical identifiers,
so e.g. rājan denotes the lexeme even when the surface compositional
stem is rāja-. Compound licensing and the admissibility of the given
morphological analyses are upstream.

The result gives one primary pitch per vowel in order, before
dependent pitch rules. Retention copies the actual lexical pitches,
including a svarita. A new udātta makes every other position low.
Options include the complete independent background reading.
The predicates describe the local contribution before displacement
by other rules unless a comparison is expressly included.
-/
namespace Panini.Certified.CompoundPitch

inductive Pitch where
  | low | high | svarita
  deriving DecidableEq

structure Beat where
  lexical : Pitch
  prior : Pitch

structure Member where
  key : String
  head : Beat
  tail : List Beat

def Member.all (m : Member) := m.head :: m.tail

inductive Construction where
  | accusative | instrumental | dative | genitive | locative
  | karmadharaya | bahuvrihi | other
  deriving DecidableEq

inductive Suffix where
  | kta | ktavatu | aka | an | nin | other (id : String) | none
  deriving DecidableEq

inductive Role where
  | object | agent | action | other
  deriving DecidableEq

inductive Intent where
  | disparagement | praise | neutral
  deriving DecidableEq

inductive Region where
  | east | north | other
  deriving DecidableEq

/-- For 69, lineage is the ordinary gotra designation by descent
(apatyamātra), and student denotes the pupil or disciple. The technical
grandchild threshold of 4.1.162 is inapplicable. See
[Nyāsa on 69](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.69.htm).
Use the sūtra's citation māṇava for the particular lexical entry. -/
inductive Denotes where
  | artisan | lineage | student | food | village | territory | narrative
  | other
  deriving DecidableEq

inductive Employment where
  | devoted | appointed | artisan | livelihood | sport | other
  deriving DecidableEq

inductive Link where
  | ingredient | purpose | firstModel | secondModel | residence | other
  deriving DecidableEq

inductive Gender where
  | masculine | feminine | neuter
  deriving DecidableEq

inductive GenderSource where
  | prescribed | concord | other
  deriving DecidableEq

inductive VowelLength where
  | short | long | protracted
  deriving DecidableEq

inductive Substance where
  | gold | other
  deriving DecidableEq

inductive LexSense where
  | recent | continual | abandoned | quality | age | mixture | rite | other
  deriving DecidableEq

/-- Morphological identity is independent of spelling. The kta
role is that of the participle. In the two agent-noun rules
the sense of the root without its prefixes is independently
available. Region concerns the people or place denoted. -/
structure Boundary where
  x : Member
  y : Member
  form : Construction := .other
  firstAffix : Suffix := .none
  secondAffix : Suffix := .none
  role : Role := .other
  root : String := ""
  preverbs : List String := []
  bareSoundMeaning : Bool := false
  firstSense : Denotes := .other
  secondSense : Denotes := .other
  intent : Intent := .neutral
  region : Region := .other
  named : Bool := false
  uses : List Employment := []
  link : Link := .other
  sense : LexSense := .other
  measures : Option Substance := none
  payee : Bool := false
  customaryDue : Bool := false
  vrddha : Bool := false
  finalVowel : Option VowelLength := none
  whole : Bool := false
  dviguHead : Bool := false
  gender : Gender := .masculine
  genderSource : GenderSource := .other
  components : List String := []

structure Query where
  b : Boundary
  tones : List Pitch

inductive Accent where
  | lexical | initial | final | earlier
  deriving DecidableEq

def silence (t : List Beat) := t.map (fun _ => Pitch.low)

def score (b : Boundary) : Accent → List Pitch
  | .lexical => b.x.all.map Beat.lexical ++ silence b.y.all
  | .initial => .high :: silence (b.x.tail ++ b.y.all)
  | .final => silence b.x.tail ++ (.high :: silence b.y.all)
  | .earlier => (b.x.all ++ b.y.all).map Beat.prior

/-- A pointwise correspondence, requiring all slots of both
sequences to be accounted for. -/
def Copies (read : Beat → Pitch) : List Beat → List Pitch → Prop
  | [], ys => ys = []
  | x :: xs, ys => ∃ tail, ys = read x :: tail ∧ Copies read xs tail

private theorem copies_iff (read : Beat → Pitch) (xs : List Beat) (ys : List Pitch) :
    Copies read xs ys ↔ ys = xs.map read := by
  induction xs generalizing ys <;> simp_all [Copies]

def Muted (n : Nat) (ys : List Pitch) :=
  ys.length = n ∧ ∀ p ∈ ys, p = .low

private theorem muted_iff (xs : List Beat) (ys : List Pitch) :
    Muted xs.length ys ↔ ys = silence xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [Muted,silence]
  | cons h t ih =>
    cases ys with
    | nil => simp [Muted,silence]
    | cons a u =>
      change Muted (t.length + 1) (a::u) ↔ a::u = Pitch.low :: silence t
      rw [List.cons.injEq,← ih]
      simp [Muted,and_assoc,and_left_comm,and_comm]

def Realizes (a : Accent) (b : Boundary) (tones : List Pitch) : Prop :=
  match a with
  | .lexical => ∃ l r, tones = l ++ r ∧ Copies Beat.lexical b.x.all l ∧ Muted b.y.all.length r
  | .initial => ∃ tail, tones = .high :: tail ∧ Muted (b.x.tail ++ b.y.all).length tail
  | .final => ∃ l r, tones = l ++ .high :: r ∧ Muted b.x.tail.length l ∧ Muted b.y.all.length r
  | .earlier => ∃ l r, tones = l ++ r ∧ Copies Beat.prior b.x.all l ∧ Copies Beat.prior b.y.all r

theorem realizes_iff (a : Accent) (b : Boundary) (ts : List Pitch) :
    Realizes a b ts ↔ ts = score b a := by
  cases a <;> simp only [Realizes,score,copies_iff,muted_iff,List.map_append] <;> simp

theorem complete (a : Accent) (b : Boundary) :
    (score b a).length = b.x.all.length + b.y.all.length := by
  cases a <;> simp [score,silence,Member.all] <;> omega

abbrev Gate := Boundary → Bool
abbrev Condition := Boundary → Prop

def options (a : Accent) (optional : Bool) (g : Gate) (b : Boundary) :=
  if g b then (if optional then [a,Accent.earlier] else [a]).map (score b) else []

def applyPitch (a : Accent) (optional : Bool) (g : Gate) (q : Query) :=
  (options a optional g q.b).contains q.tones

def Assign (a : Accent) (c : Condition) (q : Query) :=
  c q.b ∧ Realizes a q.b q.tones

def Allow (a : Accent) (c : Condition) (q : Query) :=
  c q.b ∧ (Realizes .earlier q.b q.tones ∨ Realizes a q.b q.tones)

private theorem assign_iff (a : Accent) (g : Gate) (c : Condition)
    (h : ∀ b, g b = true ↔ c b) (q : Query) :
    applyPitch a false g q = true ↔ Assign a c q := by
  simp [applyPitch,options,Assign,realizes_iff,h]

private theorem allow_iff (a : Accent) (g : Gate) (c : Condition)
    (h : ∀ b, g b = true ↔ c b) (q : Query) :
    applyPitch a true g q = true ↔ Allow a c q := by
  simp [applyPitch,options,Allow,realizes_iff,h,or_comm]

/-- Witness notation. The number following each key counts its
remaining vowels after the first. Here the first lexical accent
defaults to initial high. The background puts the single high on
the final vowel of the whole compound. -/
private def dim : Beat := ⟨.low,.low⟩
private def pair (x : String) (m : Nat) (y : String) (n : Nat) : Boundary :=
  { x := ⟨x,⟨.high,.low⟩,List.replicate m dim⟩
    y := match n with
    | 0 => ⟨y,⟨.low,.high⟩,[]⟩
    | j+1 => ⟨y,dim,List.replicate j dim ++ [⟨.low,.high⟩]⟩ }

private def readAt (b : Boundary) (a : Accent) : Query := ⟨b,score b a⟩

/-! ## Retaining the lexical pitch of the first member

The construction records the underlying case relation, before case
ending deletion. At 47 hīna has the sense tyakta, the thing left
behind. Include the Kāśikā's qualification on an intervening verbal
prefix. See [Nyāsa on 47](https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.2.47.htm).
The tests concern the two kinds of niṣṭhā independently of the
participle's actual spelling. -/

def beforeKta (test : Gate) : Gate := fun b => b.secondAffix == .kta && test b
def InKta (qualifies : Condition) : Condition := fun b => b.secondAffix = .kta ∧ qualifies b

private theorem kta_iff (g : Gate) (c : Condition) (h : ∀ b, g b = true ↔ c b) :
    ∀ q, applyPitch .lexical false (beforeKta g) q = true ↔ Assign .lexical (InKta c) q := by
  apply assign_iff
  intro b
  simp [beforeKta,InKta,h]

private def benefit :=
  {pair "manuṣya" 2 "hita" 1 with
   x := ⟨"manuṣya",dim,[dim,⟨.svarita,.low⟩]⟩
   form := .dative, secondAffix := .kta}

-- coverage: 6.2.45 | exactDative | Keep the lexical pitch of the dative member before a kta derivative, including a lexical svarita.
-- reading: 6.2.45 | exactDative | Kāśikā carries the dative with kta in place of the artha restriction | Underlying compound relation, suffix history and member pitch sequences | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactDative : RuleExact "6.2.45"
    (applyPitch .lexical false (beforeKta (fun b => b.form == .dative)))
    (Assign .lexical (InKta (fun b => b.form = .dative))) := by
  exact ⟨kta_iff _ _ (by intros; simp),
    ⟨⟨benefit,[.low,.low,.svarita,.low,.low]⟩,by decide⟩,
    ⟨⟨benefit,[.low,.low,.high,.low,.low]⟩,by decide⟩⟩

def apposed : Gate := fun b =>
  b.form == .karmadharaya && ![Suffix.kta,.ktavatu].contains b.firstAffix

private def formed :=
  {pair "śreṇi" 1 "kṛta" 1 with form := .karmadharaya, secondAffix := .kta}

-- coverage: 6.2.46 | exactApposition | In a karmadhāraya before kta retain first-member pitch only outside both niṣṭhā endings.
-- reading: 6.2.46 | exactApposition | Kāśikā on aniṣṭha as a restriction on the first constituent | Appositional classification, both suffix histories and lexical pitch | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactApposition : RuleExact "6.2.46" (applyPitch .lexical false (beforeKta apposed))
    (Assign .lexical (InKta (fun b =>
      b.form = .karmadharaya ∧ b.firstAffix ≠ .kta ∧ b.firstAffix ≠ .ktavatu))) := by
  exact ⟨kta_iff _ _ (by intros; simp [apposed]),
    ⟨readAt formed .lexical,by decide⟩,
    ⟨readAt {pair "kṛta" 1 "akṛta" 2 with
        form := .karmadharaya,firstAffix := .kta,secondAffix := .kta} .lexical,by decide⟩⟩

def unprefixed : Gate := fun b =>
  b.form == .accusative && b.sense != .abandoned && b.preverbs.isEmpty

private def arrived :=
  {pair "grāma" 1 "gata" 1 with form := .accusative, secondAffix := .kta, role := .agent}

-- coverage: 6.2.47 | exactAccusative | Keep accusative first-member pitch before unprefixed kta outside the sense of something left behind.
-- reading: 6.2.47 | exactAccusative | Kāśikā with its anupasarga qualification and Nyāsa on hīna as tyakta | Underlying case, affix, prefix list, meaning of the compound and input pitch | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.2.47.htm
theorem exactAccusative : RuleExact "6.2.47" (applyPitch .lexical false (beforeKta unprefixed))
    (Assign .lexical (InKta (fun b =>
      b.form = .accusative ∧ b.sense ≠ .abandoned ∧ b.preverbs = []))) := by
  exact ⟨kta_iff _ _ (by intros; simp [unprefixed,and_assoc]),
    ⟨readAt arrived .lexical,by decide⟩,
    ⟨readAt {pair "sukha" 1 "prāpta" 1 with
        form := .accusative,secondAffix := .kta,preverbs := ["pra"]} .lexical,by decide⟩⟩

def instrument : Gate := fun b => (b.form,b.role) == (.instrumental,Role.object)

private def struck :=
  {pair "ahi" 1 "hata" 1 with form := .instrumental, secondAffix := .kta, role := .object}

-- coverage: 6.2.48 | exactInstrument | Keep instrumental first-member pitch before a kta participle denoting the object.
-- reading: 6.2.48 | exactInstrument | Kāśikā permits alternative lexical analyses of ahi and contrasts agent-denoting kta | Case, kta history and role, actual lexical contour | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactInstrument : RuleExact "6.2.48" (applyPitch .lexical false (beforeKta instrument))
    (Assign .lexical (InKta (fun b => b.form = .instrumental ∧ b.role = .object))) := by
  exact ⟨kta_iff _ _ (by intros; simp [instrument]),
    ⟨readAt struck .lexical,by decide⟩,
    ⟨readAt {pair "ratha" 1 "yāta" 1 with
        form := .instrumental,secondAffix := .kta,role := .agent} .lexical,by decide⟩⟩

example : applyPitch .lexical false (beforeKta instrument)
    ⟨{struck with x := ⟨"ahi",dim,[⟨.high,.low⟩]⟩},[.low,.high,.low,.low]⟩ := by decide


/-! ## Optional retention

In 55 the word for the measure denotes an amount of gold.
A bare name for gold is distinct from a measure. The explicit
bahuvrīhi example allows both outcomes, like the karmadhāraya.
Only 57–59 below require a karmadhāraya. The artisan in 62–63
is the referent of the second member. -/

def gold : Gate := fun b => (b.y.key,b.measures) == ("dhana",some .gold)

private def wealth :=
  {pair "dvisuvarṇa" 3 "dhana" 1 with
   x := ⟨"dvisuvarṇa",dim,[dim,dim,⟨.high,.low⟩]⟩
   form := .bahuvrihi, measures := some .gold}

-- coverage: 6.2.55 | exactGold | Before dhana a gold measure optionally retains its own pitch.
-- reading: 6.2.55 | exactGold | Kāśikā allows the option in bahuvrīhi too, distinguishing gold itself from its measure | First-member measure denotation if any, second lexeme and competing accent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactGold : RuleExact "6.2.55" (applyPitch .lexical true gold)
    (Allow .lexical (fun b => b.y.key = "dhana" ∧ b.measures = some .gold)) := by
  exact ⟨allow_iff _ _ _ (by intros; simp [gold]),
    ⟨readAt wealth .earlier,by decide⟩,
    ⟨readAt {pair "prastha" 1 "dhana" 1 with measures := some .other} .lexical,by decide⟩⟩

def newStatus : Gate := fun b => b.sense == .recent && b.x.key == "prathama"

private def novice :=
  {pair "prathama" 2 "vaiyākaraṇa" 4 with
   x := ⟨"prathama",dim,[dim,⟨.high,.low⟩]⟩, sense := .recent}

example : options .lexical true gold wealth =
    [[.low,.low,.low,.high,.low,.low],[.low,.low,.low,.low,.low,.high]] := by decide

-- coverage: 6.2.56 | exactRecent | Prathama optionally keeps its pitch when the status has just been acquired.
-- reading: 6.2.56 | exactRecent | Kāśikā takes aciropasampatti as novelty, distinct from ordinal priority or excellence | First lexeme, intended relation to the status and input pitches | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactRecent : RuleExact "6.2.56" (applyPitch .lexical true newStatus)
    (Allow .lexical (fun b => b.x.key = "prathama" ∧ b.sense = .recent)) := by
  exact ⟨allow_iff _ _ _ (by intros; simp [newStatus,and_comm]),
    ⟨readAt novice .lexical,by decide⟩,
    ⟨readAt {novice with sense := .other} .lexical,by decide⟩⟩

def apposition (keys : List String) : Gate := fun b =>
  b.form == .karmadharaya && keys.contains b.x.key

private def whichOne :=
  {pair "katara" 2 "kaṭha" 1 with
   x := ⟨"katara",dim,[dim,⟨.high,.low⟩]⟩, form := .karmadharaya}

-- coverage: 6.2.57 | exactWhich | Give katara and katama optional retention as the first member of a karmadhāraya.
-- reading: 6.2.57 | exactWhich | Kāśikā carries anyatarasyām and introduces the compound restriction continued below | Lexical source, compound kind and background reading | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactWhich : RuleExact "6.2.57"
    (applyPitch .lexical true (apposition ["katara","katama"]))
    (Allow .lexical (fun b => b.form = .karmadharaya ∧
      (b.x.key = "katara" ∨ b.x.key = "katama"))) := by
  exact ⟨allow_iff _ _ _ (by intros; simp [apposition]),
    ⟨readAt whichOne .lexical,by decide⟩,
    ⟨readAt {whichOne with form := .other} .lexical,by decide⟩⟩

def titles (key : String) : Gate := fun b =>
  apposition [key] b && ["brāhmaṇa","kumāra"].contains b.y.key

def Title (key : String) : Condition := fun b =>
  b.form = .karmadharaya ∧ b.x.key = key ∧ (b.y.key = "brāhmaṇa" ∨ b.y.key = "kumāra")

theorem title_iff (key : String) (b : Boundary) : titles key b = true ↔ Title key b := by
  simp [titles,Title,apposition,and_assoc]

private def noble :=
  {pair "ārya" 1 "kumāra" 2 with
   x := ⟨"ārya",dim,[⟨.svarita,.low⟩]⟩, form := .karmadharaya}

-- coverage: 6.2.58 | exactNoble | Before brāhmaṇa or kumāra in a karmadhāraya, ārya optionally preserves its pitch.
-- reading: 6.2.58 | exactNoble | Kāśikā includes final svarita of ārya and excludes genitive analysis | Underlying construction, lexical pair and first and background accents | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactNoble : RuleExact "6.2.58" (applyPitch .lexical true (titles "ārya"))
    (Allow .lexical (Title "ārya")) := by
  exact ⟨allow_iff _ _ _ (title_iff _),
    ⟨⟨noble,[.low,.svarita,.low,.low,.low]⟩,by decide⟩,
    ⟨readAt {noble with form := .genitive} .lexical,by decide⟩⟩

private def prince := {pair "rājan" 1 "kumāra" 2 with form := .karmadharaya}

-- coverage: 6.2.59 | exactRoyal | Before brāhmaṇa or kumāra in a karmadhāraya, rājan likewise optionally keeps its pitch.
-- reading: 6.2.59 | exactRoyal | Kāśikā contrasts the same words in genitive and appositional uses | Lexical pair, compound analysis and input pitches | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactRoyal : RuleExact "6.2.59" (applyPitch .lexical true (titles "rājan"))
    (Allow .lexical (Title "rājan")) := by
  exact ⟨allow_iff _ _ _ (title_iff _),
    ⟨readAt prince .lexical,by decide⟩,
    ⟨readAt {prince with form := .genitive} .earlier,by decide⟩⟩

def pratyenas : Gate := fun b =>
  (b.form,b.x.key,b.y.key) == (Construction.genitive,"rājan","pratyenas")

private def rival := {pair "rājan" 1 "pratyenas" 2 with form := .genitive}

-- coverage: 6.2.60 | exactRival | Rājan before pratyenas retains pitch optionally on the genitive analysis.
-- reading: 6.2.60 | exactRival | Kāśikā retains rājan and optionality while switching from apposition to genitive | Case relation, both lexical keys and competing pitch | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactRival : RuleExact "6.2.60" (applyPitch .lexical true pratyenas)
    (Allow .lexical (fun b => b.form = .genitive ∧ b.x.key = "rājan" ∧
      b.y.key = "pratyenas")) := by
  exact ⟨allow_iff _ _ _ (by intros; simp [pratyenas]),
    ⟨readAt rival .earlier,by decide⟩,
    ⟨readAt {rival with form := .karmadharaya} .lexical,by decide⟩⟩

def continuous := beforeKta (fun b => b.sense == .continual)

private def continual :=
  {pair "nitya" 1 "prahasita" 3 with
   form := .accusative, secondAffix := .kta, sense := .continual, preverbs := ["pra"]}

-- coverage: 6.2.61 | exactContinual | When a compound with kta as the second member expresses constancy the first member optionally retains pitch.
-- reading: 6.2.61 | exactContinual | Kāśikā includes satata as well as nitya and excludes a mere momentary span | Compound meaning, terminal suffix and prior pitch | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactContinual : RuleExact "6.2.61" (applyPitch .lexical true continuous)
    (Allow .lexical (fun b => b.sense = .continual ∧ b.secondAffix = .kta)) := by
  exact ⟨allow_iff _ _ _ (by intros; simp [continuous,beforeKta,and_comm]),
    ⟨readAt continual .lexical,by decide⟩,
    ⟨readAt {pair "muhūrta" 2 "prahasita" 3 with
        form := .accusative,secondAffix := .kta,preverbs := ["pra"]} .lexical,by decide⟩⟩

def byArtisan (key : String) : Gate := fun b =>
  (b.x.key,b.secondSense) == (key,Denotes.artisan)

private def barber (k : String) :=
  {pair k 1 "nāpita" 2 with form := .genitive, secondSense := .artisan}

-- coverage: 6.2.62 | exactVillage | Grāma retains pitch optionally before any word denoting an artisan.
-- reading: 6.2.62 | exactVillage | Kāśikā requires the craft sense of the second member without a praise condition | First lexical key, second denotation and pitch analyses | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactVillage : RuleExact "6.2.62" (applyPitch .lexical true (byArtisan "grāma"))
    (Allow .lexical (fun b => b.x.key = "grāma" ∧ b.secondSense = .artisan)) := by
  exact ⟨allow_iff _ _ _ (by intros; simp [byArtisan]),
    ⟨readAt (barber "grāma") .lexical,by decide⟩,
    ⟨readAt {pair "parama" 2 "nāpita" 2 with secondSense := .artisan} .lexical,by decide⟩⟩

/-- The two analyses and their corresponding forms of praise follow
[Nyāsa on 63](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.63.htm). -/
def praised : Gate := fun b =>
  byArtisan "rājan" b && b.intent == .praise &&
    [Construction.karmadharaya,.genitive].contains b.form

-- coverage: 6.2.63 | exactPraised | Rājan optionally keeps its pitch before an artisan term only in praise.
-- reading: 6.2.63 | exactPraised | Kāśikā allows praise by attribution in apposition or fitness for the king in a genitive compound | Lexeme, compound analysis, artisan sense, praise and competing pitch | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactPraised : RuleExact "6.2.63" (applyPitch .lexical true praised)
    (Allow .lexical (fun b =>
      b.x.key = "rājan" ∧ b.secondSense = .artisan ∧ b.intent = .praise ∧
      (b.form = .karmadharaya ∨ b.form = .genitive))) := by
  exact ⟨allow_iff _ _ _ (by intros; simp [praised,byArtisan,and_assoc]),
    ⟨readAt {barber "rājan" with intent := .praise} .lexical,by decide⟩,
    ⟨readAt (barber "rājan") .lexical,by decide⟩⟩

example : options .lexical true (byArtisan "grāma") (barber "grāma") =
    [[.high,.low,.low,.low,.low],[.low,.low,.low,.low,.high]] := by decide


/-! ## The first vowel of the first member

Customary due means something owed in accordance with a practice,
and payee identifies its recipient. Devotion (yukta) means applying
oneself intently to the task. It is separate from appointment in 75.
At 68 take pāpa in the reproachful apposition licensed in 2.1.54,
excluding the genitive homophone. At 69 the first two categories
of second member are semantic classes, the last two lexical keys. -/

def due : Gate := fun b =>
  b.customaryDue && b.y.key != "haraṇa" && (b.payee || b.form == .locative)

private def dueTo := {pair "yājñika" 2 "aśva" 1 with payee := true, customaryDue := true}

-- coverage: 6.2.65 | exactDue | Accent the first vowel of a locative or payee first member before a customary due other than haraṇa.
-- reading: 6.2.65 | exactDue | Kāśikā takes hārin as recipient of the payment and dharmya as a customary obligation | Underlying case, recipient, lexical key and due denotation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactDue : RuleExact "6.2.65" (applyPitch .initial false due)
    (Assign .initial (fun b => (b.form = .locative ∨ b.payee = true) ∧
      b.customaryDue = true ∧ b.y.key ≠ "haraṇa")) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [due,or_comm,and_comm,and_assoc,and_left_comm]),
    ⟨readAt dueTo .initial,by decide⟩,
    ⟨readAt {pair "vāḍava" 2 "haraṇa" 2 with payee := true,customaryDue := true} .initial,by decide⟩⟩

def devoted : Gate := fun b => b.uses.contains .devoted

-- coverage: 6.2.66 | exactDevoted | Give first-vowel udātta in a compound denoting one devoted to the task.
-- reading: 6.2.66 | exactDevoted | Kāśikā distinguishes intent engagement from mere appointment and ends the payment condition | Denotation of the whole compound and vowel sequences of the two members | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactDevoted : RuleExact "6.2.66" (applyPitch .initial false devoted)
    (Assign .initial (fun b => Employment.devoted ∈ b.uses)) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [devoted]),
    ⟨readAt {pair "go" 0 "ballava" 2 with uses := [.devoted]} .initial,by decide⟩,
    ⟨readAt {pair "chatra" 1 "dhāra" 1 with uses := [.appointed]} .initial,by decide⟩⟩

def endsWith (keys : List String) : Gate := fun b => keys.contains b.y.key

-- coverage: 6.2.67 | exactSupervisor | Before adhyakṣa permit first-vowel udātta or the earlier accent.
-- reading: 6.2.67 | exactSupervisor | Kāśikā treats vibhāṣā as optionality on the adhyakṣa lexeme | Second constituent and prior pitch profile | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactSupervisor : RuleExact "6.2.67"
    (applyPitch .initial true (endsWith ["adhyakṣa"]))
    (Allow .initial (fun b => b.y.key = "adhyakṣa")) := by
  exact ⟨allow_iff _ _ _ (by intros; simp [endsWith]),
    ⟨readAt (pair "aśva" 1 "adhyakṣa" 2) .earlier,by decide⟩,
    ⟨readAt (pair "aśva" 1 "ballava" 2) .initial,by decide⟩⟩

def badArtisan : Gate := fun b =>
  apposition ["pāpa"] b && b.secondSense == .artisan && b.intent == .disparagement

private def bad := {barber "pāpa" with form := .karmadharaya, intent := .disparagement}

-- coverage: 6.2.68 | exactBad | In the derogatory karmadhāraya with pāpa and an artisan optionally accent the first vowel.
-- reading: 6.2.68 | exactBad | Kāśikā selects the appositional construction of 2.1.54 and rejects genitive pāpasya | Lexeme, reproach, compound relation, artisan meaning and background pitch | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactBad : RuleExact "6.2.68" (applyPitch .initial true badArtisan)
    (Allow .initial (fun b => b.form = .karmadharaya ∧ b.x.key = "pāpa" ∧
      b.secondSense = .artisan ∧ b.intent = .disparagement)) := by
  exact ⟨allow_iff _ _ _ (by intros; simp [badArtisan,apposition,and_assoc]),
    ⟨readAt bad .initial,by decide⟩,
    ⟨readAt {bad with form := .genitive} .initial,by decide⟩⟩

def blame : Gate := fun b =>
  b.intent == .disparagement &&
    ([Denotes.lineage,.student].contains b.secondSense ||
     endsWith ["māṇava","brāhmaṇa"] b)

private def fearful := {pair "bhaya" 1 "brāhmaṇa" 2 with intent := .disparagement}

example : applyPitch .initial false blame
    (readAt {pair "jaṅghā" 1 "vātsya" 1 with
      secondSense := .lineage,intent := .disparagement} .initial) := by decide

-- coverage: 6.2.69 | exactBlame | Reproach brings first-vowel udātta before gotra and pupil designations or the words māṇava and brāhmaṇa.
-- reading: 6.2.69 | exactBlame | Kāśikā with Nyāsa on everyday gotra, pupil terms and two lexical keys, ending vibhāṣā | Intention, right-member class and citation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactBlame : RuleExact "6.2.69" (applyPitch .initial false blame)
    (Assign .initial (fun b => b.intent = .disparagement ∧
      (b.secondSense = .lineage ∨ b.secondSense = .student ∨
       b.y.key = "māṇava" ∨ b.y.key = "brāhmaṇa"))) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [blame,endsWith,or_assoc]),
    ⟨readAt fearful .initial,by decide⟩,
    ⟨readAt {fearful with intent := .neutral} .initial,by decide⟩⟩

def brewing : Gate := fun b => (b.link,b.y.key) == (Link.ingredient,"maireya")

-- coverage: 6.2.70 | exactIngredient | Give initial udātta to an ingredient of the drink maireya before that word.
-- reading: 6.2.70 | exactIngredient | Kāśikā relates the constituent to the particular drink it enters | Ingredient relation between members, second lexical identity and vowel counts | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactIngredient : RuleExact "6.2.70" (applyPitch .initial false brewing)
    (Assign .initial (fun b => b.link = .ingredient ∧ b.y.key = "maireya")) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [brewing]),
    ⟨readAt {pair "guḍa" 1 "maireya" 2 with link := .ingredient} .initial,by decide⟩,
    ⟨readAt (pair "parama" 2 "maireya" 2) .initial,by decide⟩⟩

/-- Purpose points from the second member to the first, e.g. a bowl
for that food. Food denotes a substance, excluding the act of eating.
In comparisons secondModel means the second constituent is the
standard, whereas firstModel puts the standard first. -/
def food : Gate := fun b => (b.link,b.firstSense) == (Link.purpose,Denotes.food)

-- coverage: 6.2.71 | exactFood | A food word gets initial udātta before a member denoting something intended for that food.
-- reading: 6.2.71 | exactFood | Kāśikā takes bhakta materially and tadartha as purpose, excluding e.g. a mere liking for food | Class of the first referent and directed purpose relation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactFood : RuleExact "6.2.71" (applyPitch .initial false food)
    (Assign .initial (fun b => b.firstSense = .food ∧ b.link = .purpose)) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [food,and_comm]),
    ⟨readAt {pair "bhikṣā" 1 "kaṃsa" 1 with link := .purpose,firstSense := .food} .initial,by decide⟩,
    ⟨readAt {pair "bhikṣā" 1 "priya" 1 with firstSense := .food} .initial,by decide⟩⟩

def analogy : Gate := fun b =>
  endsWith ["go","biḍāla","siṃha","saindhava"] b && b.link == .secondModel

-- coverage: 6.2.72 | exactAnalogy | Give first-vowel udātta when go, biḍāla, siṃha or saindhava is the second member and comparison standard.
-- reading: 6.2.72 | exactAnalogy | Kāśikā on the standard in an upamita construction, with no inherited food condition | Directed comparison and right lexical entry | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactAnalogy : RuleExact "6.2.72" (applyPitch .initial false analogy)
    (Assign .initial (fun b => b.link = .secondModel ∧ (b.y.key = "go" ∨
      b.y.key = "biḍāla" ∨ b.y.key = "siṃha" ∨ b.y.key = "saindhava"))) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [analogy,endsWith,and_comm]),
    ⟨readAt {pair "tṛṇa" 1 "siṃha" 1 with link := .secondModel} .initial,by decide⟩,
    ⟨readAt (pair "parama" 2 "siṃha" 1) .initial,by decide⟩⟩


/-! ### Derived second members

Affixes are recognized by derivation. Here aka includes a derivative
in ṇvul with that replacement, also in a feminine formation such as
śālabhañjikā. The affix an denotes aṇ and nin denotes ṇini. The root
key kṛ denotes the dhātu kṛñ. Neither a spelling in -aka nor a
substring kāra suffices for these conditions.

The uses of a compound are independent. An appointment need not
imply devotion, and the separate mention of a name in 77 need not
imply an artisan. -/

def withUse (affix : Suffix) (use : Employment) : Gate := fun b =>
  b.secondAffix == affix && b.uses.contains use

def Used (affix : Suffix) (use : Employment) : Condition := fun b =>
  b.secondAffix = affix ∧ use ∈ b.uses

theorem used_iff (a : Suffix) (u : Employment) (b : Boundary) :
    withUse a u b = true ↔ Used a u b := by
  simp [withUse,Used]

private def engraver :=
  {pair "danta" 1 "lekhaka" 2 with secondAffix := .aka, root := "likh", uses := [.livelihood]}

-- coverage: 6.2.73 | exactWork | Give initial udātta before an aka derivative when the compound denotes someone earning a living by the activity.
-- reading: 6.2.73 | exactWork | Kāśikā and Nyāsa require the specific affix as well as livelihood | Morphological analysis of the right member and denotation of the whole | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.73.htm
theorem exactWork : RuleExact "6.2.73" (applyPitch .initial false (withUse .aka .livelihood))
    (Assign .initial (Used .aka .livelihood)) := by
  exact ⟨assign_iff _ _ _ (used_iff _ _),⟨readAt engraver .initial,by decide⟩,
    ⟨readAt {engraver with uses := []} .initial,by decide⟩⟩

def play : Gate := fun b => withUse .aka .sport b && b.region == .east

example : applyPitch .initial false (withUse .aka .livelihood)
    (readAt {pair "ramaṇīya" 3 "kāraka" 2 with
      secondAffix := .aka, root := "kṛ", uses := [.livelihood]} .initial) := by decide

private def game :=
  {pair "śāla" 1 "bhañjikā" 2 with secondAffix := .aka, root := "bhañj", region := .east, uses := [.sport]}

-- coverage: 6.2.74 | exactPlay | Give initial udātta before an aka derivative in a compound naming an eastern game.
-- reading: 6.2.74 | exactPlay | Kāśikā takes prācām geographically and carries aka even in the feminine | Affix history, game sense and regional provenance | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactPlay : RuleExact "6.2.74" (applyPitch .initial false play)
    (Assign .initial (fun b => b.region = .east ∧ Used .aka .sport b)) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [play,used_iff,and_comm]),
    ⟨readAt game .initial,by decide⟩,
    ⟨readAt {game with region := .north} .initial,by decide⟩⟩

private def holder :=
  {pair "chatra" 1 "dhāra" 1 with secondAffix := .an, root := "dhṛ", uses := [.appointed]}

-- coverage: 6.2.75 | exactAppointed | With aṇ on the second member, a compound denoting an appointed person gets first-vowel udātta.
-- reading: 6.2.75 | exactAppointed | Kāśikā distinguishes the appointment from the devotion of 66 | Actual suffix, assigned duty of the referent and vowel sequences | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactAppointed : RuleExact "6.2.75" (applyPitch .initial false (withUse .an .appointed))
    (Assign .initial (Used .an .appointed)) := by
  exact ⟨assign_iff _ _ _ (used_iff _ _),⟨readAt holder .initial,by decide⟩,
    ⟨readAt {holder with uses := [.devoted]} .initial,by decide⟩⟩

def outsideKr : Gate := fun b => b.secondAffix == .an && b.root != "kṛ"

def craft : Gate := fun b => outsideKr b && b.uses.contains .artisan

private def weaver :=
  {pair "tantu" 1 "vāya" 1 with secondAffix := .an, root := "ve", uses := [.artisan]}
private def potter :=
  {pair "kumbha" 1 "kāra" 1 with secondAffix := .an, root := "kṛ", uses := [.artisan]}

-- coverage: 6.2.76 | exactArtisan | Initial udātta applies to an artisan compound with aṇ on the right, except aṇ from kṛñ.
-- reading: 6.2.76 | exactArtisan | Kāśikā on the artisan denotation of the whole compound and exclusion of kumbhakāra | Root of the second constituent, affix identity and artisan sense | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactArtisan : RuleExact "6.2.76" (applyPitch .initial false craft)
    (Assign .initial (fun b => Used .an .artisan b ∧ b.root ≠ "kṛ")) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [craft,outsideKr,Used,and_assoc,and_left_comm,and_comm]),
    ⟨readAt weaver .initial,by decide⟩,⟨readAt potter .initial,by decide⟩⟩

def namedAn : Gate := fun b => outsideKr b && b.named

-- coverage: 6.2.77 | exactNamed | In a name before an aṇ derivative other than one from kṛñ apply first-vowel udātta.
-- reading: 6.2.77 | exactNamed | Kāśikā carries the root exception, with a naming condition independent of occupation | Conventional naming, source root and suffix | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactNamed : RuleExact "6.2.77" (applyPitch .initial false namedAn)
    (Assign .initial (fun b => b.named = true ∧ b.secondAffix = .an ∧ b.root ≠ "kṛ")) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [namedAn,outsideKr,and_comm,and_assoc,and_left_comm]),
    ⟨readAt {weaver with named := true,uses := []} .initial,by decide⟩,
    ⟨readAt {potter with named := true} .initial,by decide⟩⟩

def withHead (words : List String) (key : String) : Gate := fun b =>
  words.contains b.x.key && b.y.key == key

-- coverage: 6.2.78 | exactKeeper | Accent the initial vowel of go, tanti or yava before pāla, irrespective of appointment.
-- reading: 6.2.78 | exactKeeper | Kāśikā extends the effect to an unappointed keeper and distinguishes rakṣa | Both lexical keys and member pitches | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactKeeper : RuleExact "6.2.78"
    (applyPitch .initial false (withHead ["go","tanti","yava"] "pāla"))
    (Assign .initial (fun b => (b.x.key = "go" ∨ b.x.key = "tanti" ∨ b.x.key = "yava") ∧
      b.y.key = "pāla")) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [withHead]),
    ⟨readAt (pair "tanti" 1 "pāla" 1) .initial,by decide⟩,
    ⟨readAt (pair "vatsa" 1 "pāla" 1) .initial,by decide⟩⟩

/-- Divide the two domains as in the Kāśikā on 80. An upamāna
as first member requires a second-member root which already denotes
sound independently of any prefixes. With any other first member
there is no restriction on the root meaning. -/
def ordinaryNin : Gate := fun b => b.secondAffix == .nin && b.link != .firstModel

def comparedNin : Gate := fun b =>
  (b.secondAffix,b.link) == (Suffix.nin,Link.firstModel) && b.bareSoundMeaning

private def bring :=
  {pair "puṣpa" 1 "hārin" 1 with secondAffix := .nin,root := "hṛ"}
private def shout :=
  {pair "uṣṭra" 1 "krośin" 1 with secondAffix := .nin, root := "kruś", link := .firstModel,bareSoundMeaning := true}
private def utter :=
  {pair "gardabha" 2 "uccārin" 2 with secondAffix := .nin, root := "car", link := .firstModel, preverbs := ["ud"]}

-- coverage: 6.2.79 | exactNin | For a first member outside the comparison-standard use, ṇini on the second gives initial udātta.
-- reading: 6.2.79 | exactNin | Kāśikā divides the scope of 79 and 80 by the upamāna status of the first member | Suffix history and role of the first constituent in a comparison | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactNin : RuleExact "6.2.79" (applyPitch .initial false ordinaryNin)
    (Assign .initial (fun b => b.secondAffix = .nin ∧ b.link ≠ .firstModel)) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [ordinaryNin]),
    ⟨readAt bring .initial,by decide⟩,⟨readAt utter .initial,by decide⟩⟩

-- coverage: 6.2.80 | exactSound | A comparison standard before ṇini gets initial udātta only for a root with intrinsic sound meaning.
-- reading: 6.2.80 | exactSound | Kāśikā on eva as a restriction on upamāna, with prefixed sound meanings alone insufficient | First member's role, affix and meaning of the unprefixed root | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactSound : RuleExact "6.2.80" (applyPitch .initial false comparedNin)
    (Assign .initial (fun b => b.secondAffix = .nin ∧ b.link = .firstModel ∧
      b.bareSoundMeaning = true)) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [comparedNin,and_assoc]),
    ⟨readAt shout .initial,by decide⟩,⟨readAt utter .initial,by decide⟩⟩

theorem nin_combined (q : Query) :
    (applyPitch .initial false ordinaryNin q || applyPitch .initial false comparedNin q) = true ↔
      q.b.secondAffix = .nin ∧ (q.b.link = .firstModel → q.b.bareSoundMeaning = true) ∧
      Realizes .initial q.b q.tones := by
  by_cases h : q.b.link = .firstModel <;>
    simp [exactNin.iff_spec,exactSound.iff_spec,Assign,h,and_assoc]

/-! ### Final segments, counts and place names

A final vowel analysis distinguishes a consonant ending (none) from
a short, long or protracted final vowel. In 82 and 83 the key ja
denotes the derivative from jan. The latter rule moves the accent
to the penultimate of a first member with at least three vowels,
including long-final āmalakī. The two-vowel dagdha exemplifies
the failure of this special count. -/

def beforeJa : Gate := fun b =>
  b.y.key == "ja" && (b.finalVowel == some .long ||
    ["kāśa","tuṣa","bhrāṣṭra","vaṭa"].contains b.x.key)

def Ja : Condition := fun b =>
  b.y.key = "ja" ∧ (b.finalVowel = some .long ∨ b.x.key = "kāśa" ∨
    b.x.key = "tuṣa" ∨ b.x.key = "bhrāṣṭra" ∨ b.x.key = "vaṭa")

private def hut := {pair "kuṭī" 1 "ja" 0 with finalVowel := some .long}
private def fruit := {pair "āmalakī" 3 "ja" 0 with finalVowel := some .long}

-- coverage: 6.2.82 | exactBorn | Propose initial udātta before ja for a long-vowel ending or kāśa, tuṣa, bhrāṣṭra or vaṭa.
-- reading: 6.2.82 | exactBorn | Kāśikā takes dīrgha as the final vowel, before the penultimate override in 83 | Lexical keys, final phoneme quantity and vowel sequences | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactBorn : RuleExact "6.2.82" (applyPitch .initial false beforeJa)
    (Assign .initial Ja) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [beforeJa,Ja]),
    ⟨readAt hut .initial,by decide⟩,
    ⟨readAt {pair "dagdha" 1 "ja" 0 with finalVowel := some .short} .initial,by decide⟩⟩

def penult (b : Boundary) : Option (List Pitch) :=
  if b.y.key == "ja" then
    match b.x.tail with
    | _ :: rest@(_ :: _) => some (silence rest ++ .high :: .low :: silence b.y.all)
    | _ => none
  else none

def beforeEnd (q : Query) := penult q.b == some q.tones

def BeforeEndSpec (q : Query) :=
  q.b.y.key = "ja" ∧ ∃ l r, q.tones = l ++ .high :: .low :: r ∧
    0 < l.length ∧ l.length + 2 = q.b.x.all.length ∧
    (∀ p ∈ l, p = Pitch.low) ∧ Muted q.b.y.all.length r

-- coverage: 6.2.83 | exactPenult | Before ja with three or more first-member vowels, place udātta on that member's penultimate, even with long final.
-- reading: 6.2.83 | exactPenult | Kāśikā uses bahvac and the two-vowel counterexample dagdhajāni | Right lexeme, complete vowel sequences and proposed ordered pitches | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactPenult : RuleExact "6.2.83" beforeEnd BeforeEndSpec := by
  refine ⟨?_,⟨⟨fruit,[.low,.low,.high,.low,.low]⟩,by decide⟩,
    ⟨readAt hut .initial,by decide⟩⟩
  rintro ⟨b,ts⟩
  by_cases h : b.y.key = "ja"
  · cases t : b.x.tail with
    | nil =>
      simp [beforeEnd,penult,BeforeEndSpec,h,Member.all,t]
    | cons a u =>
      cases u with
      | nil =>
        simp [beforeEnd,penult,BeforeEndSpec,h,Member.all,t]
        rintro l r _ pos rfl
        contradiction
      | cons d ds =>
        simp only [beforeEnd,penult,BeforeEndSpec,beq_iff_eq,h,if_true,t,Option.some.injEq,
          true_and]
        constructor
        · intro e
          exact ⟨silence (d::ds),silence b.y.all,e.symm,by simp [silence],
            by simp [Member.all,t,silence],by simp [silence],(muted_iff _ _).mpr rfl⟩
        · rintro ⟨l,r,e,_,hl,low,hr⟩
          have v : Muted (d::ds).length l :=
            ⟨by simpa [Member.all,t] using hl,low⟩
          rw [(muted_iff _ _).mp v,(muted_iff _ _).mp hr] at e
          exact e.symm
  · simp [beforeEnd,penult,BeforeEndSpec,h]

def jaResult (b : Boundary) : List (List Pitch) :=
  match penult b with
  | some ts => [ts]
  | none => options .initial false beforeJa b

example : jaResult hut = [[.high,.low,.low]] ∧
    jaResult fruit = [[.low,.low,.high,.low,.low]] := by decide

def village : Gate := fun b => b.y.key == "grāma" && b.link != .residence

-- coverage: 6.2.84 | exactGrama | Before grāma give initial udātta unless the first constituent denotes residents there.
-- reading: 6.2.84 | exactGrama | Kāśikā includes a group or ownership reading alongside the excluded inhabitants | Underlying grāma lexeme and relationship of the two referents | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactGrama : RuleExact "6.2.84" (applyPitch .initial false village)
    (Assign .initial (fun b => b.y.key = "grāma" ∧ b.link ≠ .residence)) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [village]),
    ⟨readAt (pair "deva" 1 "grāma" 1) .initial,by decide⟩,
    ⟨readAt {pair "dākṣi" 1 "grāma" 1 with link := .residence} .initial,by decide⟩⟩

def chatri := ["chātri","aili","bhāṇḍi","vyāḍi","āpiśali","ākhaṇḍi","āpāri","gaumi"]

def School : Condition := fun b => b.y.key = "śālā" ∧
  (b.x.key = "chātri" ∨ b.x.key = "aili" ∨ b.x.key = "bhāṇḍi" ∨
   b.x.key = "vyāḍi" ∨ b.x.key = "āpiśali" ∨ b.x.key = "ākhaṇḍi" ∨
   b.x.key = "āpāri" ∨ b.x.key = "gaumi")

-- coverage: 6.2.86 | exactSchool | Accent the initial vowel of each of the eight chātryādi members before śālā, including the neuter construction.
-- reading: 6.2.86 | exactSchool | Puṣpā Kāśikā list, with no neuter exclusion despite 123 | First lexeme and underlying second member before compound-final shortening | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactSchool : RuleExact "6.2.86"
    (applyPitch .initial false (withHead chatri "śālā")) (Assign .initial School) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [withHead,chatri,School,and_comm]),
    ⟨readAt (pair "chātri" 1 "śālā" 1) .initial,by decide⟩,
    ⟨readAt (pair "chātri" 1 "grāma" 1) .initial,by decide⟩⟩

def karki := ["karkī","maghī","makarī","karkandhū","śamī","karīra","kaṭuka","kurala","badara"]
def mala := ["mālā","śālā","śoṇā","drākṣā","kṣaumā","kṣāmā","kāñcī","eka","kāma"]

def prastha : Gate := fun b =>
  b.y.key == "prastha" && !(b.vrddha || karki.contains b.x.key)

def Mala : Condition := fun b =>
  b.y.key = "prastha" ∧ (b.x.key = "mālā" ∨ b.x.key = "śālā" ∨ b.x.key = "śoṇā" ∨
    b.x.key = "drākṣā" ∨ b.x.key = "kṣaumā" ∨ b.x.key = "kṣāmā" ∨
    b.x.key = "kāñcī" ∨ b.x.key = "eka" ∨ b.x.key = "kāma")

-- coverage: 6.2.87 | exactPrastha | Before prastha assign initial udātta to non-vṛddha members outside the nine karkyādi entries.
-- reading: 6.2.87 | exactPrastha | Kāśikā treats technical vṛddha and the lexical exclusion independently | Full vṛddha designation from upstream rules, including regional rules, and the two lexical identities | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactPrastha : RuleExact "6.2.87" (applyPitch .initial false prastha)
    (Assign .initial (fun b => b.y.key = "prastha" ∧
      b.vrddha = false ∧ b.x.key ∉ karki)) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [prastha]),
    ⟨readAt (pair "indra" 1 "prastha" 1) .initial,by decide⟩,
    ⟨readAt (pair "karkī" 1 "prastha" 1) .initial,by decide⟩⟩

private def garland := {pair "mālā" 1 "prastha" 1 with vrddha := true}

-- coverage: 6.2.88 | exactMala | Before prastha the nine mālādi members get initial udātta even if technically vṛddha.
-- reading: 6.2.88 | exactMala | Puṣpā Kāśikā includes śoṇā and eka with regional vṛddha, adding an independent grant | The analyzed lexical pair, with the whole mālādi enumeration | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactMala : RuleExact "6.2.88" (applyPitch .initial false (withHead mala "prastha"))
    (Assign .initial Mala) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [withHead,mala,Mala,and_comm]),
    ⟨readAt garland .initial,by decide⟩,
    ⟨readAt {pair "dākṣi" 1 "prastha" 1 with vrddha := true} .initial,by decide⟩⟩

example : options .initial false prastha garland = [] ∧
    options .initial false (withHead mala "prastha") garland =
      [[.high,.low,.low,.low]] := by decide

/-- Lexical mahat includes the compositional mahā-. Non-northern
includes the central region, as Nyāsa emphasizes. -/
def city : Gate := fun b =>
  b.y.key == "nagara" && b.region != .north && !["mahat","nava"].contains b.x.key

-- coverage: 6.2.89 | exactCity | Give first-vowel udātta before nagara in non-northern places except after mahat and nava.
-- reading: 6.2.89 | exactCity | Kāśikā with Nyāsa on central as well as eastern places | Lexical members before allomorphy and territory of the city | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.2.89.htm
theorem exactCity : RuleExact "6.2.89" (applyPitch .initial false city)
    (Assign .initial (fun b => b.y.key = "nagara" ∧ b.region ≠ .north ∧
      b.x.key ≠ "mahat" ∧ b.x.key ≠ "nava")) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [city,and_assoc]),
    ⟨readAt (pair "virāṭ" 1 "nagara" 2) .initial,by decide⟩,
    ⟨readAt (pair "mahat" 1 "nagara" 2) .initial,by decide⟩⟩

/-! ## Final vowel of the first member

From 92 onward in this group, final refers to the last vowel of
the first member. A phrase expressing a quality differs from one
expressing the material used throughout. A specific age expressed
in apposition to kumārī differs from mere maidenhood.
At 96 we place the underlying udātta. The glide, contracted vowel
and possible svarita of a later junction have separate rules. -/

def allQuality : Gate := fun b =>
  (b.x.key,b.sense,b.whole) == ("sarva",LexSense.quality,true)

private def allWhite :=
  {pair "sarva" 1 "śveta" 1 with sense := .quality,whole := true}

-- coverage: 6.2.93 | exactEntirety | Put udātta on the final vowel of sarva when it expresses a quality throughout the bearer.
-- reading: 6.2.93 | exactEntirety | Kāśikā excludes a mere material description and a relative comparison | First lexeme, quality or other predication, and scope over the bearer | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactEntirety : RuleExact "6.2.93" (applyPitch .final false allQuality)
    (Assign .final (fun b => b.x.key = "sarva" ∧ b.sense = .quality ∧ b.whole = true)) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [allQuality]),
    ⟨⟨allWhite,[.low,.high,.low,.low]⟩,by decide⟩,
    ⟨readAt {allWhite with whole := false} .final,by decide⟩⟩

def namedGroup : Gate := fun b => b.named && endsWith ["giri","nikāya"] b

-- coverage: 6.2.94 | exactMountain | In a name ending in giri or nikāya accent the final vowel of the first member.
-- reading: 6.2.94 | exactMountain | Kāśikā requires a conventional name for either second member | Naming of the whole, lexical head and member vowel sequences | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactMountain : RuleExact "6.2.94" (applyPitch .final false namedGroup)
    (Assign .final (fun b => b.named = true ∧ (b.y.key = "giri" ∨ b.y.key = "nikāya"))) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [namedGroup,endsWith]),
    ⟨readAt {pair "añjanā" 2 "giri" 1 with named := true} .final,by decide⟩,
    ⟨readAt (pair "parama" 2 "giri" 1) .final,by decide⟩⟩

def kumari : Gate := fun b =>
  (b.y.key,b.sense) == ("kumārī",LexSense.age)

-- coverage: 6.2.95 | exactAge | Before kumārī accent the last vowel of the first member if an age is expressed.
-- reading: 6.2.95 | exactAge | Kāśikā requires a specific age such as that expressed by vṛddha, beyond the meaning of kumārī itself | Age sense of the compound, second lexeme and vowel sequences | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactAge : RuleExact "6.2.95" (applyPitch .final false kumari)
    (Assign .final (fun b => b.y.key = "kumārī" ∧ b.sense = .age)) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [kumari]),
    ⟨readAt {pair "vṛddha" 1 "kumārī" 2 with form := .karmadharaya,sense := .age} .final,by decide⟩,
    ⟨readAt (pair "parama" 2 "kumārī" 2) .final,by decide⟩⟩

def mixed : Gate := fun b => b.sense == .mixture && b.y.key == "udaka"

-- coverage: 6.2.96 | exactWater | Give final udātta to the first member before udaka when the compound denotes mixed water.
-- reading: 6.2.96 | exactWater | Kāśikā treats akevala as admixture, before the possible post-contraction svarita of 8.2.6 | Uncontracted members and mixture denotation | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactWater : RuleExact "6.2.96" (applyPitch .final false mixed)
    (Assign .final (fun b => b.y.key = "udaka" ∧ b.sense = .mixture)) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [mixed,and_comm]),
    ⟨⟨{pair "guḍa" 1 "udaka" 2 with sense := .mixture},
       [.low,.high,.low,.low,.low]⟩,by decide⟩,
    ⟨readAt (pair "śīta" 1 "udaka" 2) .final,by decide⟩⟩

def rite : Gate := fun b => b.dviguHead && b.sense == .rite

-- coverage: 6.2.97 | exactRite | When the compound denotes a sacrifice and the second constituent is a dvigu, accent the first member finally.
-- reading: 6.2.97 | exactRite | Kāśikā takes dvigu as the internal analysis of the right member, with kratu applying to the whole | Right compound classification, sacrificial denotation and pitch slots | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactRite : RuleExact "6.2.97" (applyPitch .final false rite)
    (Assign .final (fun b => b.sense = .rite ∧ b.dviguHead = true)) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [rite,and_comm]),
    ⟨readAt {pair "caraka" 2 "trirātra" 2 with dviguHead := true,sense := .rite} .final,by decide⟩,
    ⟨readAt {pair "bilva" 1 "saptarātra" 3 with dviguHead := true} .final,by decide⟩⟩

def assembly : Gate := fun b =>
  (b.y.key,b.gender,b.genderSource) == ("sabhā",Gender.neuter,GenderSource.prescribed)

private def hall :=
  {pair "gopāla" 2 "sabhā" 1 with gender := .neuter,genderSource := .prescribed}

-- coverage: 6.2.98 | exactHall | Before sabhā accent the first member finally if the compound has specifically prescribed neuter gender.
-- reading: 6.2.98 | exactHall | Kāśikā excludes neuter merely imposed by agreement with an external referent | Underlying sabhā before shortening, gender and the source of that gender | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactHall : RuleExact "6.2.98" (applyPitch .final false assembly)
    (Assign .final (fun b => b.y.key = "sabhā" ∧ b.gender = .neuter ∧
      b.genderSource = .prescribed)) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [assembly]),
    ⟨readAt hall .final,by decide⟩,
    ⟨readAt {hall with genderSource := .concord} .final,by decide⟩⟩


/-! ### Pura

For 100, components is the analyzed sequence of submembers of the
left constituent when it is itself complex. The empty list denotes
a simple constituent. In ariṣṭa-śrita-pura the trigger is ariṣṭa,
while the position selected is the last vowel of ariṣṭa-śrita.
The inhibition in 101 acts on the eastern proposal from 99. Its
result is the independently available earlier contour, normally
final udātta of the whole word. -/

def eastern : Gate := fun b => (b.region,b.y.key) == (Region.east,"pura")

private def forehead := {pair "lalāṭa" 2 "pura" 1 with region := .east}

-- coverage: 6.2.99 | exactEastern | In an eastern place name with pura propose udātta on the final vowel of the first member.
-- reading: 6.2.99 | exactEastern | Kāśikā on eastern territory before the specific veto of 101 | Place's region, lexical head and member vowel sequences | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactEastern : RuleExact "6.2.99" (applyPitch .final false eastern)
    (Assign .final (fun b => b.region = .east ∧ b.y.key = "pura")) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [eastern]),
    ⟨readAt forehead .final,by decide⟩,
    ⟨readAt {forehead with region := .north} .final,by decide⟩⟩

def start (b : Boundary) := b.components.head?.getD b.x.key

def specialPura : Gate := fun b =>
  b.y.key == "pura" && ["ariṣṭa","gauḍa"].contains (start b)

def Starts (b : Boundary) (key : String) :=
  (b.components = [] ∧ b.x.key = key) ∨ ∃ rest, b.components = key :: rest

def SpecialPura : Condition := fun b =>
  b.y.key = "pura" ∧ (Starts b "ariṣṭa" ∨ Starts b "gauḍa")

theorem start_iff (b : Boundary) (k : String) : start b = k ↔ Starts b k := by
  cases h : b.components <;> simp [start,Starts,h]

private def sheltered :=
  {pair "ariṣṭaśrita" 4 "pura" 1 with components := ["ariṣṭa","śrita"]}

-- coverage: 6.2.100 | exactBeginning | Before pura accent the first member finally whenever it begins with ariṣṭa or gauḍa, including a complex first member.
-- reading: 6.2.100 | exactBeginning | Kāśikā and Nyāsa on pūrva referring to an initial component independently of the eastern restriction | First member's morphological segmentation, right lexeme and vowel sequences | https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.2.100.htm
theorem exactBeginning : RuleExact "6.2.100" (applyPitch .final false specialPura)
    (Assign .final SpecialPura) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [specialPura,SpecialPura,start_iff]),
    ⟨⟨sheltered,[.low,.low,.low,.low,.high,.low,.low]⟩,by decide⟩,
    ⟨readAt {pair "śritāriṣṭa" 3 "pura" 1 with components := ["śrita","ariṣṭa"]} .final,by decide⟩⟩

def barred : Gate := fun b =>
  ["hāstina","phalaka","mārdeya"].contains b.x.key

def Barred : Condition := fun b =>
  b.x.key = "hāstina" ∨ b.x.key = "phalaka" ∨ b.x.key = "mārdeya"

def inhibit (q : Query) :=
  let earlierOffers := options .final false eastern q.b
  if barred q.b && !earlierOffers.isEmpty then q.tones == score q.b .earlier else false

def Inhibited (q : Query) :=
  q.b.y.key = "pura" ∧ q.b.region = .east ∧ Barred q.b ∧ Realizes .earlier q.b q.tones

private def hastina := {pair "hāstina" 2 "pura" 1 with region := .east}

-- coverage: 6.2.101 | exactInhibition | Block the eastern pura proposal on hāstina, phalaka and mārdeya, returning the prior contour.
-- reading: 6.2.101 | exactInhibition | Kāśikā restricts this prohibition to the environment of 99 | Source lexeme, territory, right lexeme and background pitches before 99 | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactInhibition : RuleExact "6.2.101" inhibit Inhibited := by
  refine ⟨?_,⟨readAt hastina .earlier,by decide⟩,
    ⟨readAt hastina .final,by decide⟩⟩
  intro q
  have ne : (options .final false eastern q.b).isEmpty = false ↔
      q.b.region = .east ∧ q.b.y.key = "pura" := by
    by_cases h : q.b.region = .east <;> by_cases e : q.b.y.key = "pura" <;>
      simp [options,eastern,h,e]
  simp [inhibit,Inhibited,realizes_iff,ne,barred,Barred,and_assoc,and_comm,and_left_comm]

def easternOutcome (q : Query) :=
  if barred q.b then inhibit q else applyPitch .final false eastern q

theorem eastern_outcome (q : Query) :
    easternOutcome q = true ↔
    q.b.region = .east ∧ q.b.y.key = "pura" ∧
      ((Barred q.b ∧ Realizes .earlier q.b q.tones) ∨
       (¬Barred q.b ∧ Realizes .final q.b q.tones)) := by
  have h : barred q.b = true ↔ Barred q.b := by simp [barred,Barred]
  by_cases e : Barred q.b <;>
    simp [easternOutcome,h,e,exactInhibition.iff_spec,exactEastern.iff_spec,
      Assign,Inhibited,and_assoc,and_left_comm]

example : easternOutcome (readAt hastina .earlier) ∧
    ¬ easternOutcome (readAt hastina .final) ∧
    easternOutcome (readAt forehead .final) := by decide

-- coverage: 6.2.102 | exactHole | Accent the final vowel of kusūla, kūpa, kumbha or śālā before bila.
-- reading: 6.2.102 | exactHole | Kāśikā uses śālā and ends the place-name conditions | Both lexical keys and constituent vowel sequences | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactHole : RuleExact "6.2.102"
    (applyPitch .final false (withHead ["kusūla","kūpa","kumbha","śālā"] "bila"))
    (Assign .final (fun b => b.y.key = "bila" ∧
      (b.x.key = "kusūla" ∨ b.x.key = "kūpa" ∨ b.x.key = "kumbha" ∨ b.x.key = "śālā"))) := by
  exact ⟨assign_iff _ _ _ (by intros; simp [withHead,and_comm]),
    ⟨readAt (pair "śālā" 1 "bila" 1) .final,by decide⟩,
    ⟨readAt (pair "sarpa" 1 "bila" 1) .final,by decide⟩⟩

end Panini.Certified.CompoundPitch
