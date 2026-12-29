import Std

/-!
# 8.1.27–46 • Pada accent in a restricted phrase

Source text: https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt
Readings follow the Kāśikāvṛtti ad loc., indexed by https://samagra.sanskritlibrary.org/kasika.html
and reproduced at https://sanskritvidya.com/panini/8/1/27 through /46.
For the inherited whole-word operation see https://sanskritdictionary.com/panini/8-1-28 .

An input is a parsed fragment with one head, at most one syntactically connected
expression (yukta), its sense in the utterance, the intervening words, and the
head's independent syllable accents. We compute the possible accents of this head
under this group of rules. No sandhi, generation of intrinsic accents, inference
of a discourse reading, second competing particle or later overriding rule is
modeled. The inherited pāda-initial exclusion can be supplied independently of
the preceding text. The abbreviation luṭ denotes the periphrastic future,
lṛṭ the simple future.
-/

namespace Panini.Batch.B183

inductive Tone where
  | udatta | anudatta | svarita
  deriving DecidableEq, Repr

abbrev Contour := List Tone

def nighata (xs : Contour) : Contour := List.replicate xs.length .anudatta

inductive Treatment where
  | retain | lower | either
  deriving DecidableEq, Repr

/-- Each output represents one derivation. Two derivations can agree in pitch. -/
def realize (t : Treatment) (xs : Contour) : List Contour :=
  match t with
  | .retain => [xs]
  | .lower => [nighata xs]
  | .either => [xs, nighata xs]

inductive Tense where
  | lut | lrt | other
  deriving DecidableEq, Repr

inductive Head where
  | finite (t : Tense)
  | nominal (stem : String)
  deriving DecidableEq, Repr

/-- Categorization of the intervening padas relative to the target verb. -/
inductive Pada where
  | finite | ordinary | upasarga | negation
  deriving BEq, DecidableEq, Repr

inductive Link where
  | none
  | before (form : String)
  | after (form : String)
  deriving DecidableEq, Repr

inductive Sense where
  | neutral | contempt | repetition | reproachfulReply
  | question | actionQuestion | objectQuestion
  | agreeable | adverse | praise | haste | seekPermission | mockery
  deriving BEq, DecidableEq, Repr

/-- The gap is in nearest-first order. With no preceding cue it lists preceding
padas. A postposed cue is taken as immediately following the head. -/
structure Frame where
  link : Link
  gap : List Pada
  sense : Sense
  initial : Bool := false
  deriving Repr

/-- Paśya, paśyata and the final words of the ehi expressions are finite. -/
def previous (f : Frame) : Option Pada :=
  match f.gap with
  | p :: _ => some p
  | [] =>
    match f.link with
    | .before w =>
      if ["पश्य", "पश्यत", "एहि मन्ये", "एहि मन्यसे"].contains w
      then some .finite else some .ordinary
    | _ => none

/-- The nonoptional members as listed in the Kāśikā at
https://sanskritvidya.com/panini/8/1/27 . Other recensions of the gaṇa
may contain additional items or spelling variants. -/
def gotraMembers : List String :=
  ["गोत्र", "ब्रुव", "प्रवचन", "प्रहसन", "प्रकथन", "प्रत्ययन",
   "प्रचक्षण", "प्राय", "विचक्षण", "अवचक्षण", "स्वाध्याय", "भूयिष्ठ"]

/-- Separate vikalpa for nāma in this gaṇa. -/
def nominalTreatment (f : Frame) (stem : String) : Treatment :=
  if previous f == some .finite && (f.sense == .contempt || f.sense == .repetition) then
    if gotraMembers.contains stem then .lower
    else if stem == "नाम" then .either else .retain
  else .retain

/-- These are underlying particle forms. The last ṇ of चण् distinguishes
conditional ca from ordinary coordination. -/
def particles : List String :=
  ["यत्", "यदि", "हन्त", "कुवित्", "नेत्", "चेत्", "चण्", "कच्चित्", "यत्र"]

def degreeWords : List String := ["यावत्", "यथा"]

def praiseWords : List String := ["तु", "पश्य", "पश्यत", "अह"]

/-- Restrict to one intervening preverb for 8.1.38. -/
def closeEnough : List Pada → Bool
  | [] | [.upasarga] => true
  | _ => false

/-- In the restricted question frame all verbal prefixes and negatives are
inside the gap. With omitted kim its interrogative sense is supplied.
Kāśikā and Siddhāntakaumudī ad 8.1.43–45 distinguish categorical retention
for nanu in a request and overt kim in an eligible question from optional
retention for silent kim. We consider just the directly questioned verb.
See https://sanskritvidya.com/panini/8/1/44 and https://sanskritvidya.com/panini/8/1/45 . -/
def kimTreatment (f : Frame) (spoken : Bool) : Treatment :=
  if f.sense == .actionQuestion then
    if f.gap.contains .upasarga || f.gap.contains .negation then .lower
    else if spoken then .retain else .either
  else .lower

/-- Restrictions on nighāta for an otherwise eligible finite form.
Only yāvat, yathā and the postposed kaccit of the Siddhāntakaumudī
(https://sanskritvidya.com/panini/8/1/30) are modeled on the right. -/
def verbalTreatment (f : Frame) (t : Tense) : Treatment :=
  match f.link with
  | .none => kimTreatment f false
  | .after w => if degreeWords.contains w || w == "कच्चित्" then .retain else .lower
  | .before w =>
    if particles.contains w then .retain
    else if w == "नह" && f.sense == .reproachfulReply then .retain
    else if w == "सत्यम्" &&
      [.question, .actionQuestion, .objectQuestion].contains f.sense then .retain
    else if (w == "अङ्ग" || w == "हि") && f.sense == .agreeable then .retain
    else if degreeWords.contains w then
      if f.sense == .praise && closeEnough f.gap then .lower else .retain
    else if praiseWords.contains w && f.sense == .praise then .retain
    else if w == "अहो" then if f.sense == .praise then .retain else .either
    else if w == "पुरा" && f.sense == .haste then .either
    else if w == "ननु" && f.sense == .seekPermission then .retain
    else if w == "किम्" then kimTreatment f true
    else if w == "एहि मन्ये" && f.sense == .mockery && decide (t = .lrt) then .retain
    else .lower

def select (f : Frame) (head : Head) : Treatment :=
  if f.initial then .retain else
  match head with
  | .nominal stem => nominalTreatment f stem
  | .finite .lut => .retain
  | .finite t =>
    match previous f with
    | none | some .finite => .retain
    | _ => verbalTreatment f t

def outcomes (f : Frame) (head : Head) (xs : Contour) : List Contour :=
  realize (select f head) xs

/-- Short form for ordinary finite targets with a preceding linked word. -/
def following (word : String) (s : Sense) (gap : List Pada) (xs : Contour) :=
  outcomes {link := .before word, sense := s, gap := gap} (.finite .other) xs

theorem preserveLength (f : Frame) (h : Head) (x y : Contour)
    (hy : y ∈ outcomes f h x) :
    y.length = x.length ∧ (y = x ∨ ∀ a ∈ y, a = Tone.anudatta) := by
  unfold outcomes at hy
  cases hSel : select f h <;> simp [hSel, realize] at hy
  · subst y
    simp
  · subst y
    simp [nighata]
  · rcases hy with rfl | rfl <;> simp [nighata]

theorem initialExcluded (f : Frame) (h : Head) (x : Contour) :
    outcomes { f with initial := true } h x = [x] := rfl

/-- A changed finite target must have had a nonfinite predecessor. This
also covers every optional branch and every specialized construction. -/
theorem changedFinite (f : Frame) (t : Tense) (x y : Contour)
    (hy : y ∈ outcomes f (.finite t) x) (hne : y ≠ x) :
    f.initial = false ∧ t ≠ .lut ∧ ∃ p, previous f = some p ∧ p ≠ .finite := by
  have hchange : select f (.finite t) ≠ .retain := by
    intro h
    simp [outcomes, h, realize, hne] at hy
  cases hi : f.initial
  · refine ⟨rfl, ?_, ?_⟩
    · intro ht
      simp [select, hi, ht] at hchange
    · cases hp : previous f with
      | none => cases t <;> simp [select, hi, hp] at hchange
      | some p =>
        refine ⟨p, rfl, ?_⟩
        intro heq
        subst p
        cases t <;> simp [select, hi, hp] at hchange
  · simp [select, hi] at hchange

def unlinked (gap : List Pada) (sense : Sense := .neutral) : Frame :=
  {link := .none, gap, sense}

theorem gotraClass (stem : String) (h : stem ∈ gotraMembers) (x : Contour)
    (ps : List Pada) :
    outcomes (unlinked (.finite :: ps) .contempt) (.nominal stem) x = [nighata x] ∧
    outcomes (unlinked (.finite :: ps) .repetition) (.nominal stem) x = [nighata x] := by
  have hm : gotraMembers.contains stem = true := List.contains_iff_mem.mpr h
  constructor <;>
    change realize (if gotraMembers.contains stem then .lower
      else if stem == "नाम" then .either else .retain) x = _ <;>
    rw [hm] <;> rfl

-- coverage: 8.1.27 | gotraAfterFinite | Contempt and repetition for gotra and bruva, optional nama, with lexical and syntactic controls
theorem gotraAfterFinite (x : Contour) :
    outcomes (unlinked [.finite] .contempt) (.nominal "गोत्र") x = [nighata x] ∧
    outcomes (unlinked [.finite, .finite] .repetition) (.nominal "ब्रुव") x = [nighata x] ∧
    outcomes (unlinked [.finite] .contempt) (.nominal "नाम") x = [x, nighata x] ∧
    outcomes (unlinked [.ordinary] .contempt) (.nominal "गोत्र") x = [x] ∧
    outcomes (unlinked [.finite]) (.nominal "गोत्र") x = [x] ∧
    outcomes (unlinked [.finite] .repetition) (.nominal "पाप") x = [x] := by
  repeat' first | constructor | rfl

-- coverage: 8.1.28 | finiteDefault | Whole-word nighata for ordinary finite targets after nonfinite padas with no special cue
theorem finiteDefault (x : Contour) (ps : List Pada) (p : Pada) :
    outcomes (unlinked (p :: ps)) (.finite .other) x =
      (if p = .finite then [x] else [nighata x]) ∧
    outcomes (unlinked []) (.finite .other) x = [x] := by
  cases p <;> exact ⟨rfl, rfl⟩

-- coverage: 8.1.29 | periphrasticFuture | Luṭ is exempt in every frame, in contrast to unmarked lṛṭ
theorem periphrasticFuture (f : Frame) (x : Contour) :
    outcomes f (.finite .lut) x = [x] ∧
    outcomes (unlinked [.ordinary]) (.finite .lrt) x = [nighata x] := by
  constructor
  · cases f with
    | mk link gap sense initial => cases initial <;> rfl
  · rfl

-- coverage: 8.1.30 | particleLink | Nine linked particles protect a nonadjacent verb, excluding homonymous ordinary ca from this rule
theorem particleLink (x : Contour) (ps : List Pada) :
    particles.map (fun w => following w .neutral (.ordinary :: ps) x) =
      List.replicate 9 [x] ∧
    outcomes {link := .after "कच्चित्", gap := [.ordinary], sense := .question}
      (.finite .other) x = [x] ∧
    following "च" .neutral (.ordinary :: ps) x = [nighata x] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 8.1.31 | nahaReply | Naha in a renewed reproachful reply versus plain negation
theorem nahaReply (x : Contour) :
    following "नह" .reproachfulReply [] x = [x] ∧
    following "नह" .neutral [.ordinary] x = [nighata x] := ⟨rfl, rfl⟩

-- coverage: 8.1.32 | satyamQuestion | Satyam used interrogatively versus declaratively
theorem satyamQuestion (x : Contour) :
    following "सत्यम्" .question [] x = [x] ∧
    following "सत्यम्" .neutral [] x = [nighata x] := ⟨rfl, rfl⟩

-- coverage: 8.1.33 | angaContrast | Anga in agreeable and contrary contexts
theorem angaContrast (x : Contour) :
    following "अङ्ग" .agreeable [] x = [x] ∧
    following "अङ्ग" .adverse [] x = [nighata x] := ⟨rfl, rfl⟩

-- coverage: 8.1.34 | hiContrast | Hi inherits the same apratilomya condition in ordinary single-verb clauses
theorem hiContrast (x : Contour) :
    following "हि" .agreeable [] x = [x] ∧
    following "हि" .adverse [] x = [nighata x] := ⟨rfl, rfl⟩

/-- For Vedic dependent pairs only, enumerate the two scopes of accent
retention attested with hi. Both verbs are related to the particle. The
short scope uses the default lowering calculation for the second verb.
Kāśikā and Padamañjarī ad 8.1.35, https://sanskritvidya.com/panini/8/1/35 ,
contrast the pair beginning udajayat with vadati … vipunāti. Which of the
two scopes is attested for a particular verse is outside this calculation.
The empty list means this *paired* construction is outside its domain. -/
def correlatedHi (vedic dependent : Bool) (x y : Contour) : List (Contour × Contour) :=
  if vedic && dependent then
    let short := outcomes (unlinked [.upasarga, .ordinary]) (.finite .other) y
    let extended := following "हि" .agreeable [.upasarga, .ordinary] y
    (following "हि" .agreeable [.ordinary] x).flatMap fun a =>
      (short ++ extended).map fun b => (a, b)
  else []

-- coverage: 8.1.35 | correlatedScopes | Two attested scopes of hi for a Vedic pair of dependent verbs, with the first always protected
theorem correlatedScopes (x y : Contour) (vedic dependent : Bool) :
    correlatedHi vedic dependent x y =
      if vedic && dependent then [(x, nighata y), (x, y)] else [] := by
  cases vedic <;> cases dependent <;> rfl

-- coverage: 8.1.36 | degreeScope | Connected yavat and yatha in either position outside praise
theorem degreeScope (w : String) (hw : w ∈ degreeWords) (x : Contour) :
    following w .neutral [] x = [x] ∧
    outcomes {link := .after w, gap := [.ordinary], sense := .neutral} (.finite .other) x = [x] := by
  simp [degreeWords] at hw
  rcases hw with rfl | rfl <;> exact ⟨rfl, rfl⟩

-- coverage: 8.1.37 | immediatePraise | In praise both degree words restore lowering in contact but not with an ordinary word intervening
theorem immediatePraise (w : String) (hw : w ∈ degreeWords) (x : Contour)
    (ps : List Pada) :
    following w .praise [] x = [nighata x] ∧
    following w .praise (.ordinary :: ps) x = [x] := by
  simp [degreeWords] at hw
  rcases hw with rfl | rfl <;> exact ⟨rfl, rfl⟩

-- coverage: 8.1.38 | preverbDistance | One intervening upasarga is transparent in praise, unlike a prefix plus another word
theorem preverbDistance (w : String) (hw : w ∈ degreeWords) (x : Contour)
    (ps : List Pada) :
    following w .praise [.upasarga] x = [nighata x] ∧
    following w .praise (.upasarga :: .ordinary :: ps) x = [x] ∧
    following w .neutral [.upasarga] x = [x] := by
  simp [degreeWords] at hw
  rcases hw with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

-- coverage: 8.1.39 | fourPraiseWords | Tu, pasya, pasyata and aha with an intervening nominal protect only in praise
theorem fourPraiseWords (w : String) (hw : w ∈ praiseWords) (x : Contour)
    (ps : List Pada) :
    following w .praise (.ordinary :: ps) x = [x] ∧
    following w .neutral (.ordinary :: ps) x = [nighata x] := by
  simp [praiseWords] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

-- coverage: 8.1.40 | ahoPraise | Praise with aho protects across an ordinary intervening word as well as in contact
theorem ahoPraise (x : Contour) (ps : List Pada) :
    following "अहो" .praise (.ordinary :: ps) x = [x] ∧
    following "अहो" .praise [] x = [x] := ⟨rfl, rfl⟩

-- coverage: 8.1.41 | ahoRemainder | Non-praising aho allows either accent result, unlike aha in the same context
theorem ahoRemainder (s : Sense) (hs : s ≠ .praise) (x : Contour) :
    following "अहो" s [.ordinary] x = [x, nighata x] ∧
    following "अह" s [.ordinary] x = [nighata x] := by
  cases s <;> first | exact ⟨rfl, rfl⟩ | exact False.elim (hs rfl)

-- coverage: 8.1.42 | puraHaste | Optionality with pura expressing haste versus a plain temporal use
theorem puraHaste (x : Contour) :
    following "पुरा" .haste [] x = [x, nighata x] ∧
    following "पुरा" .neutral [] x = [nighata x] := ⟨rfl, rfl⟩

-- coverage: 8.1.43 | nanuRequest | Nanu seeking permission retains accent, unlike nanu in a reply
theorem nanuRequest (x : Contour) :
    following "ननु" .seekPermission [] x = [x] ∧
    following "ननु" .neutral [] x = [nighata x] := ⟨rfl, rfl⟩

-- coverage: 8.1.44 | spokenKim | Overt kim in an action question checks prefixes and negation throughout the gap, excluding object questions
theorem spokenKim (x : Contour) (ps : List Pada) :
    following "किम्" .actionQuestion (.ordinary :: ps) x =
      (if ps.contains .upasarga || ps.contains .negation then [nighata x] else [x]) ∧
    following "किम्" .objectQuestion (.ordinary :: ps) x = [nighata x] ∧
    following "किम्" .contempt [] x = [nighata x] := by
  refine ⟨?_, rfl, rfl⟩
  change realize (if ps.contains .upasarga || ps.contains .negation then .lower else .retain) x = _
  split <;> rfl

-- coverage: 8.1.45 | silentKim | An understood action question with no spoken kim offers both readings under the same two exclusions
theorem silentKim (x : Contour) (ps : List Pada) :
    outcomes (unlinked (.ordinary :: ps) .actionQuestion) (.finite .other) x =
      (if ps.contains .upasarga || ps.contains .negation then [nighata x] else [x, nighata x]) ∧
    outcomes (unlinked (.ordinary :: ps) .objectQuestion) (.finite .other) x = [nighata x] := by
  refine ⟨?_, rfl⟩
  change realize (if ps.contains .upasarga || ps.contains .negation then .lower else .either) x = _
  split <;> rfl

/-- Tests with actual immediately preverbal obstacles, as in the commentary. -/
theorem kimBlocked (x : Contour) :
    following "किम्" .actionQuestion [.upasarga, .ordinary] x = [nighata x] ∧
    following "किम्" .actionQuestion [.negation, .ordinary] x = [nighata x] ∧
    outcomes (unlinked [.upasarga, .ordinary] .actionQuestion) (.finite .other) x = [nighata x] ∧
    outcomes (unlinked [.negation, .ordinary] .actionQuestion) (.finite .other) x = [nighata x] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Ehi manye and ehi manyase are supplied as expressions. Person assignment
(1.4.106) and the general motion-verb rule (8.1.51) are outside the model.
Compare https://sanskritvidya.com/panini/8/1/46 . -/
def ehi (w : String) (s : Sense) (ps : List Pada) : Frame :=
  {link := .before w, gap := .ordinary :: ps, sense := s}

-- coverage: 8.1.46 | ehiManye | A separated simple future retains accent in the mocking ehi manye construction with tense and sense controls
theorem ehiManye (x : Contour) (ps : List Pada) :
    outcomes (ehi "एहि मन्ये" .mockery ps) (.finite .lrt) x = [x] ∧
    outcomes (ehi "एहि मन्ये" .neutral ps) (.finite .lrt) x = [nighata x] ∧
    outcomes (ehi "एहि मन्यसे" .neutral ps) (.finite .lrt) x = [nighata x] ∧
    outcomes (ehi "एहि मन्ये" .mockery ps) (.finite .other) x = [nighata x] :=
  ⟨rfl, rfl, rfl, rfl⟩

end Panini.Batch.B183
