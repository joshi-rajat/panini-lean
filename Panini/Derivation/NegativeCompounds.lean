import Panini.Batch.B008
import Panini.Batch.B022
import Panini.Batch.B023
import Panini.Batch.B055
import Panini.Batch.B061
import Panini.Batch.B132
import Panini.Batch.B136
import Panini.Batch.B141
import Panini.Batch.B147
import Panini.Batch.B175
import Panini.Batch.B187
import Panini.Batch.B200
import Panini.Grammar.Paradigm
import Panini.Grammar.Phonemes

/-!
# Īṣat with and without a kṛt head

The particle meaning 'slightly' in 2.2.7 requires a non-kṛt quality
word. Follow the Nyāsa's lexical analysis
of pīta and the other colour terms. Compare ordinary nañ (2.2.6), for
which this contrast does not block the compound, and īṣat meaning 'easy'
in the separate upapada construction with khal.

Inputs supply the relation and morphological reading, including whether
a homophonous word is underived. We enumerate compound branches only.
Outputs use precomposed IAST and one tone per vowel. Low is unmarked,
before any predictable post-udātta svarita. The final t of īṣat is
pada-final at the compound seam. There is no vowel loss at this seam,
so the pre-sandhi vowel coordinates remain valid.

Sources for the two adjacent rules, lexical contrasts and optional accent
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.6.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.7.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.54.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.223.htm

The two stages of the dental contact
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.39.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.55.htm
-/

namespace Panini.Derivation.NegativeCompounds

open Batch

/-- Admitted initial phones for the samples below. In particular bh
counts as one stop. Exclude contacts requiring a place change, nasal
assimilation or further consonant options. -/
def onset (s : String) : Option Sound :=
  match s.data with
  | 'b' :: 'h' :: _ => some .bh
  | 'p' :: _ => some .p
  | 'k' :: _ => some .k
  | 'g' :: _ => some .g
  | 'v' :: _ => some .v
  | 'u' :: _ => some .u
  | 'r' :: _ => some .r
  | _ => none

/-- For B187 only the contact is needed. Iza is SLP1 for īṣa. -/
def voiced (next : Sound) : B187.Joint :=
  B187.wordVoice {padaEnd := true} ⟨"Iza".toList, 't', [B175.code next]⟩

def dental (next : Sound) : Sound :=
  B200.before .dental ((voiced next).last == 'd') false next

def joined (next : Sound) (head : String) : String :=
  (if dental next = .t then "īṣat" else "īṣad") ++ head

-- coverage: 8.2.39 | dental_eq | The first member has d before testing the following sound.
-- coverage: 8.4.55 | dental_eq | Khar restores t in the dental voicing step.
-- connects: Panini.Batch.B187 | Panini.Batch.B200 | dental_eq | Feed voiced pada-final t to the following-sound test in continuous speech.
theorem dental_eq (next : Sound) :
    (voiced next).last = 'd' ∧
    dental next = if next ∈ decode .kh 13 then .t else .d := by
  refine ⟨rfl, ?_⟩
  by_cases h : next ∈ decode .kh 13
  · rw [if_pos h]
    exact (B200.devoiceBeforeKhar .dental _ _ next h).1
  · unfold dental B200.before
    rw [if_neg h]
    split <;> rfl

theorem joined_width (next : Sound) (head : String) :
    B136.width (joined next head) = 2 + B136.width head := by
  unfold joined
  split <;> simp only [B136.width, String.toList, String.data_append]
  all_goals
    change 1 + (0 + (1 + (0 + B136.countVowels head.data))) = _
    omega

structure Output where
  stem : String
  tones : B132.Pattern
  deriving DecidableEq, Repr

def Output.valid (z : Output) : Prop :=
  z.tones.length = B136.width z.stem ∧ z.tones.count .udatta = 1

/-- This is only the 6.2.54 query. The ordinary sense field disables
the alternative special environments in B136. Bond is immaterial for
this particle, and we make no apposition claim. -/
def marks (p : B022.Members) (form : B022.Form) (bond : B136.Bond) : B136.Readings :=
  B136.variants (B136.ultimate p.1)
    {head := p.2, headKrt := B022.isKrt form, bond := bond}

theorem marks_eq (h : String) (f : B022.Form) (b : B136.Bond) :
    marks ("īṣat", h) f b =
      if B022.isKrt f then [] else [[B136.high 1], [B136.high (1 + B136.width h)]] := by
  have width : B136.width "īṣat" = 2 := by decide
  have keep (f : B022.Form) :
      B136.admitsChoice (B136.ultimate "īṣat")
        {head := h, headKrt := B022.isKrt f, bond := b} = !B022.isKrt f := by
    cases b <;> cases f <;> rfl
  unfold marks
  simp only [B136.variants, keep]
  have idx : 2 + B136.width h - 1 = 1 + B136.width h := by omega
  cases B022.isKrt f <;> simp [B136.ultimate, width, idx]

/-- Emit just the single-udātta patterns. No silent defaults for
an unsupported initial, a vowelless head or a missing accent rule. -/
def paint (s : String) : List B136.Mark → Option Output
  | [⟨i, .udatta⟩] => some ⟨s, B132.acute i (B136.width s - (i + 1))⟩
  | _ => none

def realize (f : B022.Form) (p : B022.Members) : List Output :=
  if B136.width p.2 = 0 then [] else
  match onset p.2 with
  | none => []
  | some x => (marks p f .apposition).filterMap (paint (joined x p.2))

def degree (related : Bool) (h : B022.Nom) : List Output :=
  (B022.modify "īṣat" related (.subanta h)).flatMap (realize h.form)

def permitted (related : Bool) (h : B022.Nom) : Prop :=
  related = true ∧ B022.isKrt h.form = false ∧ h.sense = .qualityAdjective

instance (b : Bool) (h : B022.Nom) : Decidable (permitted b h) := by
  unfold permitted
  infer_instance

def pair (x : Sound) (s : String) : List Output :=
  [⟨joined x s, B132.acute 1 (B136.width s)⟩,
   ⟨joined x s, B132.acute (1 + B136.width s) 0⟩]

-- coverage: 2.2.7 | degree_eq | Exactly a related non-kṛt quality nominal reaches the two accented outputs on an admitted positive-width head.
-- coverage: 6.2.54 | degree_eq | Preservation of īṣat's own final accent alternates with the compound-final peak.
-- coverage: 6.1.223 | degree_eq | Ordinary final udātta supplies the second alternative outside competing accent rules.
-- connects: Panini.Batch.B022 | Panini.Batch.B136 | degree_eq | Transfer both the selected word and its derivation into the optional accent rule.
-- connects: Panini.Batch.B132 | Panini.Batch.B136 | degree_eq | Realize isolated mark positions as two complete pitch patterns.
theorem degree_eq (b : Bool) (h : B022.Nom) (x : Sound) (hx : onset h.stem = some x)
    (hw : 0 < B136.width h.stem) :
    degree b h = if permitted b h then pair x h.stem else [] := by
  by_cases ok : permitted b h
  · have hp : B022.modify "īṣat" b (.subanta h) = [("īṣat", h.stem)] := by
      simp [B022.modify, ok.1, ok.2.1, ok.2.2]
    have hn := Nat.ne_of_gt hw
    have hl : 2 + B136.width h.stem - (1 + B136.width h.stem + 1) = 0 := by omega
    rw [degree, hp, if_pos ok]
    simp [realize, hn, hx, marks_eq, ok.2.1, paint, B136.high, joined_width, hl, pair, Nat.add_sub_cancel_left]
  · have hp : B022.modify "īṣat" b (.subanta h) = [] := by
      exact Decidable.byContradiction fun h' => ok ((B022.degree_modifier h b).mp h')
    simp [degree, hp, ok]

theorem degree_mem (b : Bool) (h : B022.Nom) (z : Output) :
    z ∈ degree b h ↔
      permitted b h ∧ 0 < B136.width h.stem ∧
      ∃ x, onset h.stem = some x ∧ z ∈ pair x h.stem := by
  by_cases hw : 0 < B136.width h.stem
  · cases hx : onset h.stem with
    | none =>
      simp [hx, degree, B022.modify]
      rintro _ _ _ _ _ rfl rfl
      simp [realize, hx]
    | some x =>
      rw [degree_eq b h x hx hw]
      split <;> simp_all
  · have he : B136.width h.stem = 0 := by omega
    simp [degree, B022.modify, he]
    rintro _ _ _ _ _ rfl rfl
    simp [realize, he]

theorem valid_degree (b : Bool) (h : B022.Nom) (z : Output)
    (hz : z ∈ degree b h) :
    z.valid ∧ (z.tones.idxOf .udatta = 1 ∨
      z.tones.idxOf .udatta + 1 = z.tones.length) := by
  obtain ⟨_, _, x, _, hp⟩ := (degree_mem _ _ _).mp hz
  simp [pair] at hp
  rcases hp with rfl | rfl <;>
    simp [Output.valid, joined_width, (B132.one_peak _ _).1,
      (B132.one_peak _ _).2.1, (B132.one_peak _ _).2.2] <;> omega

/-- The two alternatives collapse to a single spelling if pitch is
ignored. They cannot be counted as one accented output. -/
theorem collapse (b : Bool) (h : B022.Nom) (x : Sound) (hx : onset h.stem = some x)
    (hw : 0 < B136.width h.stem) (ok : permitted b h) :
    (degree b h).Nodup ∧
    (degree b h).map Output.stem = [joined x h.stem, joined x h.stem] := by
  have ne : B132.acute 1 (B136.width h.stem) ≠ B132.acute (1+B136.width h.stem) 0 :=
    B132.different_sites (by omega)
  rw [degree_eq _ _ _ hx hw, if_pos ok]
  simp [pair, ne]

/-! ## A diagnostic with nañ

Here the keys use only p, r and u as initials. These have the same
IAST and SLP1 code. The B147 operation reads only the first character
of an ordinary host. Everything else, including ī in pīta, is opaque.
Keep the position of nuṭ visible as part of the second member.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.73.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.74.htm
-/

def deny (b : Bool) (h : B022.Nom) : List B022.Members :=
  (B022.modify "nañ" b (.subanta h)).flatMap fun p =>
    if p.2.data.head? ∈ [some 'p', some 'r', some 'u'] then B147.negative p.2 .ordinary
    else []

theorem irrespective_of_derivation (b : Bool) (h : B022.Nom) (f : B022.Form) :
    deny b {h with form := f} = deny b h := by
  cases b <;> rfl

inductive Ambiguous where
  | pita | rakta | unnata
  deriving DecidableEq, Repr

def Ambiguous.key : Ambiguous → String
  | .pita => "pīta" | .rakta => "rakta" | .unnata => "unnata"

def Ambiguous.host (x : Ambiguous) (f : B022.Form) : B022.Nom :=
  ⟨x.key, 0, f, .qualityAdjective⟩

-- coverage: 2.2.6 | homophones | Both morphological analyses allow ordinary nañ but only the underived one admits degree compounding.
-- coverage: 6.3.73 | homophones | Ordinary nañ retains only a as its first member across these six analyses.
-- coverage: 6.3.74 | homophones | Only the vowel-initial unnata gets nuṭ on the second member here.
-- connects: Panini.Batch.B022 | Panini.Batch.B147 | homophones | Distinct analyses have the same segmented nañ result but differ in eligibility for īṣat.
theorem homophones (x : Ambiguous) :
    deny true (x.host .simple) =
      [("a", if x = .unnata then "n" ++ x.key else x.key)] ∧
    deny true (x.host .kta) = deny true (x.host .simple) ∧
    (degree true (x.host .simple)).length = 2 ∧ degree true (x.host .kta) = [] := by
  cases x <;> decide

/-- No classifier using the spelling and the full segmented negative
result can recover the degree license for both analyses. -/
theorem insufficient (x : Ambiguous) (f : String → List B022.Members → Bool) :
    ¬ ∀ k ∈ [B022.Form.simple, .kta],
      (f x.key (deny true (x.host k)) = true ↔ degree true (x.host k) ≠ []) := by
  intro h
  obtain ⟨_, same, two, blocked⟩ := homophones x
  have yes := h .simple (by simp)
  have no := h .kta (by simp)
  rw [same, blocked] at no
  exact (no.mp (yes.mpr (by intro e; simp [e] at two))) rfl

/-- Gārgya demonstrates why the accent query must not be run as a
compound license. It is a non-kṛt, but has the class reading here. -/
theorem accent_overgeneration :
    marks ("īṣat", "gārgya") .simple .apposition ≠ [] ∧
    degree true ⟨"gārgya", 0, .simple, .ordinary⟩ = [] ∧
    degree false ⟨"piṅgala", 0, .simple, .qualityAdjective⟩ = [] ∧
    B022.modify "īṣat" true (.finiteVerb "pacati") = [] := by decide

/-! ## The separate upapada construction with khal

Ordinary speech, the simple transitive uses of kṛ, bhuj and bhid, a
single upapada and no other prefix. The Kāśikā cites īṣatkara and
īṣadbhoja under 3.3.126, īṣadbheda under 6.2.54, and īṣatkara with
the retained lit accent under 6.2.139. Khal belongs to the residual
affix class of B141. Its kh is distinct from k and does not block guṇa.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.126.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.70.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.19.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.8.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.193.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.139.htm
-/

def khal : List B008.Phone :=
  [.c (.stop .velar .voicelessAsp), B008.oral .a, .c .l]

def code : B008.Phone → Option Char
  | .c (.stop .velar .voicelessAsp) => some 'K'
  | .v .a .unspecified false => some 'a'
  | .c .l => some 'l'
  | _ => none

/-- Keep the original marker for the accent rule. Expose just the
pronounced residue at the boundary where guṇa applies. -/
def affixData : Option (B175.Affix × String) := do
  let parts := B008.analyse (.affix false false) khal
  let original ← (parts.flatMap B008.Piece.original).mapM code
  let residue ← (parts.flatMap B008.Piece.overt).mapM code
  let c :: cs := residue | none
  return ({kind := .ardha, first := c, rest := cs}, String.mk original)

-- coverage: 1.3.8 | khal_parts | Initial kh is a marker of khal as an ordinary non-taddhita affix.
-- coverage: 1.3.3 | khal_parts | Final l supplies a marker in the same analysis.
-- coverage: 1.3.9 | khal_parts | After deleting both markers the affix is audible as a, with the citation retained separately.
-- connects: Panini.Batch.B008 | Panini.Batch.B175 | khal_parts | The retained a supplies the onset and the vowel of the audible ārdhadhātuka.
theorem khal_parts :
    B008.analyse (.affix false false) khal =
      [.marker (.c (.stop .velar .voicelessAsp)), .kept (B008.oral .a), .marker (.c .l)] ∧
    affixData = some ({kind := .ardha, first := 'a'}, "Kal") := by decide

inductive Root where
  | kr | bhuj | bhid
  deriving DecidableEq, Repr

def Root.slp : Root → String
  | .kr => "kf" | .bhuj => "Buj" | .bhid => "Bid"

def Root.name : Root → String
  | .kr => "kṛ" | .bhuj => "bhuj" | .bhid => "bhid"

def Root.expected : Root → String
  | .kr => "kara" | .bhuj => "bhoja" | .bhid => "bheda"

structure Derivative where
  head : String
  pitch : B141.Accent
  deriving DecidableEq, Repr

def derive (r : Root) : Option Derivative := do
  let (affix, citation) ← affixData
  let base := B175.regular r.slp.data .simple affix
  let head ← Grammar.Phonemes.slpToIAST? (String.mk (base ++ affix.text))
  let k := B132.nuclei (String.mk base) - 1
  let n := B132.nuclei (String.mk affix.text)
  let accent := B132.byMarker k n citation
  let t :: ts := accent | none
  return ⟨head, ⟨t == .udatta, ts.map (· == .udatta)⟩⟩

-- coverage: 7.3.84 | derivative | Derive kar before the overt residue of khal from kṛ.
-- coverage: 7.3.86 | derivative | The short penultimate of bhuj or bhid grades before the same affix.
-- coverage: 6.1.193 | derivative | The deleted final l of khal places udātta on the preceding vowel in all three derivatives.
-- connects: Panini.Batch.B008 | Panini.Batch.B132 | derivative | Preserve lit accent while computing a one-vowel residue.
-- connects: Panini.Batch.B175 | Panini.Grammar.Phonemes | derivative | Render the actual graded root and visible suffix back into IAST.
theorem derivative (r : Root) :
    Grammar.Phonemes.slpToIAST? r.slp = some r.name ∧
    derive r = some ⟨r.expected, B141.initialTwo⟩ := by
  cases r <;> decide

/-- The kṛt has already been formed. Even treating the result as an
adjective cannot admit it into the special īṣat accent alternative. -/
theorem excluded (d : Derivative) (i : Nat) (b : B136.Bond) :
    degree true ⟨d.head, i, .otherKrt, .qualityAdjective⟩ = [] ∧
    marks ("īṣat", d.head) .otherKrt b = [] := by
  rw [marks_eq]
  exact ⟨rfl, rfl⟩

def upapada (d : Derivative) : Option Output := do
  let some (.tatpurusa, .required) := B023.analyze (.upapada .declinableKrt) | none
  let next ← onset d.head
  let accents ← B141.krtAccent ⟨"īṣat", d.head, .upapada, .other, .object, .ordinary⟩
    B141.finalTwo d.pitch
  return ⟨joined next d.head, accents.map (fun high => if high then .udatta else .low)⟩

def easy (related : Bool) (r : Root) (s : B055.Reading) (i : Nat) (role : B061.Role) :
    List Output :=
  let u : B061.Use := { root := r.name, objectId := some i }
  if related ∧ B055.effort "īṣat" s r.name none false false = some .khal ∧
    role ∈ B061.readings u .khalartha then
    ((derive r).bind upapada).toList
  else []

def Root.product : Root → String
  | .kr => "īṣatkara" | .bhuj => "īṣadbhoja" | .bhid => "īṣadbheda"

-- coverage: 3.3.126 | easy_eq | In this three-root sample only the sense of ease with a linked īṣat introduces khal.
-- coverage: 3.4.70 | easy_eq | For a supplied transitive use the khal derivative denotes the object, excluding agent and process.
-- coverage: 2.2.19 | easy_eq | A declinable khal head and its linked upapada pass through the required tatpuruṣa analysis.
-- coverage: 6.2.139 | easy_eq | The upapada compound preserves the derivative's own lit accent, with īṣat low.
-- connects: Panini.Batch.B055 | Panini.Batch.B061 | easy_eq | The lexical meaning and transitive object interpretation jointly select the output.
-- connects: Panini.Batch.B023 | Panini.Batch.B141 | easy_eq | The required upapada compound supplies the right-accent environment.
-- connects: Panini.Batch.B132 | Panini.Batch.B141 | easy_eq | Insert the computed lit peak into the right member with a two-vowel offset.
theorem easy_eq (b : Bool) (r : Root) (s : B055.Reading) (i : Nat) (role : B061.Role) :
    easy b r s i role =
      if b = true ∧ s = .easy ∧ role = .object
      then [⟨r.product, B132.acute 2 1⟩] else [] := by
  have license : B055.effort "īṣat" s r.name none false false = some .khal ↔
      s = .easy := by cases r <;> cases s <;> decide
  have actual : (derive r).bind upapada = some ⟨r.product, B132.acute 2 1⟩ := by
    rw [(derivative r).2]
    cases r <;> decide
  simp [easy, license, actual, B061.readings, B061.nonAgent, B061.addAgent]

/-! ## Recovering the construction

In the optional degree construction the peak is either the second
vowel or the final vowel. In the three khal examples it is neither.
The diagnostic uses both the index and length, so a short quality
word with a third-vowel peak is still classified correctly.
-/

inductive Route where
  | degree | khal
  deriving DecidableEq, Repr

def recover (tones : B132.Pattern) : Route :=
  let peak := tones.idxOf .udatta
  if peak = 1 ∨ peak + 1 = tones.length then .degree else .khal

theorem degree_route {b : Bool} {h : B022.Nom} {z : Output}
    (hz : z ∈ degree b h) : recover z.tones = .degree := by
  exact if_pos (valid_degree _ _ _ hz).2

theorem easy_route {b : Bool} {r : Root} {s : B055.Reading} {i : Nat}
    {role : B061.Role} {z : Output} (hz : z ∈ easy b r s i role) :
    z.valid ∧ recover z.tones = .khal := by
  rw [easy_eq] at hz
  split at hz
  · rw [List.mem_singleton] at hz
    subst z
    unfold Output.valid
    cases r <;> decide
  · contradiction

/-- Exact attribution for a candidate in a union of two independently
supplied analyses. There is no assumption of distinct stem keys. -/
-- connects: Panini.Batch.B136 | Panini.Batch.B141 | recover_iff | The 6.2.54 alternatives and the 6.2.139 retained lit accent are distinguishable from pitch alone.
theorem recover_iff (b : Bool) (h : B022.Nom) (r : Root) (s : B055.Reading)
    (role : B061.Role) (z : Output)
    (hz : z ∈ degree b h ++ easy b r s h.referent role) :
    (recover z.tones = .degree ↔ z ∈ degree b h) ∧
    (recover z.tones = .khal ↔ z ∈ easy b r s h.referent role) := by
  have he : z ∈ easy b r s h.referent role → recover z.tones = .khal :=
    fun e => (easy_route e).2
  refine ⟨⟨?_, degree_route⟩, ⟨?_, he⟩⟩
  · intro a
    exact (List.mem_append.mp hz).resolve_right fun e => by rw [he e] at a; contradiction
  · intro a
    exact (List.mem_append.mp hz).resolve_left fun e => by rw [degree_route e] at a; contradiction

/-- Apply just the ordinary nominative singular endings at pause to
short-a stems. The vowel a is retained and there is no new nucleus.
The field called stem in Output now carries the whole word. -/
def inflect (g : Grammar.Paradigm.Gender) (z : Output) : List Output :=
  match z.stem.data.reverse with
  | 'a' :: rest =>
    (Grammar.Paradigm.forms (String.mk rest.reverse) g .nom .sg).map
      fun w => ⟨w, z.tones⟩
  | _ => []

theorem unchanged (g : Grammar.Paradigm.Gender) (base : List Char) (ts : B132.Pattern) :
    inflect g ⟨String.mk (base ++ ['a']), ts⟩ =
      [⟨String.mk base ++ (if g = .masc then "aḥ" else "am"), ts⟩] := by
  simp only [inflect, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, List.reverse_reverse, Grammar.Paradigm.forms]
  cases g <;> cases (Integration.Retroflex.nasalAfter (String.mk base) == 'R') <;> rfl

def nominatives (g : Grammar.Paradigm.Gender) (xs : List Output) :=
  xs.flatMap (inflect g)

private theorem lift_tones {g : Grammar.Paradigm.Gender} {xs : List Output} {z : Output}
    (hz : z ∈ nominatives g xs) : ∃ v ∈ xs, z.tones = v.tones := by
  obtain ⟨v, hv, hz⟩ := List.mem_flatMap.mp hz
  refine ⟨v, hv, ?_⟩
  unfold inflect at hz
  split at hz
  · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
    rfl
  · contradiction

-- connects: Panini.Grammar.Paradigm | Panini.Batch.B141 | after_inflection | The degree and khal pitches remain distinct even when realized as nominative singulars of independently chosen genders.
theorem after_inflection (g k : Grammar.Paradigm.Gender) (h : B022.Nom)
    (r : Root) (s : B055.Reading) (b : Bool) (i : Nat) (role : B061.Role)
    (x y : Output) (hx : x ∈ nominatives g (degree b h))
    (hy : y ∈ nominatives k (easy b r s i role)) :
    x.tones ≠ y.tones := by
  obtain ⟨u, hu, eu⟩ := lift_tones hx
  obtain ⟨v, hv, ev⟩ := lift_tones hy
  intro e
  have same := congrArg recover (eu.symm.trans (e.trans ev))
  rw [degree_route hu, (easy_route hv).2] at same
  contradiction

def sample (s : String) (g : Grammar.Paradigm.Gender) :=
  nominatives g (degree true ⟨s, 0, .simple, .qualityAdjective⟩)

theorem cited_quality :
    sample "kaḍāra" .masc =
      [⟨"īṣatkaḍāraḥ", B132.acute 1 3⟩, ⟨"īṣatkaḍāraḥ", B132.acute 4 0⟩] ∧
    sample "piṅgala" .masc =
      [⟨"īṣatpiṅgalaḥ", B132.acute 1 3⟩, ⟨"īṣatpiṅgalaḥ", B132.acute 4 0⟩] ∧
    sample "vikaṭa" .masc =
      [⟨"īṣadvikaṭaḥ", B132.acute 1 3⟩, ⟨"īṣadvikaṭaḥ", B132.acute 4 0⟩] ∧
    sample "unnata" .masc =
      [⟨"īṣadunnataḥ", B132.acute 1 3⟩, ⟨"īṣadunnataḥ", B132.acute 4 0⟩] ∧
    sample "pīta" .neuter =
      [⟨"īṣatpītam", B132.acute 1 2⟩, ⟨"īṣatpītam", B132.acute 3 0⟩] ∧
    sample "rakta" .neuter =
      [⟨"īṣadraktam", B132.acute 1 2⟩, ⟨"īṣadraktam", B132.acute 3 0⟩] := by decide

theorem cited_khal :
    nominatives .masc (easy true .kr .easy 1 .object) = [⟨"īṣatkaraḥ", B132.acute 2 1⟩] ∧
    nominatives .masc (easy true .bhuj .easy 1 .object) = [⟨"īṣadbhojaḥ", B132.acute 2 1⟩] ∧
    nominatives .masc (easy true .bhid .easy 1 .object) = [⟨"īṣadbhedaḥ", B132.acute 2 1⟩] ∧
    easy true .kr .slight 1 .object = [] ∧ easy true .kr .easy 1 .agent = [] ∧
    easy false .bhuj .easy 1 .object = [] := by decide

end Panini.Derivation.NegativeCompounds
