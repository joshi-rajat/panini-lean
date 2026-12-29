import Panini.Batch.B052
import Panini.Batch.B053
import Panini.Batch.B186
import Panini.Batch.B192
import Panini.Batch.B198
import Panini.Derivation.VerbalCompound
import Panini.Grammar.Paradigm
import Panini.Grammar.Phonemes

/-!
# Action, name, instrument and description at 3.3.74–87

Inputs are analysed meanings of hve and han, with the preceding member
identified independently. We restrict hve to B052's examples and han to
the indicated readings, including the Vāhīka place name, the outer entrance
chamber and the support used while hewing wood. The main dental readings
of antarghana and drughana are used throughout. A missing entry means
only that this fragment supplies no witness. We assume the primary
nominal context, a conventional non-agent reading for otherNamedRole,
ordinary unaccented speech and the masculine short-a nominative ending
at pause. We reuse that local ending on already formed compounds and
adjectives. No analysis of the internal syntax of compounds is attempted.

The semantic restrictions and lexical substitutions follow the Kāśikā
and the discussion of the long ap in the Padamañjarī ad 3.3.79.

* https://www.wilbourhall.org/pdfs/kashika.pdf#page=112
* https://sanskritvidya.com/panini/3/3/74
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.75.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.76.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.79.htm
* https://sanskritvidya.com/panini/3/3/80
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.82.htm
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.3.83.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.85.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.87.htm
-/

namespace Panini.Derivation.HanNouns

open Batch Grammar B052

/-! ## The preceding hve rules

We supply contracted hu on the ap routes. The special long route takes
the strong grade by stipulation. Ordinary ap uses guṇa and ghañ takes
vṛddhi of uncontracted hve. Only the vowel contacts in this set occur.
-/

def callGrade : Route → List Char
  | .ap => B175.regular "hu".toList .simple { kind := .ardha, first := 'a' }
  | .longAp => 'h' :: B170.grade 'u'
  | .ghanj => B170.strengthen (.ordinary .nyit) "hve".toList
  | .ka => []

def callBody (r : Route) : Option String := do
  let xs := callGrade r
  let v ← match xs.getLast? with
    | some 'o' => some (B126.Phone.p .o)
    | some 'O' => some (.p .au)
    | some 'E' => some (.p .ai)
    | _ => none
  let ys := (B126.beforeVowel v).map fun p =>
    if p = .aa then 'A' else B175.code p.radical
  Phonemes.slpToIAST? (String.mk (xs.dropLast ++ ys ++ ['a']))

def calls (p : Preverb) (s : CallUse) :=
  (callRoutes p s).filterMap fun r =>
    (callBody r).map fun body => Nominal.mk r.affix (p.text ++ body)

-- connects: Panini.Batch.B052 | Panini.Batch.B126 | call_agreement | Expanding the final vowel before the suffix reconstructs the two ap and the ghañ outcomes.
-- connects: Panini.Batch.B170 | Panini.Batch.B175 | call_agreement | The three grades yield different final diphthongs before the shared suffix vowel.
theorem call_agreement (p : Preverb) (s : CallUse) :
    callGrade .ap = "ho".toList ∧ callGrade .longAp = "hO".toList ∧
    callGrade .ghanj = "hvE".toList ∧ calls p s = hve p s := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  cases p <;> cases s <;> rfl

/-- Only the local nominative ending is used once the short-a stem is built. -/
def nom (stem : String) (n : B063.Count := .sg) :=
  Paradigm.forms (String.mk stem.toList.dropLast) .masc .nom n

def callWords (p : Preverb) (s : CallUse) :=
  (calls p s).flatMap fun x => nom x.stem

-- coverage: 3.3.74 | call_readings | The exceptional grade with ā yields āhāvaḥ for the watering place as distinct from battle and ordinary calling.
-- coverage: 3.3.75 | call_readings | Only the bare action yields havaḥ among these prefixed and unprefixed examples.
-- connects: Panini.Batch.B052 | Panini.Grammar.Paradigm | call_readings | The selected ap and ghañ stems feed masculine nominative singular.
theorem call_readings (p : Preverb) (s : CallUse) :
    ("āhāvaḥ" ∈ callWords p s ↔ p = .aa ∧ s = .wateringPlace) ∧
    ("āhavaḥ" ∈ callWords p s ↔ p = .aa ∧ s = .battle) ∧
    ("āhvāyaḥ" ∈ callWords p s ↔ p = .aa ∧ s = .action) ∧
    ("havaḥ" ∈ callWords p s ↔ p = .bare ∧ s = .action) := by
  unfold callWords
  rw [(call_agreement p s).2.2.2]
  cases p <;> cases s <;> decide

/-! ## Distinct paths to ghāta, ghna and gha

The effective base vadh and the ghan of the ap compounds are lexical.
For ghna after upa the medial deletion is stipulated with ap. For ka it
is the ordinary vowel-initial kit operation. For gha the loss of ṭi
and the initial replacement are stipulated together.
-/

def complete (w : String) (markers : List Char) : List String :=
  B173.assemble "" "han" (String.mk (w.toList.tail ++ ['a'])) markers none

def regular : List String :=
  (B172.forms "han" .GaY).flatMap fun w => complete w ['Y']

def zeroMedial : List String :=
  complete (String.mk (B155.lopa .ordinary [] "han".toList ['a'] .kit)) []

def reduced : B053.Reduction → List String
  | .removeVowel => complete (String.mk (B155.editPenult "han".toList none)) []
  | .removeTail =>
    let remainder := B158.cut B158.vowel "han".toList
    [String.mk (remainder.map B173.velar ++ ['a'])]

-- connects: Panini.Batch.B172 | Panini.Batch.B173 | distinct_histories | The ñ marker acts on both ends of han, whereas the unmarked initial changes only next to exposed n here.
-- connects: Panini.Batch.B155 | Panini.Batch.B053 | distinct_histories | The stipulated upa reduction and kit deletion yield the same member, unlike ordinary ap.
-- connects: Panini.Derivation.VerbalCompound | Panini.Batch.B172 | distinct_histories | The ghañ and ka members match the independent aṇ and ṭak outcomes in agent compounds.
theorem distinct_histories :
    B172.forms "han" .GaY = ["hAt"] ∧ regular = ["GAta"] ∧
    B155.lopa .ordinary [] "han".toList ['a'] .unmarked = "han".toList ∧
    complete "han" [] = ["hana"] ∧
    zeroMedial = ["Gna"] ∧ reduced .removeVowel = zeroMedial ∧
    reduced .removeTail = ["Ga"] ∧
    regular = [String.mk (VerbalCompound.member .an)] ∧
    zeroMedial = [String.mk (VerbalCompound.member .tak)] ∧
    reduced .removeTail = [String.mk (VerbalCompound.member .artisanTak)] := by decide

/-! ## The earlier set, before the reductions of 84–87

The SLP1 spelling is computed first. In the long entrance name ṇ is
lexical. In the short form the ordinary short-a calculation suffices.
Ayas is a pada before gh. Its lexical final s is passed through ru.
-/

def iron : String :=
  let src := if B188.ruAt true "aya".toList 's' = .ru then
      B128.RSource.ru else .lexical
  String.mk (B128.ruJoin "ay".toList src 'G' "ana".toList .ordinary .low)

def prior : HanLeft → String
  | .abhra => "aBra"
  | .dadhi => "daDi"
  | l => l.text

def firstSpell (l : HanLeft) : Route → List String
  | .ghanj => regular.map (prior l ++ ·)
  | .ka => zeroMedial.map (prior l ++ ·)
  | .longAp => if l = .pra then ["praGARa"] else []
  | .ap =>
    match l with
    | .bare => ["vaDa"]
    | .pra => B198.han "pra" "Ga" "a"
    | .antar => B198.antar true (.han "Ga") "a"
    | .ayas => [iron]
    | _ => [prior l ++ "Gana"]

def marked (a : Affix) (xs : List String) : List Nominal :=
  xs.filterMap fun x => (Phonemes.slpToIAST? x).map (Nominal.mk a)

def first (l : HanLeft) (s : HanUse) : List Nominal :=
  (hanRoutes l s).flatMap fun r => marked r.affix (firstSpell l r)

-- connects: Panini.Batch.B052 | Panini.Batch.B198 | first_agreement | Dental n of the place name and retroflex ṇ of the short entrance name agree with the frame computation.
-- connects: Panini.Batch.B052 | Panini.Grammar.Phonemes | first_agreement | The independently assembled SLP1 words recover every B052 stem and affix in order.
theorem first_agreement (l : HanLeft) (s : HanUse) : first l s = han l s := by
  cases l <;> cases s <;> rfl

-- coverage: 3.3.78 | nasal_limits | Antarghana is the named region, keeping dental n in the main reading, unlike the non-place nasal calculation.
-- coverage: 3.3.79 | nasal_limits | The long entrance name also has ṇ despite falling outside the ordinary short-a condition.
-- connects: Panini.Batch.B052 | Panini.Batch.B198 | nasal_limits | Ordinary root nasal processing alone cannot account for both listed entrance names.
theorem nasal_limits :
    B198.antar false (.han "Ga") "a" = ["antarGaRa"] ∧
    first .antar .region = [⟨.ap, "antarghana"⟩] ∧
    B198.han "pra" "GA" "a" = ["praGAna"] ∧
    first .pra .entrance = [⟨.ap, "praghaṇa"⟩, ⟨.ap, "praghāṇa"⟩] := by decide

-- connects: Panini.Batch.B188 | Panini.Batch.B128 | ayas_boundary | Word-final s supplies ru before gh and hence the o of the instrument.
theorem ayas_boundary :
    B188.ruAt true "aya".toList 's' = .ru ∧ iron = "ayoGana" ∧
    B128.ruJoin "ay".toList .lexical 'G' "ana".toList .ordinary .low =
      "ayarGana".toList := by decide

/-! ## The later set

Use the homorganic spelling of sam before gh throughout. The optional
anusvāra spelling is outside our alphabet. The canonical projection
retains pari while the full list additionally takes optional 8.2.22.
-/

def samBeforeGh : List String :=
  let nasals := B192.nasals B192.ordinary [.sib .dental, .vowel .a]
    .labial (.stop .velar .voicedAsp) []
  nasals.flatMap fun x =>
    if x = .anusvara then
      (B200.parasavarna .anusvara .gh true).filterMap fun
        | .bare sound => some (String.mk ['s','a',B175.code sound])
        | _ => none
    else []

def pre (p : B053.Preverb) (body : String) : List String :=
  match p with
  | .pari =>
    let next := if body = "Ga" then B186.Follower.member B186.gha else .other
    (B186.liquids .preverb B186.pari next).map fun ps =>
      String.mk (ps.map (fun x => B175.code x.base))
  | .sam => samBeforeGh
  | _ => [B053.beforeGh p]

def laterSpell (p : B053.Preverb) (d : B053.Reduction) : List String :=
  (reduced d).flatMap fun x => (pre p x).map (· ++ x)

def later (p : B053.Preverb) (s : B053.HanSense) : List Nominal :=
  (B053.hanReduction p s).toList.flatMap fun d => marked .ap (laterSpell p d)

def asForm (x : Nominal) : B053.Form :=
  ⟨.ap, x.stem, .unmarked⟩

-- connects: Panini.Batch.B053 | Panini.Batch.B186 | later_agreement | Retaining the first liquid variant gives the earlier module's canonical parigha.
-- connects: Panini.Batch.B192 | Panini.Batch.B200 | later_agreement | The selected sam spelling is obtained by applying homorganic replacement to the boundary anusvāra.
theorem later_agreement (p : B053.Preverb) (s : B053.HanSense) :
    samBeforeGh = ["saN"] ∧
    (later p s).head?.map asForm = B053.han p s ∧
    (later p s).map Nominal.affix = List.replicate (later p s).length .ap := by
  refine ⟨rfl, ?_⟩
  unfold later B053.han
  cases h : B053.hanReduction p s with
  | none => exact ⟨rfl, rfl⟩
  | some d => cases p <;> cases d <;> exact ⟨rfl, rfl⟩

/-! ## One inventory of inputs

The two sets overlap. Ud can precede both a named support and a
description of someone praised. The instrument reading is shared by
ayas, vi, dru, stamba and pari. The dimensions are two measurements in
common units. Zero is an arithmetic input only, with no assertion about
physical realizability. The three added ordinary action controls use
the ghañ contrast of 85–87.
-/

inductive Left where
  | member (l : HanLeft)
  | pari | upa | sam | ni
  deriving DecidableEq, Repr

inductive Sense where
  | use (s : HanUse)
  | proximity | group | praise | dimensions
  deriving DecidableEq, Repr

structure Measure where
  height : Nat
  breadth : Nat
  deriving DecidableEq, Repr

def Left.preverb : Left → B053.Preverb
  | .member .ud => .ud
  | .pari => .pari
  | .upa => .upa
  | .sam => .sam
  | .ni => .ni
  | _ => .other

def Sense.reading (m : Measure) : Sense → B053.HanSense
  | .use .instrument => .instrument
  | .proximity => .proximity
  | .group => .group
  | .praise => .praise
  | .dimensions => .dimensions m.height m.breadth
  | _ => .other

def derive (l : Left) (s : Sense) (m : Measure) : List Nominal :=
  let ordinary :=
    match l, s with
    | .member x, .use y => first x y
    | .upa, .use .action | .sam, .use .action | .ni, .use .action =>
      marked .ghanj (regular.flatMap fun x => (pre l.preverb x).map (· ++ x))
    | _, _ => []
  ordinary ++ later l.preverb (s.reading m)

-- connects: Panini.Batch.B052 | Panini.Batch.B053 | conservative | Adding the later semantic selections never duplicates or shadows an earlier reading, even with ud and instrumental nouns.
theorem conservative (l : HanLeft) (s : HanUse) (m : Measure) :
    derive (.member l) (.use s) m = han l s := by
  rw [← first_agreement]
  cases l <;> cases s <;> rfl

def words (l : Left) (s : Sense) (m : Measure) (n : B063.Count := .sg) :
    List String :=
  (derive l s m).flatMap fun x => nom x.stem n

def senses : List Sense :=
  [.use .action, .use .otherNamedRole, .use .hardness, .use .region,
   .use .entrance, .use .woodSupport, .use .hand, .use .foot,
   .use .otherLimb, .use .instrument, .proximity, .group, .praise, .dimensions]

def lefts : List Left :=
  [.member .bare, .member .abhra, .member .dadhi, .member .antar,
   .member .pra, .member .ud, .member .apa, .member .ayas, .member .vi,
   .member .dru, .member .stamba, .pari, .upa, .sam, .ni]

theorem all_senses (s : Sense) : s ∈ senses := by
  cases s with
  | use x => cases x <;> decide
  | _ => decide

theorem all_lefts (l : Left) : l ∈ lefts := by
  cases l with
  | member x => cases x <;> decide
  | _ => decide

def readings (l : Left) (m : Measure) (w : String) (n : B063.Count := .sg) :=
  senses.filter fun s => decide (w ∈ words l s m n)

/-- Recover both the left member and the sense, given independent
measurement data and the number of the nominative. -/
def analyze (m : Measure) (w : String) (n : B063.Count := .sg) :=
  lefts.flatMap fun l => (readings l m w n).map (Prod.mk l)

theorem readings_iff (l : Left) (s : Sense) (m : Measure) (w : String) (n : B063.Count) :
    s ∈ readings l m w n ↔ w ∈ words l s m n := by
  simp [readings, all_senses]

-- connects: Panini.Batch.B052 | Panini.Grammar.Paradigm | analyze_iff | The inverse recovers precisely the meanings with an affix and stem licensing the requested nominative.
theorem analyze_iff (l : Left) (s : Sense) (m : Measure) (w : String) (n : B063.Count) :
    (l, s) ∈ analyze m w n ↔
      ∃ x ∈ derive l s m, w ∈ nom x.stem n := by
  simp [analyze, List.mem_flatMap, readings_iff, all_lefts, words]

theorem dimensions_local (l : Left) (s : Sense) (m m' : Measure)
    (h : l ≠ .ni ∨ s ≠ .dimensions) :
    derive l s m = derive l s m' := by
  cases s with
  | dimensions =>
    cases l with
    | member x => cases x <;> rfl
    | ni => simp at h
    | _ => rfl
  | use x => cases x <;> rfl
  | _ => rfl

theorem readings_stable (l : Left) (hl : l ≠ .ni) (m : Measure) (w : String)
    (n : B063.Count) :
    readings l m w n = readings l ⟨1,1⟩ w n := by
  have hh (s : Sense) : words l s m n = words l s ⟨1,1⟩ n := by
    unfold words
    rw [dimensions_local l s m ⟨1,1⟩ (.inl hl)]
  simp only [readings, hh]

/-! ## Exact sources of ambiguity

Collapse just two distinctions for a uniqueness test. The actual
decoder keeps both readings. We check all three numbers and reduce
the unbounded measurement input to the two equality classes.
-/

def Sense.key : Sense → Sense
  | .use .foot => .use .hand
  | .use .otherNamedRole => .use .action
  | s => s

def catalog (m : Measure) (n : B063.Count) : List (String × Left × Sense) :=
  lefts.flatMap fun l => senses.flatMap fun s =>
    (words l s m n).map fun w => (w, l, s)

theorem catalog_iff (l : Left) (s : Sense) (m : Measure) (w : String) (n : B063.Count) :
    (w, l, s) ∈ catalog m n ↔ w ∈ words l s m n := by
  simp [catalog, all_lefts, all_senses, and_assoc, and_left_comm, and_comm]

def distinctKeys (xs : List (String × Left × Sense)) : Bool :=
  xs.all fun x => xs.all fun y =>
    decide (x.1 = y.1 → x.2.1 = y.2.1 ∧ x.2.2.key = y.2.2.key)

def profile (m : Measure) : Measure :=
  if m.height = m.breadth then ⟨1,1⟩ else ⟨1,2⟩

theorem profile_exact (m : Measure) (n : B063.Count) :
    catalog m n = catalog (profile m) n := by
  have hh (l : Left) (s : Sense) : derive l s m = derive l s (profile m) := by
    by_cases h : l ≠ .ni ∨ s ≠ .dimensions
    · exact dimensions_local l s m _ h
    simp only [not_or, Decidable.not_not] at h
    rw [h.1, h.2]
    by_cases he : m.height = m.breadth <;>
      simp [profile, derive, later, Left.preverb, Sense.reading, B053.hanReduction, he]
  simp only [catalog, words, hh]

set_option maxHeartbeats 800000 in
theorem unique_keys (m : Measure) (n : B063.Count) :
    distinctKeys (catalog m n) = true := by
  rw [profile_exact]
  unfold profile
  split <;> cases n <;> decide

theorem ambiguity_bound {l l' : Left} {s s' : Sense} {w : String} {m : Measure}
    {n : B063.Count} (h : w ∈ words l s m n) (h' : w ∈ words l' s' m n) :
    l = l' ∧ s.key = s'.key := by
  have ht := unique_keys m n
  simp only [distinctKeys, List.all_eq_true, decide_eq_true_eq] at ht
  exact ht (w,l,s) ((catalog_iff ..).2 h) (w,l',s') ((catalog_iff ..).2 h') rfl

def pair (a b x y : Sense) : Prop :=
  (a = x ∧ b = y) ∨ (a = y ∧ b = x)

theorem key_collision (s s' : Sense) (ne : s ≠ s') (h : s.key = s'.key) :
    pair s s' (.use .action) (.use .otherNamedRole) ∨
    pair s s' (.use .hand) (.use .foot) := by
  revert h ne
  unfold pair
  cases s <;> cases s' <;> repeat' first | rename_i x; cases x | decide

theorem only_bare (l : Left) (m : Measure) (w : String) (n : B063.Count) :
    w ∈ words l (.use .otherNamedRole) m n ↔
      l = .member .bare ∧ w ∈ nom "ghāta" n := by
  cases l with
  | member x =>
    unfold words
    rw [conservative]
    cases x <;> simp [han, hanRoutes, forms, realize, hanFrame, HanLeft.text,
      Route.medial]
  | _ => simp [words, derive, later, Sense.reading, Left.preverb, B053.hanReduction]

theorem only_apa (l : Left) (m : Measure) (w : String) (n : B063.Count) :
    w ∈ words l (.use .foot) m n ↔
      l = .member .apa ∧ w ∈ nom "apaghana" n := by
  cases l with
  | member x =>
    unfold words
    rw [conservative]
    cases x <;> simp [han, hanRoutes, forms, realize, hanFrame, HanLeft.text,
      Route.medial]
  | _ => simp [words, derive, later, Sense.reading, Left.preverb, B053.hanReduction]

-- coverage: 3.3.76 | ambiguity_exact | The unprefixed ghāta series admits action and the sampled named role. Vadha lacks that ambiguity.
-- coverage: 3.3.81 | ambiguity_exact | Hand and foot exhaust the ambiguity of the apaghana series at every number.
-- connects: Panini.Batch.B052 | Panini.Batch.B053 | ambiguity_exact | Over the joint inventory of left members and meanings no new shared surface forms result from adding the last four rules.
theorem ambiguity_exact (l : Left) (w : String) (m : Measure) (n : B063.Count) :
    (∃ s ∈ readings l m w n, ∃ t ∈ readings l m w n, s ≠ t) ↔
    (l = .member .bare ∧ w ∈ nom "ghāta" n) ∨
    (l = .member .apa ∧ w ∈ nom "apaghana" n) := by
  simp only [readings_iff]
  rw [← only_bare l m, ← only_apa l m]
  constructor
  · rintro ⟨s, hs, t, ht, ne⟩
    have h := key_collision s t ne (ambiguity_bound hs ht).2
    rcases h with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact .inl ht
    · exact .inl hs
    · exact .inr ht
    · exact .inr hs
  · rintro (h|h)
    · obtain ⟨rfl, hw⟩ := (only_bare ..).1 h
      refine ⟨.use .otherNamedRole, h, .use .action, ?_, by decide⟩
      change w ∈ nom "vadha" n ++ (nom "ghāta" n ++ [])
      simp [hw]
    · obtain ⟨rfl, hw⟩ := (only_apa ..).1 h
      exact ⟨.use .foot, h, .use .hand, h, by decide⟩

/-! ## Visible contrasts and controls -/

theorem bare_forms (m : Measure) :
    words (.member .bare) (.use .action) m = ["vadhaḥ", "ghātaḥ"] ∧
    readings (.member .bare) m "vadhaḥ" = [.use .action] ∧
    readings (.member .bare) m "ghātaḥ" = [.use .action, .use .otherNamedRole] ∧
    readings (.member .apa) m "apaghanaḥ" = [.use .hand, .use .foot] ∧
    words (.member .apa) (.use .otherLimb) m = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 3.3.77 | lexical_readings | Only the property of hardness is recovered for the cloud and curd examples.
theorem lexical_readings (m : Measure) :
    readings (.member .abhra) m "abhraghanaḥ" = [.use .hardness] ∧
    readings (.member .dadhi) m "dadhighanaḥ" = [.use .hardness] ∧
    readings (.member .antar) m "antarghanaḥ" = [.use .region] ∧
    readings (.member .antar) m "antarghātaḥ" = [.use .action] ∧
    readings (.member .pra) m "praghaṇaḥ" = [.use .entrance] ∧
    readings (.member .pra) m "praghāṇaḥ" = [.use .entrance] ∧
    readings (.member .pra) m "praghātaḥ" = [.use .action] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 3.3.80 | ud_and_sam | With ud the hewing support yields udghanaḥ, in contrast with praised udghaḥ and ordinary udghātaḥ.
-- coverage: 3.3.86 | ud_and_sam | Group with sam and praise with ud produce the ordered pair, excluding the crossed assignments.
-- connects: Panini.Batch.B052 | Panini.Batch.B053 | ud_and_sam | A common ud context distinguishes the named support, praise and the ordinary action.
theorem ud_and_sam (m : Measure) :
    readings (.member .ud) m "udghanaḥ" = [.use .woodSupport] ∧
    readings (.member .ud) m "udghaḥ" = [.praise] ∧
    readings (.member .ud) m "udghātaḥ" = [.use .action] ∧
    readings .sam m "saṅghaḥ" = [.group] ∧
    readings .sam m "saṅghātaḥ" = [.use .action] ∧
    words .sam .praise m = [] ∧ words (.member .ud) .group m = [] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- coverage: 3.3.82 | instruments | Ayas, vi and dru give the main ghana instrument names, and vi also has ordinary vighāta.
-- coverage: 3.3.83 | instruments | Stamba yields both ka and ap in the instrument reading, while its action selects ghañ.
-- coverage: 3.3.84 | instruments | Pari yields two surface alternatives for a single instrumental ap path.
-- coverage: 8.2.22 | instruments | The optional lateral before gha accounts for palighaḥ alongside parighaḥ.
-- connects: Panini.Batch.B052 | Panini.Batch.B186 | instruments | Two affixes for stamba contrast with one affix and two liquids for pari.
theorem instruments (m : Measure) :
    readings (.member .ayas) m "ayoghanaḥ" = [.use .instrument] ∧
    readings (.member .vi) m "vighanaḥ" = [.use .instrument] ∧
    readings (.member .vi) m "vighātaḥ" = [.use .action] ∧
    readings (.member .dru) m "drughanaḥ" = [.use .instrument] ∧
    derive (.member .stamba) (.use .instrument) m =
      [⟨.ka,"stambaghna"⟩, ⟨.ap,"stambaghana"⟩] ∧
    words (.member .stamba) (.use .action) m = ["stambaghātaḥ"] ∧
    derive .pari (.use .instrument) m =
      [⟨.ap,"parigha"⟩, ⟨.ap,"paligha"⟩] ∧
    readings .pari m "parighaḥ" = [.use .instrument] ∧
    readings .pari m "palighaḥ" = [.use .instrument] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

inductive Landmark where
  | mountain | village
  deriving DecidableEq, Repr

/-- Both landmarks end in short a. Join that vowel to the initial u
of the selected upa compound, retaining the rest of the derived stem. -/
def atLandmark (site : Landmark) (s : Sense) (m : Measure) : List String :=
  let base := if site = .mountain then "parvat" else "grām"
  (derive .upa s m).flatMap fun x =>
    match x.stem.toList with
    | 'u' :: rest =>
      (B127.realize base (.internal .short) (.plain .u) (String.mk rest)).flatMap
        fun stem => nom stem
    | _ => []

-- coverage: 3.3.85 | proximity_iff | The two proximity compounds preserve n after the special medial deletion. The contrasting action has ghāta.
-- connects: Panini.Batch.B053 | Panini.Batch.B127 | proximity_iff | Only the proximity analysis supplies upaghna at the a plus u boundary after parvata or grāma.
theorem proximity_iff (s : Sense) (m : Measure) :
    ("parvatopaghnaḥ" ∈ atLandmark .mountain s m ↔ s = .proximity) ∧
    ("grāmopaghnaḥ" ∈ atLandmark .village s m ↔ s = .proximity) ∧
    ("parvatopaghātaḥ" ∈ atLandmark .mountain s m ↔ s = .use .action) := by
  unfold atLandmark
  rw [dimensions_local .upa s m ⟨1,1⟩ (.inl (by decide))]
  cases s with
  | use x => cases x <;> decide
  | _ => decide

theorem dimensions_forms (m : Measure) (n : B063.Count) :
    words .ni .dimensions m n =
      (if m.height = m.breadth then nom "nigha" n else []) := by
  by_cases h : m.height = m.breadth
  · have he : derive .ni .dimensions m = derive .ni .dimensions ⟨1,1⟩ := by
      simp [derive, later, Sense.reading, Left.preverb, B053.hanReduction, h]
    rw [if_pos h, words, he]
    change nom "nigha" n ++ [] = _
    rw [List.append_nil]
  · simp [words, derive, later, Sense.reading, Left.preverb, B053.hanReduction, h]

-- coverage: 3.3.87 | dimensions_iff | Recover the dimensional reading of plural nighāḥ exactly at equal height and breadth, with nighātaḥ as singular action control.
-- connects: Panini.Batch.B053 | Panini.Grammar.Paradigm | dimensions_iff | The unbounded comparison of measurements gates the reduced form before the masculine nominative plural.
theorem dimensions_iff (m : Measure) :
    (.dimensions ∈ readings .ni m "nighāḥ" .pl ↔ m.height = m.breadth) ∧
    .dimensions ∉ readings .ni m "nighātaḥ" ∧
    .use .action ∈ readings .ni m "nighātaḥ" := by
  simp only [readings_iff, dimensions_forms]
  have hp : nom "nigha" .pl = ["nighāḥ"] := rfl
  have hs : nom "nigha" .sg = ["nighaḥ"] := rfl
  have ha : words .ni (.use .action) m = ["nighātaḥ"] := rfl
  by_cases h : m.height = m.breadth <;> simp [h, hp, hs, ha]

theorem change_units (m : Measure) (k : Nat) (hk : 0 < k) (n : B063.Count) :
    words .ni .dimensions ⟨k*m.height, k*m.breadth⟩ n =
      words .ni .dimensions m n := by
  have he : k*m.height = k*m.breadth ↔ m.height = m.breadth :=
    ⟨Nat.eq_of_mul_eq_mul_left hk, congrArg (k * ·)⟩
  simp only [dimensions_forms, he]

end Panini.Derivation.HanNouns
