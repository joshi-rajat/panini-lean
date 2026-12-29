import Panini.Derivation.Krtya
import Panini.Batch.B030
import Panini.Batch.B061
import Panini.Grammar.Paradigm
import Panini.Batch.B123
import Panini.Batch.B147
import Panini.Grammar.VowelJunction

/-!
# The same visible ya, different derivations

Classical, unaccented, parsed inputs. This comparison concerns the ya family
only. The three other 3.1.96 affixes are outside the question. In particular,
failure of one of the restricted branches below does not forbid another kṛt.
The Kāśikā on 3.1.97–107, 114, 124–126 gives the contrasts and examples
https://sa.wikisource.org/wiki/काशिका/तृतीयोऽध्यायः_/प्रथमः_पादः
The Padamañjarī on 2.4.35 explicitly contrasts the result of affixing
before and after replacement of as
https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/द्वितीयोऽध्यायः/चतुर्थः_पादः
See also the Kāśikā on the main verb in 2.4.52 and on the agent reading
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.52.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.4.68.htm
-/

namespace Panini.Derivation.YatSelection

open Batch Grammar Integration
open B037 (Affix Form)

/-! ## Productive comparison with a single optional preverb

SLP1, in the intersection of B038's ending comparison with B036.
Use śak of ability, sah of endurance and the four 3.1.100 lexemes.
Exclude ā + car, Vedic uses, additional vārttikas, special meanings
and competing kyap. A preverb is an input to selection. Its phonological
join is only illustrated below for transparent pra + consonant.
-/

def preverbs (p : String) : List B036.Sounds :=
  if p = "" then [] else [p.toList]

def fromLater : B038.Ya → Affix
  | .yat => .yat | .nyat => .nyat | .kyap => .kyap

def named (r : List Char) : Prop := r ∈ B036.permission99 ∨ r ∈ B036.bare100

instance (r : List Char) : Decidable (named r) := by unfold named; infer_instance

def productive (p r : String) (needed : Bool) : List Affix :=
  if named r.toList then
    (B036.againstNyat r.toList (preverbs p)).filterMap Krtya.asYa
  else (B038.yaChoice p r needed).toList.map fromLater

-- coverage: 3.1.99 | ability_endurance | Śak and sah replace the hal-final ṇyat prediction by a single yat with or without a preverb.
-- connects: Panini.Batch.B036 | Panini.Batch.B038 | ability_endurance | Both specially licensed roots contradict an ending-only choice on precisely the same input.
theorem ability_endurance (p r : String) (needed : Bool)
    (h : r.toList ∈ B036.permission99) :
    B038.yaChoice p r needed = some .nyat ∧ productive p r needed = [.yat] := by
  have hp := (B036.lexical_yat r.toList h (preverbs p)).2.2
  rw [productive, if_pos (show named r.toList from .inl h), B036.againstNyat, if_pos hp]
  refine ⟨?_, rfl⟩
  cases r with
  | mk xs =>
    change xs ∈ B036.permission99 at h
    simp only [B036.permission99, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rw [B038.yaChoice] <;> split <;> rfl

-- coverage: 3.1.100 | bare_switch | In all four cases, including labial yam, the preverb alone switches the unique affix.
-- connects: Panini.Batch.B036 | Panini.Derivation.Krtya | bare_switch | Resolve the named exceptions and project just the one surviving ya affix.
theorem bare_switch (p r : String) (needed : Bool) (h : r.toList ∈ B036.bare100) :
    productive p r needed = [if p = "" then .yat else .nyat] := by
  rw [productive, if_pos (show named r.toList from .inr h), B036.bare100_switch _ h]
  by_cases hp : p = "" <;> simp [preverbs, hp, Krtya.asYa]

-- coverage: 3.1.98 | labial_decision | On unnamed a plus labial boundaries, a lexical exception alone defeats the early yat.
-- coverage: 3.1.126 | labial_decision | Retain the lexical ṇyat override even in the short-a labial environment.
-- connects: Panini.Batch.B036 | Panini.Batch.B038 | labial_decision | Compare the provisional proposal against the final selection including vap, rap, lap, trap and cam.
theorem labial_decision (p r : String) (needed : Bool) (xs : List Char) (c : Char)
    (hr : r.toList = xs ++ ['a', c]) (hc : c ∈ B036.pu) (hn : ¬ named r.toList) :
    .yat ∈ B036.proposals (.dhatu r.toList) (preverbs p) ∧
    productive p r needed = [if B038.exceptionalYa p r then .nyat else .yat] := by
  constructor
  · rw [hr]
    apply B036.labial_yat _ _ hc
    intro hy
    apply hn
    rw [hr, hy]
    decide
  · rw [productive, if_neg hn, B038.yaChoice]
    cases B038.exceptionalYa p r with
    | true => rfl
    | false =>
      rw [hr, List.reverse_append]
      simp only [B036.pu, show "pPbBm".toList = ['p','P','b','B','m'] from rfl,
        List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl

example :
    productive "" "Sap" false = [.yat] ∧ productive "" "vap" false = [.nyat] ∧
    productive "" "Ap" false = [.nyat] ∧ productive "ni" "yam" false = [.nyat] ∧
    B038.yaChoice "ni" "yam" false = some .yat := by decide

/-! ## Markers, grade and the y contact

Extract markers from the taught affix as in Krtya. The short-a consonant
examples below require no other sound change. The o/au at the edge in
this model arose from the very suffix being joined. For roots that require
further changes, e.g. a reduced vad before kyap, we use a separate branch.
-/

def marks (a : Affix) : List Sound :=
  ((B008.analyse (.affix false false) (Krtya.taught a)).flatMap
    B008.Piece.lost).filterMap Krtya.readSound

def classes (a : Affix) : List B063.Class :=
  B063.classes .ordinary (.otherVerbal (Krtya.suffix a).residue
    ((String.join (Krtya.tokens ((marks a).map B126.Phone.p))).toList))

def after (a : Affix) : B175.Affix :=
  {kind := if classes a = [.ardhadhatuka] then .ardha else .other
   first := 'y', rest := ['a'], mark := if (marks a).contains .k then .kit else .free
   pit := (marks a).contains .p}

-- coverage: 3.4.114 | ya_class | All three non-tiṅ, non-śit verbal ya affixes in the ordinary register belong to the intended ārdhadhātuka domain.
-- connects: Panini.Batch.B008 | Panini.Batch.B063 | ya_class | The markers removed from the taught affixes determine the ordinary verbal classification.
-- connects: Panini.Batch.B036 | Panini.Batch.B175 | ya_class | The affix seen by the grade operation has the common residue and a kyap-specific obstacle.
theorem ya_class (a : Affix) :
    classes a = [.ardhadhatuka] ∧
    (after a).text = (Krtya.suffix a).residue.toList ∧
    ((after a).openGrade = false ↔ a = .kyap) ∧
    (Krtya.gradeMarker a = .nit ↔ a = .nyat) := by
  cases a <;> decide

def grade (xs : List Char) (a : Affix) : List Char :=
  if Krtya.gradeMarker a = .nit then B170.strengthen (.ordinary .nit) xs
  else B175.regular xs .simple (after a)

def expand (cause following : Nat) (vowel : Sound) : List Char :=
  (B126.beforeY ⟨.internal, .root (some cause), some following⟩ (.p vowel)).map
    (Strong.slp ∘ Krtya.standard)

def contact (i : Nat) (xs : List Char) : List Char :=
  match xs.reverse with
  | 'o' :: ys => ys.reverse ++ expand i i .o
  | 'O' :: ys => ys.reverse ++ expand i i .au
  | _ => xs

def spell (r : String) (a : Affix) : String :=
  let x := contact (Krtya.suffix a).origin (grade r.toList a)
  String.mk (x ++ (after a).text)

/-- Transliterate the limited alphabet of our examples. -/
def iast (s : String) : String :=
  String.join (s.toList.map fun
    | 'A' => "ā" | 'U' => "ū" | 'B' => "bh" | 'S' => "ś"
    | 'R' => "ṇ" | 'f' => "ṛ" | 'F' => "ṝ" | c => String.singleton c)

def plain (p r : String) (needed : Bool) : List Form :=
  (productive p r needed).map fun a => (a, iast (p ++ spell r a))

-- coverage: 6.1.80 | same_occurrence | Root o and au expand before affixal y exactly when its occurrence caused the vowel.
-- connects: Panini.Batch.B126 | Panini.Integration.Strong | same_occurrence | Transcoding the contact preserves the distinction between av and āv and excludes a different causal suffix.
theorem same_occurrence (i j : Nat) :
    (expand i j .o = ['a','v'] ∧ expand i j .au = ['A','v']) ↔ i = j := by
  by_cases h : i = j
  · subst j
    simp [expand, B126.beforeY, B126.Contact.affixMatches, B126.ecExpansion]
    exact ⟨rfl, rfl⟩
  · simp [expand, B126.beforeY, B126.Contact.affixMatches, B126.ecExpansion, h]

-- coverage: 7.3.84 | three_grades | In the sampled long-ū environment yat causes guṇa and kyap leaves the vowel intact.
-- coverage: 7.2.115 | three_grades | The ṇ of ṇyat instead induces vṛddhi of the same final ū.
-- connects: Panini.Batch.B170 | Panini.Batch.B175 | three_grades | Distinguish ū, o and au for arbitrary preceding material despite the common overt ya.
theorem three_grades (xs : List Char) :
    grade (xs ++ ['U']) .yat = xs ++ ['o'] ∧
    grade (xs ++ ['U']) .nyat = xs ++ ['O'] ∧
    grade (xs ++ ['U']) .kyap = xs ++ ['U'] := by
  refine ⟨?_, ?_, ?_⟩
  · exact B175.regularFinal xs 'U' .simple (after .yat) (by decide) (by decide)
  · exact B170.marked_final xs 'U' .nit (.inr rfl) (by decide)
  · change B175.regular _ _ _ = _
    have h : xs ++ ['U'] ≠ "jAgf".toList := by
      intro e
      have := congrArg List.getLast? e
      rw [List.getLast?_concat] at this
      contradiction
    simp only [B175.regular, B175.jagrLicense, beq_eq_false_iff_ne.mpr h]
    rfl

-- coverage: 6.1.79 | three_spellings | Root o or au graded by its own y suffix has a v-final expansion before ya, long ū does not.
-- connects: Panini.Batch.B126 | Panini.Batch.B038 | three_spellings | For arbitrary long-ū input the grade and boundary implementation agrees with each of B038's compressed bases.
theorem three_spellings (xs : List Char) (a : B038.Ya) :
    let r := String.mk (xs ++ ['U'])
    spell r (fromLater a) = B038.yaBase r a ++ "ya" := by
  have ho (i : Nat) := (same_occurrence i i).mpr rfl
  obtain ⟨h₁, h₂, h₃⟩ := three_grades xs
  cases a <;>
    simp [spell, fromLater, h₁, h₂, h₃, contact, (ho _).1, (ho _).2,
      B038.yaBase, B038.noFinal] <;>
    apply String.ext <;> simp [String.data_append] <;> rfl

-- coverage: 3.1.97 | long_u | A current long-ū final offers yat for all preverbs, retained in the ordinary use of these nonexceptional roots.
-- coverage: 3.1.125 | long_u | Under necessity the same initial offer yields to ṇyat, changing av to āv.
-- connects: Panini.Batch.B036 | Panini.Batch.B038 | long_u | Compare the early offer with the resolved affix and the independently calculated B038 stem.
theorem long_u (p r : String) (xs : List Char) (needed : Bool)
    (hr : r.toList = xs ++ ['U']) (hn : ¬ named r.toList)
    (hex : B038.exceptionalYa p r = false) :
    .yat ∈ B036.proposals (.dhatu r.toList) (preverbs p) ∧
    productive p r needed = [if needed then .nyat else .yat] ∧
    B038.yaStem p r needed = some (p ++ spell r (if needed then .nyat else .yat)) := by
  have hy := B038.necessity_switch p r xs.reverse 'U' needed
    (by rw [hr, List.reverse_append]; rfl) (.inr rfl) hex
  refine ⟨hr.symm ▸ B036.vowel_yat xs 'U' (by decide) _, ?_, ?_⟩
  · rw [productive, if_neg hn, hy]
    cases needed <;> rfl
  · have h := three_spellings xs (if needed then .nyat else .yat)
    dsimp only at h
    rw [← hr, show String.mk r.toList = r from rfl] at h
    rw [B038.yaStem, hy]
    cases needed <;> simp [fromLater] at h ⊢ <;> rw [h, String.append_assoc]

example :
    plain "" "Sak" false = [(.yat, "śakya")] ∧
    plain "" "sah" false = [(.yat, "sahya")] ∧
    plain "" "gad" false = [(.yat, "gadya")] ∧
    plain "pra" "gad" false = [(.nyat, "pragādya")] ∧
    plain "pra" "mad" false = [(.nyat, "pramādya")] ∧
    plain "" "vap" false = [(.nyat, "vāpya")] := by decide

/-! ## Choosing before replacement loses an analysis

Use the viṣayasaptamī interpretation of 2.4.35. The domain is known
from the intended suffix family (ya_class), though no member has been
chosen. B030.Ardha has no separate yat or ṇyat constructors. We extend
its constant main-as branch to this domain and prove agreement for
*every* suffix it does represent. No other suffix is substituted as a
proxy. The auxiliary of the periphrastic perfect is excluded.
-/

inductive Source where
  | asMain | bhu
  deriving Repr, DecidableEq

def prepare : Source → Source
  | .asMain => .bhu
  | .bhu => .bhu

def Source.code : Source → String
  | .asMain => "as" | .bhu => "BU"

def Source.root : Source → B030.Root
  | .asMain => .asMain | .bhu => .bhU

def be (s : Source) (needed : Bool) : List Form :=
  plain "" (prepare s).code needed

/-- A counterfactual computation. Freeze the affix on the old boundary
but realize it after the substitution. Never used as an extra option. -/
def premature (s : Source) (needed : Bool) : List Form :=
  (productive "" s.code needed).map fun a => (a, iast (spell (prepare s).code a))

-- coverage: 2.4.52 | prepare_agrees | For main as, the replacement feeding the ya rules agrees with every represented ārdhadhātuka context irrespective of tail.
-- connects: Panini.Batch.B030 | Panini.Batch.B036 | prepare_agrees | The replacement shared by all contexts changes the status of the early yat proposal.
theorem prepare_agrees (a : B030.Ardha) (tail : List B030.Following)
    (ps : List String) :
    B030.rewriteVerb ⟨ps, .asMain, .ardha a :: tail⟩ =
      some [⟨ps, (prepare .asMain).root, .ardha a :: tail⟩] ∧
    .yat ∉ B036.proposals (.dhatu Source.asMain.code.toList) (ps.map String.toList) ∧
    .yat ∈ B036.proposals (.dhatu (prepare .asMain).code.toList) (ps.map String.toList) := by
  refine ⟨rfl, ?_, B036.vowel_yat ['B'] 'U' (by decide) _⟩
  rw [B036.proposed_yat_iff]
  cases ps <;> exact Bool.false_ne_true

-- coverage: 2.4.35 | order_matters | With no upapada the intended ya family licenses substitution before selection. Reversing them changes ordinary main as alone.
-- coverage: 3.1.124 | order_matters | The consonant-final default would freeze ṇyat on unreplaced as even where bhū should get yat.
-- connects: Panini.Batch.B038 | Panini.Batch.B175 | order_matters | Reordering the ending comparison and replacement changes the actual grade and spelling outside necessity.
theorem order_matters (s : Source) (needed : Bool) :
    be s needed = [if needed then (.nyat, "bhāvya") else (.yat, "bhavya")] ∧
    premature .asMain needed = [(.nyat, "bhāvya")] ∧
    (premature s needed ≠ be s needed ↔ s = .asMain ∧ needed = false) := by
  cases s <;> cases needed <;> decide

def readings (s : Source) (needed : Bool) : List (B061.Role × String) :=
  (be s needed).flatMap fun f =>
    (B061.readings {root := iast (prepare s).code} (.krtya f.2)).map (·, f.2)

/-- Illustrate a male singular agent and neuter singular bhāva as in
the Kāśikā on 3.4.68. Gender is fixed for this example, not inferred. -/
def nominatives (s : Source) (needed : Bool) : List (B061.Role × String) :=
  (readings s needed).flatMap fun t =>
    let g := if t.1 = .agent then Paradigm.Gender.masc else .neuter
    ((Paradigm.derive? t.2 g .nom 1).getD []).map (t.1, ·)

-- coverage: 3.4.68 | bhavya_readings | Unprefixed bhavya admits both agent and process. Necessitative bhāvya lacks this additional agent option.
-- coverage: 3.4.70 | bhavya_readings | Retain the ordinary intransitive process use under both grades and both original-root analyses.
-- connects: Panini.Batch.B061 | Panini.Grammar.Paradigm | bhavya_readings | Each authorized reading supplies a parsed stem and the illustrated gender for nominative singular.
theorem bhavya_readings (s : Source) (needed : Bool) :
    nominatives s needed = if needed then [(.process, "bhāvyam")]
      else [(.process, "bhavyam"), (.agent, "bhavyaḥ")] := by
  cases s <;> cases needed <;> rfl

theorem agent_iff (s : Source) (needed : Bool) (w : String) :
    (.agent, w) ∈ nominatives s needed ↔ needed = false ∧ w = "bhavyaḥ" := by
  rw [bhavya_readings]
  cases needed <;> simp

theorem source_lost (s t : Source) (n m : Bool) :
    nominatives s n = nominatives t m ↔ n = m := by
  rw [bhavya_readings, bhavya_readings]
  cases n <;> cases m <;> decide

/-! ## SuP upapada and anupasarge, 3.1.106–107

Use the a/ā-final left members of B037 as a formal comparison domain.
For vad we assume the use illustrated in the Kāśikā, without deciding
the dispute about semantic role. For bhū only the bhāva reading of the
upapada construction is licensed. A supplied preverb is pra. With both
a preverb and an upapada we ask only whether this special construction
succeeds. We do not invent a fallback compound.

The two guṇa contacts are different. In bhavya, grade precedes the
y contact. In brahmodya, kit induces samprasāraṇa of vad to ud and the
left member supplies a before u. See also
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.15.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.114.htm
-/

open B037 (Nominal)

inductive Target where
  | vad | bhu (bhava : Bool)
  deriving DecidableEq, Repr

def specialAffixes (t : Target) (n : Nominal) : List Affix :=
  match t with
  | .vad => if n = .mrsa then [.kyap] else [.kyap, .yat]
  | .bhu b => if b then [.kyap] else []

def vocalized (a : Affix) : B123.Text :=
  (B123.atMarker (if (after a).mark = .kit then .kit else .plain) B123.vad).text

-- coverage: 6.1.15 | vad_contraction | In the vad family the k of kyap licenses vocalization and yat and ṇyat retain vad.
-- connects: Panini.Batch.B123 | Panini.Batch.B175 | vad_contraction | The same marker that blocks guṇa supplies the kit test for vad.
theorem vad_contraction (a : Affix) :
    vocalized a = if a = .kyap then [.vow .u, .con .d]
      else [.con .v, .vow .a, .con .d] := by
  cases a <;> decide

def joinVad (n : Nominal) (a : Affix) : List String :=
  match vocalized a with
  | [.vow .u, .con .d] =>
    VowelJunction.surfaces n.onset .internal false
      (if n = .mrsa then .aa else .a) .u ("d" ++ (Krtya.suffix a).residue)
  | [.con .v, .vow .a, .con .d] => [n.full ++ iast (spell "vad" a)]
  | _ => []

def compound (t : Target) (n : Nominal) : List Form :=
  (specialAffixes t n).flatMap fun a =>
    let stems := match t with
      | .vad => joinVad n a
      | .bhu _ => [n.full ++ iast (spell "BU" a)]
    stems.map (a, ·)

def special (t : Target) (n : Option Nominal) (pra : Bool) : List Form :=
  if pra then [] else n.toList.flatMap (compound t)

def family (t : Target) (n : Option Nominal) (pra : Bool) : List Form :=
  if n.isSome then special t n pra
  else
    let p := if pra then "pra" else ""
    match t with
    | .vad => plain p "vad" false
    | .bhu true => plain p "BU" false
    | .bhu false => []

-- coverage: 3.1.106 | vad_agreement | With a supplied suP member and no preverb resolve the vad doublet, including the separate mṛṣā restriction.
-- coverage: 3.1.114 | vad_agreement | In this upapada sample mṛṣā alone drops the yat alternative and retains mṛṣodya with kyap.
-- connects: Panini.Batch.B037 | Panini.Batch.B123 | vad_agreement | Marker-dependent samprasāraṇa generates the reduced vad of B037's kyap outputs.
-- connects: Panini.Batch.B037 | Panini.Grammar.VowelJunction | vad_agreement | Both lengths of the left vowel independently generate the o in the kyap stems.
theorem vad_agreement (n : Option Nominal) (pra : Bool) :
    special .vad n pra = B037.vadForms n pra ∧
    (special .vad n pra = [(.kyap, "mṛṣodya")] ↔ n = some .mrsa ∧ pra = false) := by
  cases n with
  | none => cases pra <;> decide
  | some z => cases z <;> cases pra <;> decide

-- coverage: 3.1.107 | bhu_agreement | With a suP upapada unprefixed bhū takes only kyap in bhāva, and the y contact preserves ū.
-- connects: Panini.Batch.B037 | Panini.Batch.B175 | bhu_agreement | Blocking the ordinary guṇa computes precisely the bhūya outputs under the shared upapada conditions.
theorem bhu_agreement (n : Option Nominal) (pra b : Bool) :
    special (.bhu b) n pra = B037.actionForms .bhu n pra b ∧
    ((special (.bhu b) n pra).map Prod.fst = [.kyap] ↔
      n ≠ none ∧ pra = false ∧ b = true) := by
  cases n with
  | none => cases pra <;> cases b <;> decide
  | some z => cases z <;> cases pra <;> cases b <;> decide

theorem family_contrast (n : Option Nominal) (pra : Bool) :
    (family .vad n pra).map Prod.fst =
      (if n.isSome then if pra then [] else if n = some .mrsa then [.kyap]
        else [.kyap, .yat] else [.nyat]) ∧
    (family (.bhu true) n pra).map Prod.fst =
      (if n.isSome then if pra then [] else [.kyap] else [.yat]) := by
  cases n with
  | none => cases pra <;> decide
  | some z => cases z <;> cases pra <;> decide

def neuter (fs : List Form) : List String :=
  fs.flatMap fun f => (Paradigm.derive? f.2 .neuter .nom 1).getD []

-- connects: Panini.Batch.B037 | Panini.Grammar.Paradigm | same_upapada | A common brahma upapada gives two vad words against one bhū word and differs from the ordinary prefixed defaults.
theorem same_upapada :
    neuter (family .vad (some .brahma) false) = ["brahmodyam", "brahmavadyam"] ∧
    neuter (family (.bhu true) (some .brahma) false) = ["brahmabhūyam"] ∧
    neuter (family .vad (some .satya) false) = ["satyodyam", "satyavadyam"] ∧
    neuter (family (.bhu true) (some .deva) false) = ["devabhūyam"] ∧
    neuter (family .vad none true) = ["pravādyam"] ∧
    neuter (family (.bhu true) none true) = ["prabhavyam"] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Named readings, 3.1.101–105

The contrast cases marked "other" are the specific counterexamples
of the Kāśikā (vāhya, ārya, upasāryā). No rule is inferred for an
arbitrary alternate sense. Ajarya is agentive with the association
reading. Its counterexample ajaritā is outside the ya family.
We ignore the accent distinction for arya.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.101.htm
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/3/3.1.105.htm
-/

def negative (r : String) : String :=
  let x := B147.ordinaryNanj r
  x.1 ++ x.2

def feminine (stem : String) : List String :=
  (B063.proposals .feminine (.regular stem [])).flatMap fun
    | .extended s .tap =>
      VowelJunction.surfaces (String.mk s.toList.dropLast) .internal false .a .aa ""
    | _ => []

/-- Reconstruct the three fixed shapes independently of fixedBase.
Vṛṅ and vṛñ are distinct input lexemes. Only vṛṅ is used here. -/
def namedStems : List String :=
  [iast (negative (spell "vad" .yat)), iast (spell "paR" .yat)] ++
    feminine (iast (spell "vf" .yat))

def negVad (a : Affix) : Option String :=
  match vocalized a with
  | [.vow .u, .con .d] => some (negative ("ud" ++ (Krtya.suffix a).residue))
  | [.con .v, .vow .a, .con .d] => some (negative (spell "vad" a))
  | _ => none

-- coverage: 3.1.101 | fixed_readings | Rebuild avadya, paṇya and feminine varyā and separate blame from the kyap counterexample and sale from praise.
-- coverage: 6.3.73 | fixed_readings | With vad under ordinary negation both analyses reduce the left member to a.
-- coverage: 6.3.74 | fixed_readings | Only the contracted udya of kyap at this negative boundary requires initial nuṭ.
-- connects: Panini.Batch.B036 | Panini.Batch.B147 | fixed_readings | Contrast the fixed negative yat stem against anudya after the vowel onset created by kyap.
-- connects: Panini.Batch.B036 | Panini.Batch.B063 | fixed_readings | The regular feminine operation on the vṛṅ guṇa stem recovers the lexical target. The vṛñ control fails its lexical gate.
theorem fixed_readings :
    namedStems = ["avadya", "paṇya", "varyā"] ∧
    namedStems.map some =
      [B036.fixedBase [] (.vad true) .blameworthy false,
       B036.fixedBase [] .pan .forSale false,
       B036.fixedBase [] .vrng .unrestricted true].map (Option.map iast) ∧
    B036.fixedBase [] .vrny .unrestricted true = none ∧
    B036.fixedBase [] .vrng .unrestricted false = none ∧
    B036.fixedBase [] (.vad true) .other false = none ∧
    negVad .yat = some "avadya" ∧ negVad .kyap = some "anudya" ∧
    plain "" "paR" false = [(.nyat, "pāṇya")] := by decide

open B037 (YRoot Frame Reading)

def code : YRoot → String
  | .vah => "vah" | .r => "f" | .sr => "sf" | .jr => "jF"

/-- Reuse only the *affix* of the special rule. Do not copy its spelling.
For three independently attested controls use the productive comparison. -/
def choose (root : YRoot) (f : Frame) (s : Reading) (ready : Bool) : List Affix :=
  match B037.yatSpecial root f s ready with
  | some (a, _) => [a]
  | none =>
    if s = .other then
      match root, f with
      | .vah, .bare | .r, .bare => productive "" (code root) false
      | .sr, .upa => productive "upa" (code root) false
      | _, _ => []
    else []

def realize (root : YRoot) (f : Frame) (a : Affix) : List String :=
  let stem := spell (code root) a
  match f with
  | .bare => [iast stem]
  | .negative => [iast (negative stem)]
  | .upa => feminine ("upa" ++ iast stem)

def lexical (root : YRoot) (f : Frame) (s : Reading) (ready : Bool) : List Form :=
  (choose root f s ready).flatMap fun a => (realize root f a).map (a, ·)

-- connects: Panini.Batch.B037 | Panini.Batch.B038 | recover_special | Resolve the ordinary competitors without changing any licensed special yat spelling or adding an extra yat.
-- connects: Panini.Batch.B037 | Panini.Batch.B175 | recover_special | On the complete bounded domain recover the stored spellings from the selected suffix, grade and frame.
theorem recover_special (root : YRoot) (f : Frame) (s : Reading) (ready : Bool) :
    (lexical root f s ready).filter (fun x => x.1 == .yat) =
      (B037.yatSpecial root f s ready).toList := by
  cases root <;> cases f <;> cases s <;> cases ready <;> decide

-- coverage: 3.1.102 | transport | Instrumental vah wins yat. Contrast the ordinary ṇyat reading after the same bare root.
-- coverage: 7.2.116 | transport | The ṇyat comparison lengthens the penultimate a of vah while the instrumental branch preserves a.
-- connects: Panini.Batch.B037 | Panini.Batch.B170 | transport | Switching the sense changes the winning marker, vowel length and ultimately the neuter nominative singular.
theorem transport (s : Reading) (ready : Bool) :
    neuter (lexical .vah .bare s ready) =
      (if s = .instrument then ["vahyam"] else if s = .other then ["vāhyam"] else []) := by
  cases s <;> cases ready <;> rfl

-- coverage: 3.1.103 | arya_ambiguity | Exactly the owner and vaiśya readings survive reversal of unaccented arya, as distinct from ārya.
theorem arya_ambiguity (s : Reading) (ready : Bool) :
    (lexical .r .bare s ready = [(.yat, "arya")] ↔ s = .owner ∨ s = .vaisya) ∧
    (lexical .r .bare s ready = [(.nyat, "ārya")] ↔ s = .other) := by
  cases s <;> cases ready <;> decide

-- coverage: 3.1.104 | first_conception | Timely first conception yields upasaryā. The control for approaching yields upasāryā.
-- connects: Panini.Batch.B037 | Panini.Grammar.VowelJunction | first_conception | Resolve the grade of sṛ and coalesce the a stem with the feminine suffix on both branches.
theorem first_conception (s : Reading) (ready : Bool) :
    (lexical .sr .upa s ready = [(.yat, "upasaryā")] ↔
      s = .firstConception ∧ ready = true) ∧
    (lexical .sr .upa s ready = [(.nyat, "upasāryā")] ↔ s = .other) := by
  cases s <;> cases ready <;> decide

-- coverage: 3.1.105 | enduring | Only the agentive association use with nañ generates ajaryam from jṝ here.
-- connects: Panini.Batch.B037 | Panini.Batch.B147 | enduring | The consonantal onset of jarya retains the privative a without nuṭ in the restricted association case.
theorem enduring (f : Frame) (s : Reading) (ready : Bool) :
    neuter (lexical .jr f s ready) = ["ajaryam"] ↔ f = .negative ∧ s = .association := by
  cases f <;> cases s <;> cases ready <;> decide

end Panini.Derivation.YatSelection
