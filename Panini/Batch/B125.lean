import Panini.Table

/-!
# Aṣṭādhyāyī 6.1.41–60, selected root and stem operations

Text and numbering follow the pinned sūtrapāṭha. Interpretations, roots,
conditions and test cases follow Jayāditya and Vāmana, Kāśikāvṛtti ad loc.
https://sa.wikisource.org/wiki/काशिका/षष्ठोऽध्यायः/प्रथमः_पादः
For veñ at 6.1.41 compare the reading and examples at
https://ashtadhyayi.github.io/sutra-details/?sutra=6.1.41
For initial versus final ś as a marker at 6.1.45 and the restricted
interpretation of the domain of ec in 6.1.50 see also
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.45.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.50.htm
For indirect causation with smi the contrast follows Vasu's reading,
https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.57/

The input is analysed. Each function produces local alternatives only.
Affix licensing, accent assignment, and semantic analysis are external.
Lists retain an unchanged alternative first whenever there is an option.
-/

namespace Panini.Batch.B125

inductive Force where
  | blocked | optional | required
  deriving DecidableEq, Repr

def Force.apply {α : Type} (f : Force) (old new : α) : List α :=
  match f with
  | .blocked => [old]
  | .optional => [old, new]
  | .required => [new]

theorem alternatives_iff {α : Type} (f : Force) (x y z : α) :
    z ∈ f.apply x y ↔
    (z = x ∧ f ≠ .required) ∨ (z = y ∧ f ≠ .blocked) := by
  cases f <;> simp [Force.apply]

inductive Register where
  | ordinary | vedic
  deriving DecidableEq, Repr

/-! ## One-vowel roots, with their lexical vowel distinct from later grades -/

structure Stem where
  onset : String
  nucleus : String
  coda : String
  deriving DecidableEq, Repr

def Stem.spell (x : Stem) := x.onset ++ x.nucleus ++ x.coda
def Stem.longA (x : Stem) : Stem := { x with nucleus := "ā" }

inductive Root where
  | ve | jya | vye | vyadh | glai | sho | stu
  | sphur | sphul | kri | ing | ji | sidh | sidhGo
  | minati | minoti | ding | liDiv | liKrya | khid
  | gur | ci | vi | bhi | smi
  deriving DecidableEq, Repr

/-- Lexical forms with markers removed. The two sidh roots and the two
lī roots remain separate even where spelling alone is ambiguous. -/
def Root.stem : Root → Stem
  | .ve => ⟨"v", "e", ""⟩
  | .jya => ⟨"jy", "ā", ""⟩
  | .vye => ⟨"vy", "e", ""⟩
  | .vyadh => ⟨"vy", "a", "dh"⟩
  | .glai => ⟨"gl", "ai", ""⟩
  | .sho => ⟨"ś", "o", ""⟩
  | .stu => ⟨"st", "u", ""⟩
  | .sphur => ⟨"sph", "u", "r"⟩
  | .sphul => ⟨"sph", "u", "l"⟩
  | .kri => ⟨"kr", "ī", ""⟩
  | .ing => ⟨"", "i", ""⟩
  | .ji => ⟨"j", "i", ""⟩
  | .sidh | .sidhGo => ⟨"s", "i", "dh"⟩
  | .minati => ⟨"m", "ī", ""⟩
  | .minoti => ⟨"m", "i", ""⟩
  | .ding => ⟨"d", "ī", ""⟩
  | .liDiv | .liKrya => ⟨"l", "ī", ""⟩
  | .khid => ⟨"kh", "i", "d"⟩
  | .gur => ⟨"g", "u", "r"⟩
  | .ci => ⟨"c", "i", ""⟩
  | .vi => ⟨"v", "ī", ""⟩
  | .bhi => ⟨"bh", "ī", ""⟩
  | .smi => ⟨"sm", "i", ""⟩

inductive Ending where
  | lyap | tumun | shap | lit | litEsh | ghan | nic | namul | kta
  deriving DecidableEq, Repr

inductive Aim where
  | ordinary | meritThroughGift | otherWorldlyKnowledge | conception
  deriving DecidableEq, Repr

/-- Equal participant indices mean the causer itself is the immediate
source of fear or surprise. A tool in the causer's hand has its own index. -/
structure Context where
  preverb : String := ""
  register : Register := .ordinary
  aim : Aim := .ordinary
  causer : Nat := 0
  stimulus : Nat := 1
  deriving Repr

/-- The tested ś-initial affix is śap. The final marker of eś does
not count. The test is performed on the lexical entry. -/
def lexicalA (x : Stem) (d : Ending) : Force :=
  if x.coda = "" ∧ x.nucleus ∈ ["e", "o", "ai", "au"] ∧ d ≠ .shap
  then .required else .blocked

/-- The lyap and tumun columns witness respectively lyap and an ec-producing
domain in 6.1.50–51. The khid test is restricted to the perfect.
No prediction about the unmodelled domains of those rules is intended. -/
def atva (r : Root) (d : Ending) (c : Context) : Force :=
  match r, d with
  | .vye, .lit | .vye, .litEsh => .blocked
  | .sphur, .ghan | .sphul, .ghan => .required
  | .kri, .nic | .ing, .nic | .ji, .nic => .required
  | .sidh, .nic => if c.aim = .otherWorldlyKnowledge then .blocked else .required
  | .minati, .lyap | .minoti, .lyap | .ding, .lyap
  | .minati, .tumun | .minoti, .tumun | .ding, .tumun => .required
  | .liDiv, .lyap | .liKrya, .lyap | .liDiv, .tumun | .liKrya, .tumun => .optional
  | .khid, .lit => if c.register = .vedic then .optional else .blocked
  | .gur, .namul => if c.preverb = "apa" then .optional else .blocked
  | .ci, .nic | .sphur, .nic => .optional
  | .vi, .nic => if c.aim = .conception then .optional else .blocked
  | .bhi, .nic => if c.causer = c.stimulus then .optional else .blocked
  | .smi, .nic => if c.causer = c.stimulus then .required else .blocked
  | _, _ => lexicalA r.stem d

/-- Projection onto ā-replacement alone. An unchanged input here is the
branch without ā-replacement. Guṇa, vṛddhi, puk, ṣuk and reduplication
are deliberately left out. In particular sphur in an output list is an
instruction to continue with that base, not a prediction of surface *sphurayati. -/
def stems (r : Root) (d : Ending) (c : Context) : List Stem :=
  (atva r d c).apply r.stem r.stem.longA

def forms (r : Root) (d : Ending) (c : Context := {}) : List String :=
  (stems r d c).map Stem.spell

theorem frame_preserved (r : Root) (d : Ending) (c : Context)
    (x : Stem) (hx : x ∈ stems r d c) :
    x.onset = r.stem.onset ∧ x.coda = r.stem.coda ∧
    (x.nucleus = r.stem.nucleus ∨ x.nucleus = "ā") := by
  unfold stems at hx
  rcases (alternatives_iff _ _ _ _).mp hx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [Stem.longA]

theorem lexical_ec_iff (x : Stem) (d : Ending) :
    lexicalA x d = .required ↔
      x.coda = "" ∧ (x.nucleus = "e" ∨ x.nucleus = "o" ∨
      x.nucleus = "ai" ∨ x.nucleus = "au") ∧ d ≠ .shap := by
  simp [lexicalA]

-- coverage: 6.1.45 | lexical_ec_forms | Across lexical ec-final entries replace the final vowel, excluding initial ś-marker and respecting the perfect exception for vyeñ.
theorem lexical_ec_forms (r : Root) (d : Ending) (c : Context)
    (h : r.stem.coda = "" ∧ r.stem.nucleus ∈ ["e", "o", "ai", "au"]) :
    stems r d c =
      if d = .shap ∨ (r = .vye ∧ (d = .lit ∨ d = .litEsh)) then [r.stem]
      else [r.stem.longA] := by
  cases r <;> simp [Root.stem] at h <;> cases d <;> rfl

theorem lexical_tests :
    forms .glai .tumun = ["glā"] ∧ forms .sho .tumun = ["śā"] ∧
    forms .glai .shap = ["glai"] ∧ forms .glai .litEsh = ["glā"] ∧
    forms .ci .tumun = ["ci"] ∧ forms .stu .tumun = ["stu"] := by decide

-- coverage: 6.1.46 | vye_perfect | Prevent the ordinary lexical e to ā replacement on vye in the perfect.
theorem vye_perfect (c : Context) :
    forms .vye .lit c = ["vye"] ∧ forms .vye .litEsh c = ["vye"] ∧
    forms .vye .lyap c = ["vyā"] ∧ forms .ve .lit c = ["vā"] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 6.1.47 | ghan_pair | Replace the medial vowel of sphur and sphul in the ghañ domain, preserving the final liquid.
theorem ghan_pair (c : Context) :
    forms .sphur .ghan c = ["sphār"] ∧ forms .sphul .ghan c = ["sphāl"] ∧
    forms .sphul .nic c = ["sphul"] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 6.1.48 | three_causatives | Mandatory ā on krī, iṅ and ji at the causative stage, before puk.
theorem three_causatives (c : Context) :
    forms .kri .nic c = ["krā"] ∧ forms .ing .nic c = ["ā"] ∧
    forms .ji .nic c = ["jā"] ∧ forms .ji .lyap c = ["ji"] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- coverage: 6.1.49 | sidh_direct_aim | Distinguish the immediate purpose of sidhyati from incidental merit and exclude the motion homonym.
theorem sidh_direct_aim (c : Context) :
    ("sādh" ∈ forms .sidh .nic c ↔ c.aim ≠ .otherWorldlyKnowledge) ∧
    forms .sidh .nic { c with aim := .meritThroughGift } = ["sādh"] ∧
    forms .sidhGo .nic c = ["sidh"] := by
  refine ⟨?_, rfl, rfl⟩
  by_cases h : c.aim = .otherWorldlyKnowledge <;>
    simp [forms, stems, atva, h, Force.apply, Root.stem, Stem.longA, Stem.spell]

-- coverage: 6.1.50 | mi_di_pair | Both mi roots and dīṅ take ā with lyap and in the representative tumun domain.
theorem mi_di_pair (d : Ending) (hd : d = .lyap ∨ d = .tumun) (c : Context) :
    forms .minati d c = ["mā"] ∧ forms .minoti d c = ["mā"] ∧
    forms .ding d c = ["dā"] := by
  rcases hd with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

-- coverage: 6.1.51 | li_pair | Both lī entries offer ā or the unreplaced base in the same two domains.
theorem li_pair (d : Ending) (hd : d = .lyap ∨ d = .tumun) (c : Context) :
    forms .liDiv d c = ["lī", "lā"] ∧ forms .liKrya d c = ["lī", "lā"] ∧
    forms .liDiv .kta c = ["lī"] := by
  rcases hd with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

-- coverage: 6.1.52 | khid_perfect | Optional replacement of khid in the Vedic perfect before further grading and reduplication.
theorem khid_perfect (c : Context) :
    forms .khid .lit c = if c.register = .vedic then ["khid", "khād"] else ["khid"] := by
  cases c with
  | mk p v a i j => cases v <;> rfl

-- coverage: 6.1.53 | apa_gur | Exact preverb condition for the two alternatives of gur before ṇamul.
theorem apa_gur (c : Context) :
    ("gār" ∈ forms .gur .namul c ↔ c.preverb = "apa") ∧
    "gur" ∈ forms .gur .namul c ∧ forms .gur .nic c = ["gur"] := by
  by_cases h : c.preverb = "apa" <;>
    simp [forms, stems, atva, h, Force.apply, Root.stem, Stem.longA, Stem.spell, lexicalA]

-- coverage: 6.1.54 | ci_sphur | Optional ā before ṇic for ci and sphur contrasted with compulsory ā before ghañ on sphur.
theorem ci_sphur (c : Context) :
    forms .ci .nic c = ["ci", "cā"] ∧ forms .sphur .nic c = ["sphur", "sphār"] ∧
    forms .sphur .ghan c = ["sphār"] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 6.1.55 | vi_conception | The alternative vā of vī is limited to the conception sense before ṇic.
theorem vi_conception (c : Context) :
    forms .vi .nic c = if c.aim = .conception then ["vī", "vā"] else ["vī"] := by
  cases c with
  | mk p v a i j => cases a <;> rfl

-- coverage: 6.1.56 | bhi_cause | Before ṇic distinguish fear of the causer from fear of a distinct stimulus.
theorem bhi_cause (c : Context) :
    forms .bhi .nic c = if c.causer = c.stimulus then ["bhī", "bhā"] else ["bhī"] := by
  by_cases h : c.causer = c.stimulus <;>
    simp only [forms, stems, atva, h, if_true, if_false] <;> rfl

-- coverage: 6.1.57 | smi_cause | For surprise directly due to the causer require ā on smi while bhī retains both alternatives.
theorem smi_cause (c : Context) (h : c.causer = c.stimulus) :
    forms .smi .nic c = ["smā"] ∧ forms .bhi .nic c = ["bhī", "bhā"] := by
  rw [bhi_cause, if_pos h]
  refine ⟨?_, rfl⟩
  simp only [forms, stems, atva, if_pos h]
  rfl

theorem indirect_source (c : Context) (h : c.causer ≠ c.stimulus) :
    forms .smi .nic c = ["smi"] ∧ forms .bhi .nic c = ["bhī"] := by
  simp only [forms, stems, atva, if_neg h]
  exact ⟨rfl, rfl⟩

/-! ## Saṃprasāraṇa under lyap, composed with the preceding ā operation

The four inputs are candidates for vocalization under 6.1.15–16.
Only the last glide is processed, with contraction and, in the open
syllable after a consonant, lengthening (6.1.37, 6.1.108, 6.4.2).
Preverbs are supplied as strings. Concatenation in the examples requires
no additional sandhi. See also Kāśikā on 6.1.16 and 6.1.44,
https://sanskritvidya.com/panini/6/1/16
https://avg-sanskrit.org/sutras/6-1-44.html
-/

inductive Candidate where
  | ve | jya | vye | vyadh
  deriving DecidableEq, Repr

def Candidate.root : Candidate → Root
  | .ve => .ve
  | .jya => .jya
  | .vye => .vye
  | .vyadh => .vyadh

def contractGlide (x : Stem) : Stem :=
  match x.onset.toList.reverse with
  | 'y' :: cs => ⟨String.mk cs.reverse, if cs ≠ [] ∧ x.coda = "" then "ī" else "i", x.coda⟩
  | 'v' :: cs => ⟨String.mk cs.reverse, if cs ≠ [] ∧ x.coda = "" then "ū" else "u", x.coda⟩
  | _ => x

def vocalization (p : String) : Candidate → Force
  | .ve | .jya => .blocked
  | .vye => if p = "pari" then .optional else .blocked
  | .vyadh => .required

def gerundBases (p : String) (r : Candidate) : List String :=
  ((stems r.root .lyap { preverb := p }).flatMap fun x =>
    (vocalization p r).apply x (contractGlide x)).map Stem.spell

def gerunds (p : String) (r : Candidate) : List String :=
  (gerundBases p r).map fun s => p ++ s ++ "ya"

-- coverage: 6.1.41 | weave_lyap | In the lyap construction veñ preserves v and its lexical e undergoes the separate ā rule.
theorem weave_lyap (p : String) :
    gerundBases p .ve = ["vā"] ∧ gerunds "pra" .ve = ["pravāya"] ∧
    gerunds "upa" .ve = ["upavāya"] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 6.1.42 | jya_lyap | Jyā retains y in the lyap construction even after pari.
theorem jya_lyap (p : String) :
    gerundBases p .jya = ["jyā"] ∧ gerunds "pra" .jya = ["prajyāya"] ∧
    gerunds "pari" .jya = ["parijyāya"] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 6.1.43 | vye_lyap | Vyeñ blocks vocalization outside pari before lyap, in contrast to vyadh.
theorem vye_lyap (p : String) (h : p ≠ "pari") :
    gerundBases p .vye = ["vyā"] ∧ gerundBases p .vyadh = ["vidh"] := by
  simp only [gerundBases, vocalization, if_neg h]
  exact ⟨rfl, rfl⟩

-- coverage: 6.1.44 | pari_lyap | Pari plus vyeñ permits both parivyāya and parivīya, with exactly one rightmost glide contracted.
theorem pari_lyap :
    gerunds "pari" .vye = ["parivyāya", "parivīya"] ∧
    gerunds "pra" .vye = ["pravyāya"] ∧ gerunds "upa" .vye = ["upavyāya"] := by
  decide

theorem two_lyap_iff (p : String) (r : Candidate) :
    (gerunds p r).length = 2 ↔ p = "pari" ∧ r = .vye := by
  rw [gerunds, List.length_map]
  cases r with
  | ve => rw [(weave_lyap p).1]; simp
  | jya => rw [(jya_lyap p).1]; simp
  | vye =>
    by_cases h : p = "pari"
    · subst p; decide
    · rw [(vye_lyap p h).1]; simp [h]
  | vyadh =>
    have hx : gerundBases p .vyadh = ["vidh"] := rfl
    rw [hx]; simp

/-! ## The a of the m-marked augment, 6.1.58–59

Restricted to CVC dictionary roots. The middle slot is a short vowel, the
outer slots consonants. The root identity sṛj or dṛś is unambiguous in
this inventory. Accent is that of the root in the upadeśa. The input
supplies the first *actual* sound of the affix, including any preceding
iṭ, and whether the affix attaches to the root itself. Outputs retain
ṛ + a prior to yaṇ. Neither later grading nor consonant sandhi is computed.
See also Vasu at https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.59/
-/

structure Cvc where
  left : Sound
  vowel : Sound
  right : Sound
  deriving DecidableEq, Repr

def Cvc.sounds (x : Cvc) : List Sound := [x.left, x.vowel, x.right]
def Cvc.withAm (x : Cvc) : List Sound := [x.left, x.vowel, .a, x.right]

def srj : Cvc := ⟨.s, .«ṛ», .j⟩
def drsh : Cvc := ⟨.d, .«ṛ», .«ś»⟩

structure Suffix where
  first : Sound
  kit : Bool
  direct : Bool
  deriving DecidableEq, Repr

def Suffix.eligible (s : Suffix) : Bool :=
  s.direct && !s.kit && (decode .jh 14).contains s.first

theorem eligible_iff (s : Suffix) :
    s.eligible = true ↔ s.direct = true ∧ s.kit = false ∧ s.first ∈ decode .jh 14 := by
  simp [Suffix.eligible, and_assoc]

def augmented (x : Cvc) (anudatta : Bool) (s : Suffix) : List (List Sound) :=
  if s.eligible then
    if x = srj ∨ x = drsh then [x.withAm]
    else if anudatta ∧ x.vowel = .«ṛ» then [x.sounds, x.withAm]
    else [x.sounds]
  else [x.sounds]

-- coverage: 6.1.58 | am_obligatory | In sṛj and dṛś insert a just after ṛ exactly before direct non-kit jhal-initial affixes.
theorem am_obligatory (s : Suffix) (accent : Bool) :
    (augmented srj accent s = [[.s, .«ṛ», .a, .j]] ∧
     augmented drsh accent s = [[.d, .«ṛ», .a, .«ś»]]) ↔
      s.direct = true ∧ s.kit = false ∧ s.first ∈ decode .jh 14 := by
  rw [← eligible_iff]
  cases h : s.eligible <;> simp [augmented, h, Cvc.sounds, Cvc.withAm, srj, drsh]

-- coverage: 6.1.59 | am_optional | In other CVC roots anudātta in upadeśa and penultimate ṛ jointly license both alternatives under the inherited conditions.
theorem am_optional (x : Cvc) (accent : Bool) (s : Suffix) :
    augmented x accent s = [x.sounds, x.withAm] ↔
    s.eligible = true ∧ ¬(x = srj ∨ x = drsh) ∧ accent = true ∧ x.vowel = .«ṛ» := by
  cases h : s.eligible <;> by_cases f : x = srj ∨ x = drsh <;>
    simp [augmented, h, f]

theorem am_boundaries :
    let trp : Cvc := ⟨.t, .«ṛ», .p⟩
    let drp : Cvc := ⟨.d, .«ṛ», .p⟩
    let vrh : Cvc := ⟨.v, .«ṛ», .h⟩
    let bhid : Cvc := ⟨.bh, .i, .d⟩
    let tumun : Suffix := ⟨.t, false, true⟩
    augmented trp true tumun = [trp.sounds, trp.withAm] ∧
    augmented drp true tumun = [drp.sounds, drp.withAm] ∧
    augmented trp true ⟨.i, false, true⟩ = [trp.sounds] ∧
    augmented drp true ⟨.t, true, true⟩ = [drp.sounds] ∧
    augmented vrh false tumun = [vrh.sounds] ∧
    augmented bhid true tumun = [bhid.sounds] ∧
    augmented drsh true ⟨.t, true, true⟩ = [drsh.sounds] ∧
    augmented srj true ⟨.a, false, true⟩ = [srj.sounds] ∧
    augmented drsh true ⟨.bh, false, false⟩ = [drsh.sounds] := by decide

/-! ## Vedic lexical admission, 6.1.60

Kāśikā treats śīrṣan as a distinct synonym of śiras. We extend a lookup
for bare nominal stems only, without replacing any existing reading.
Derivation before taddhita affixes in 6.1.61–62 is outside this lookup.
See https://brijs.github.io/ashtadhyayi-explorer/sutra/6.1.60/
-/

abbrev Lexicon := String → List String

def extendHead (reg : Register) (lex : Lexicon) : Lexicon :=
  fun gloss =>
    if reg = .vedic ∧ gloss = "head" ∧ "śīrṣan" ∉ lex gloss
    then lex gloss ++ ["śīrṣan"] else lex gloss

-- coverage: 6.1.60 | vedic_head | Add śīrṣan as a Vedic synonym for head, retaining śiras and preserving unrelated lookups.
theorem vedic_head (reg : Register) (lex : Lexicon) (gloss stem : String) :
    stem ∈ extendHead reg lex gloss ↔
    stem ∈ lex gloss ∨ (reg = .vedic ∧ gloss = "head" ∧ stem = "śīrṣan") := by
  unfold extendHead
  split
  next h => simp [h.1, h.2.1]
  next h =>
    refine ⟨Or.inl, ?_⟩
    rintro (old | ⟨r, g, rfl⟩)
    · exact old
    · exact Classical.byContradiction fun hn => h ⟨r, g, hn⟩

theorem head_coexistence :
    let lex : Lexicon := fun g => if g = "head" then ["śiras"] else []
    extendHead .vedic lex "head" = ["śiras", "śīrṣan"] ∧
    extendHead .ordinary lex "head" = ["śiras"] ∧
    extendHead .vedic (extendHead .vedic lex) "head" = ["śiras", "śīrṣan"] := by
  decide

end Panini.Batch.B125
