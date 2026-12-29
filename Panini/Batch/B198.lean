import Std

/-!
# 8.4.12–30 • Local ṇatva across a marked boundary

Sources are the batch's sūtrapāṭha and the Kāśikā-vṛtti and Nyāsa under
8.4.1–2, 8.4.11–30, 8.4.35 and 8.4.37, e.g.
https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/8/8.4.12.htm
and the corresponding numbered pages through 8.4.30. For the reading of
8.4.19–21 and variation in 8.4.28 see also S. C. Vasu, ad loc., at
https://brijs.github.io/ashtadhyayi-explorer/sutra/8.4.20/
and https://brijs.github.io/ashtadhyayi-explorer/sutra/8.4.28/ .

Each form uses SLP1 (n dental, R retroflex, z ṣ, f ṛ, K kh, O au).
One target n is implicit at the split between two strings. Outputs join
the segments without spaces. Only the specified site or paired sites are
edited. Inputs supply the prior morphology, accentless surface segments,
and boundary analysis. In particular the model does not infer root identity,
derive sandhi or apply independent ṇatva rules elsewhere. A dental result
means preservation by the indicated fragment. The caller must exclude
other lexical exceptions and intervening padas. See each family below.
-/
namespace Panini.Batch.B198

def vowel (c : Char) : Bool := "aAiIuUfFxXeEoO".toList.contains c

def velar (c : Char) : Bool := "kKgGN".toList.contains c

def transparent (c : Char) : Bool :=
  vowel c || velar c || "hyvrpPbBmM".toList.contains c

def trigger (c : Char) : Bool := "rzfF".toList.contains c

def step (seen : Bool) (c : Char) : Bool :=
  trigger c || (seen && transparent c)

def pending (source : String) : Bool := source.toList.foldl step false

/-- A scan ends active precisely if an incoming cause survives a transparent
sequence, or some cause within the sequence has a transparent suffix. -/
theorem scan_spec (xs : List Char) (seen : Bool) :
    xs.foldl step seen = true ↔
      (seen = true ∧ xs.all transparent = true) ∨
      ∃ l c r, xs = l ++ c :: r ∧ trigger c = true ∧ r.all transparent = true := by
  induction xs generalizing seen with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih, List.all_cons]
    constructor
    · rintro (⟨hs, hx⟩ | ⟨l, c, r, he, hc, hr⟩)
      · rcases Bool.or_eq_true_iff.mp hs with ha | hs
        · exact .inr ⟨[], a, xs, rfl, ha, hx⟩
        · exact .inl ⟨(Bool.and_eq_true_iff.mp hs).1,
            Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp hs).2, hx⟩⟩
      · exact .inr ⟨a :: l, c, r, by rw [he]; rfl, hc, hr⟩
    · rintro (⟨hs, hx⟩ | ⟨l, c, r, he, hc, hr⟩)
      · obtain ⟨ha, hx⟩ := Bool.and_eq_true_iff.mp hx
        exact .inl ⟨by simp [step, hs, ha], hx⟩
      · cases l with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact .inl ⟨by simp [step, hc], hr⟩
        | cons b l =>
          simp only [List.cons_append, List.cons.injEq] at he
          exact .inr ⟨l, c, r, he.2, hc, hr⟩

/-- Only the first segment may supply the cause. An obstruction within it
cancels all earlier causes. The intervening segment cannot supply a new one.
We exclude word-final ṣ in the source and include vocalic ṛ, ṝ. -/
def reaches (source between : String) : Bool :=
  pending source && (source.toList.getLast? != some 'z') && between.toList.all transparent

inductive Treatment where
  | keep | change | both
  deriving DecidableEq, Repr

def Treatment.variants : Treatment → List String
  | .keep => ["n"]
  | .change => ["R"]
  | .both => ["n", "R"]

/-- A position at the end of a pada normally retains the dental. -/
def edit (source between rest : String) (t : Treatment) : List String :=
  let actual := if reaches source between && rest != "" then t else Treatment.keep
  actual.variants.map fun nasal => source ++ between ++ nasal ++ rest

theorem only_target_changes (s b r out : String) (t : Treatment)
    (h : out ∈ edit s b r t) :
    out = s ++ b ++ "n" ++ r ∨ out = s ++ b ++ "R" ++ r := by
  unfold edit at h
  dsimp only at h
  split at h
  · cases t <;> simp [Treatment.variants] at h <;> simp [h]
  · simp [Treatment.variants] at h
    exact .inl h

theorem unreachable_preserves (s b r : String) (t : Treatment)
    (h : reaches s b = false) :
    edit s b r t = [s ++ b ++ "n" ++ r] := by
  simp [edit, h, Treatment.variants]

theorem final_preserves (s b : String) (t : Treatment) :
    edit s b "" t = [s ++ b ++ "n"] := by
  simp [edit, Treatment.variants]

theorem obstruction (s b r : String) (t : Treatment)
    (h : b.toList.all transparent = false) :
    edit s b r t = [s ++ b ++ "n" ++ r] :=
  unreachable_preserves s b r t (by unfold reaches; rw [h]; simp)

theorem trigger_tests :
    reaches "vastra" "yugi" = true ∧ reaches "prati" "ha" = false ∧
    reaches "upa" "ra" = false ∧ reaches "pra" "ni" = false ∧
    reaches "niz" "pA" = false := by decide

/-! ## 8.4.12–13
We restrict the second member to stems whose vowels and velars all precede
the target (possibly with prior vowel grading). Its remainder is inflectional.
The two mandatory cases override the optional default from 8.4.11. -/
inductive NominalSite where
  | stemEnd | num | inflection | other
  deriving DecidableEq

def nominal (first second rest : String) (site : NominalSite) : List String :=
  let t := if site == .other then Treatment.keep
    else if (second.toList.filter vowel).length == 1 || second.toList.any velar
    then .change else .both
  edit first second rest t

-- coverage: 8.4.12 | oneVowel | One vowel in the second stem forces change at the three inherited nonfinal nominal sites.
theorem oneVowel (s b r : String) (k : NominalSite)
    (hk : k ≠ .other) (hv : (b.toList.filter vowel).length = 1)
    (h : reaches s b = true) (hr : r ≠ "") :
    nominal s b r k = [s ++ b ++ "R" ++ r] := by
  unfold nominal
  rw [hv]
  simp [hk, edit, h, hr, Treatment.variants]

-- coverage: 8.4.13 | anyVelar | A velar anywhere in the second stem forces change even with several vowels.
theorem anyVelar (s b r : String) (k : NominalSite)
    (hk : k ≠ .other) (hv : b.toList.any velar = true)
    (h : reaches s b = true) (hr : r ≠ "") :
    nominal s b r k = [s ++ b ++ "R" ++ r] := by
  unfold nominal
  rw [hv]
  simp [hk, edit, h, hr, Treatment.variants]

theorem compound_examples :
    nominal "vftra" "ha" "O" .stemEnd = ["vftrahaRO"] ∧
    nominal "kzIra" "pA" "i" .num = ["kzIrapARi"] ∧
    nominal "surA" "pe" "a" .inflection = ["surApeRa"] ∧
    nominal "vastra" "yugi" "O" .stemEnd = ["vastrayugiRO"] ∧
    nominal "vastra" "yugA" "i" .num = ["vastrayugARi"] ∧
    nominal "Kara" "yuge" "a" .inflection = ["KarayugeRa"] ∧
    nominal "pra" "vapA" "i" .num = ["pravapAni", "pravapARi"] ∧
    nominal "pra" "ha" "O" .other = ["prahanO"] := by decide

/-! ## 8.4.14–18
Preverbs are represented by a small inventory including controls with no
effective trigger. For 8.4.14 the input is the actual citation with initial
ṇ or n. Cases with separate exceptions in 8.4.33, 36 are outside this model.
The link to the particular root matters even within compounds. -/
inductive Preverb where
  | pra | pari | paraa | upa | prati

def Preverb.text : Preverb → String
  | .pra => "pra"
  | .pari => "pari"
  | .paraa => "parA"
  | .upa => "upa"
  | .prati => "prati"

def initialN (p : Preverb) (linked : Bool) (citation rest : String) : List String :=
  edit p.text "" rest
    (if linked && citation.toList.head? == some 'R' then .change else .keep)

-- coverage: 8.4.14 | citationContrast | Root-initial n in finite and compound examples depends on original ṇ and the preverb's attachment.
theorem citationContrast :
    initialN .pra true "Ram" "amati" = ["praRamati"] ∧
    initialN .pari true "RI" "AyakaH" = ["pariRAyakaH"] ∧
    initialN .pra false "RI" "AyakaH" = ["pranAyakaH"] ∧
    initialN .pra true "nard" "ardati" = ["pranardati"] ∧
    initialN .upa true "Ram" "amati" = ["upanamati"] := by decide

/-- Marked class signs śnu and śnā, with their attested strong/weak vowels. -/
def classN (p : Preverb) (root sign grade ending : String) : List String :=
  let hi := root == "hi" && sign == "Snu" && (grade == "u" || grade == "o")
  let mi := root == "mI" && sign == "SnA" && (grade == "A" || grade == "I")
  edit p.text root (grade ++ ending) (if hi || mi then .change else .keep)

-- coverage: 8.4.15 | classAlternation | The n of hi plus śnu and mī plus śnā changes with both cited grades.
theorem classAlternation :
    classN .pra "hi" "Snu" "o" "ti" = ["prahiRoti"] ∧
    classN .pra "hi" "Snu" "u" "taH" = ["prahiRutaH"] ∧
    classN .pra "mI" "SnA" "A" "ti" = ["pramIRAti"] ∧
    classN .pra "mI" "SnA" "I" "taH" = ["pramIRItaH"] ∧
    classN .pra "mI" "other" "I" "taH" = ["pramInItaH"] := by decide

/-- Only the imperative operation is tested here. Nominal āni may separately
receive optional ṇatva from 8.4.11, as in compound_examples. -/
def ani (p : Preverb) (base : String) (lot : Bool) : List String :=
  edit p.text (base ++ "A") "i" (if lot then .change else .keep)

-- coverage: 8.4.16 | lotContrast | The āni of loṭ after a transparent base contrasts with homophonous nominal material.
theorem lotContrast :
    ani .pra "vap" true = ["pravapARi"] ∧
    ani .pari "y" true = ["pariyARi"] ∧
    ani .pra "vap" false = ["pravapAni"] ∧
    ani .pra "pac" true = ["prapacAni"] := by decide

/-- Direct ni before simple roots. Keys omit markers except in māṅ and meṅ,
and preserve lexical initial k/kh and final ṣ. The ghu designation is supplied
by the lexicon. No intervening augment or intensive is treated here. -/
def niRoots : List String :=
  ["gad", "nad", "pat", "pad", "mAN", "meN", "so", "han", "yA", "vA",
   "drA", "psA", "vap", "vah", "Sam", "ci", "dih"]

def ni (p : Preverb) (key surface : String) (ghu : Bool := false) : List String :=
  let blocked := key.toList.head? == some 'k' || key.toList.head? == some 'K' ||
    key.toList.getLast? == some 'z'
  let t := if ghu || niRoots.contains key then Treatment.change
    else if blocked then .keep else .both
  edit p.text "" ("i" ++ surface) t

private theorem niHasVowel (surface : String) : "i" ++ surface ≠ "" := by
  intro he
  have hl := congrArg String.length he
  simp at hl
  exact (by decide : "i".length ≠ 0) hl.1

/-- The lexical class and the citation control obligatoriness. Any surface
realization of a listed root receives the same prefix. -/
theorem niMandatory (p : Preverb) (key surface : String) (ghu : Bool)
    (h : reaches p.text "" = true) (hk : ghu = true ∨ key ∈ niRoots) :
    ni p key surface ghu = [p.text ++ "R" ++ ("i" ++ surface)] := by
  simp [ni, hk, edit, h, niHasVowel, Treatment.variants]

theorem niResidual (p : Preverb) (key surface : String)
    (h : reaches p.text "" = true) (hk : key ∉ niRoots)
    (hk₁ : key.toList.head? ≠ some 'k') (hk₂ : key.toList.head? ≠ some 'K')
    (hz : key.toList.getLast? ≠ some 'z') :
    ni p key surface false =
      [p.text ++ "n" ++ ("i" ++ surface), p.text ++ "R" ++ ("i" ++ surface)] := by
  simp only [ni, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq, hk,
    beq_iff_eq, hk₁, hk₂, hz, Bool.or_eq_true, if_false, or_self]
  simp [edit, h, niHasVowel, Treatment.variants]

-- coverage: 8.4.17 | listedNi | Mandatory change of preverb ni before selected listed roots and a ghu root, with trigger control.
theorem listedNi :
    ni .pra "gad" "gadati" = ["praRigadati"] ∧
    ni .pari "pad" "padyate" = ["pariRipadyate"] ∧
    ni .pra "DA" "daDAti" true = ["praRidaDAti"] ∧
    ni .pra "nad" "nadati" = ["praRinadati"] ∧
    ni .pra "ci" "cinoti" = ["praRicinoti"] ∧
    ni .upa "gad" "gadati" = ["upanigadati"] := by decide

-- coverage: 8.4.18 | residualNi | Residual ni alternates except before original k, kh or final ṣ, even with changed surface forms.
theorem residualNi :
    ni .pra "pac" "pacati" = ["pranipacati", "praRipacati"] ∧
    ni .pra "kf" "cakAra" = ["pranicakAra"] ∧
    ni .pra "KAd" "caKAda" = ["pranicaKAda"] ∧
    ni .pra "piz" "pekzyati" = ["pranipekzyati"] ∧
    ni .pra "viS" "vekzyati" = ["pranivekzyati", "praRivekzyati"] := by decide

/-! ## 8.4.19–21
For √an the left input already reflects coalescence, e.g. pra + a → prā.
The cited forms have one intervening vowel, avoiding the disputed pari + an
case. The surviving final nasal in the vocative is exceptional to 8.4.37. -/
inductive BreathForm where
  | internal (rest : String)
  | vocative
  | reduplicated (rest : String)

def breathe (joined : String) (form : BreathForm) : List String :=
  let nasals := if reaches joined "" then Treatment.change else Treatment.keep
  match form with
  | .internal r => edit joined "" r .change
  | .vocative => nasals.variants.map (fun n => joined ++ n)
  | .reduplicated r => nasals.variants.map (fun n => joined ++ n ++ "i" ++ n ++ r)

-- coverage: 8.4.19 | internalAn | Internal n of √an with the coalesced preverbs pra and parā and a nontrigger control.
theorem internalAn :
    breathe "prA" (.internal "iti") = ["prARiti"] ∧
    breathe "parA" (.internal "iti") = ["parARiti"] ∧
    breathe "upA" (.internal "iti") = ["upAniti"] := by decide

-- coverage: 8.4.20 | finalAn | Surviving final n of vocative √an changes where the ordinary word-final operation would preserve it.
theorem finalAn (s : String) (h : reaches s "" = true) :
    breathe s .vocative = [s ++ "R"] ∧ edit s "" "" .change = [s ++ "n"] := by
  simp [breathe, h, Treatment.variants, final_preserves]

-- coverage: 8.4.21 | pairedAn | Both copies in reduplicated √an change together across i for arbitrary material following the pair.
theorem pairedAn (s r : String) (h : reaches s "" = true) :
    breathe s (.reduplicated r) = [s ++ "R" ++ "i" ++ "R" ++ r] := by
  simp [breathe, h, Treatment.variants]

theorem an_examples :
    breathe "prA" .vocative = ["prAR"] ∧
    breathe "parA" .vocative = ["parAR"] ∧
    breathe "prA" (.reduplicated "izati") = ["prARiRizati"] ∧
    breathe "parA" (.reduplicated "at") = ["parARiRat"] ∧
    reaches "prA" "ni" = false := by decide

/-! ## 8.4.22–25
The √han input splits immediately before its own nasal. Its preverb
includes any coalesced augment, e.g. prā-. For antar we
restrict √han to the non-v/m examples and exclude separately listed names. -/
def shortA (before : String) : Bool := before.toList.getLast? == some 'a'

def beforeVM (rest : String) : Bool :=
  rest.toList.head? == some 'v' || rest.toList.head? == some 'm'

def han (preverb before rest : String) : List String :=
  let t := if shortA before then
      (if beforeVM rest then Treatment.both else .change)
    else .keep
  edit preverb before rest t

theorem hanDistribution (s b r : String) (ha : shortA b = true)
    (h : reaches s b = true) (hr : r ≠ "") :
    han s b r = if beforeVM r then [s ++ b ++ "n" ++ r, s ++ b ++ "R" ++ r]
                else [s ++ b ++ "R" ++ r] := by
  cases hv : beforeVM r <;> simp [han, ha, hv, edit, h, hr, Treatment.variants]

-- coverage: 8.4.22 | shortHan | Short a preceding the n of √han, with long ā and deleted vowel controls, outside v and m.
theorem shortHan :
    han "pra" "ha" "yate" = ["prahaRyate"] ∧
    han "pari" "ha" "anam" = ["parihaRanam"] ∧
    han "pra" "G" "anti" = ["praGnanti"] ∧
    han "prA" "GA" "i" = ["prAGAni"] := by decide

-- coverage: 8.4.23 | alternateHan | Before v or m the short-a case of √han offers both nasals.
theorem alternateHan :
    han "pra" "ha" "vaH" = ["prahanvaH", "prahaRvaH"] ∧
    han "pari" "ha" "maH" = ["parihanmaH", "parihaRmaH"] ∧
    han "upa" "ha" "vaH" = ["upahanvaH"] := by decide

inductive AfterAntar where
  | han (before : String)
  | ayana

def antar (place : Bool) (form : AfterAntar) (rest : String) : List String :=
  let (b, ok) := match form with
    | .han before => (before, shortA before)
    | .ayana => ("aya", true)
  edit "antar" b rest (if ok && !place then .change else .keep)

theorem placeBlocksBoth (form : AfterAntar) (r : String) :
    antar true form r =
      ["antar" ++ (match form with | .han b => b | .ayana => "aya") ++ "n" ++ r] := by
  cases form <;> simp [antar, edit, Treatment.variants]

-- coverage: 8.4.24 | antarHan | Non-place use of antar plus √han retains the short-a restriction and changes only the root nasal.
theorem antarHan :
    antar false (.han "ha") "anam" = ["antarhaRanam"] ∧
    antar true (.han "ha") "anam" = ["antarhananam"] ∧
    antar false (.han "G") "anti" = ["antarGnanti"] := by decide

-- coverage: 8.4.25 | antarAyana | The place sense also blocks the change in antar plus ayana.
theorem antarAyana (r : String) (hr : r ≠ "") :
    antar false .ayana r = ["antarayaR" ++ r] ∧
    antar true .ayana r = ["antarayan" ++ r] := by
  have h : reaches "antar" "aya" = true := by decide
  simp [antar, edit, h, hr, Treatment.variants]

/-! ## 8.4.26–28
An avagraha is supplied as a marked compound division in the Vedic recitation.
For nas the source is a verbal root with its ending, or a separate word.
The spelling after n is provided independently (e.g. as, aḥ, o). -/
def vedicCompound (vedic divided : Bool) (first b r : String) : List String :=
  let applies := vedic && divided && first.toList.getLast? == some 'f'
  edit first b r (if applies then .change else .keep)

-- coverage: 8.4.26 | vedicDivision | Vedic ṛ-final first member at a marked division, including register and boundary controls.
theorem vedicDivision :
    vedicCompound true true "nf" "ma" "AH" = ["nfmaRAH"] ∧
    vedicCompound true true "pitf" "yA" "am" = ["pitfyARam"] ∧
    vedicCompound false true "pitf" "yA" "am" = ["pitfyAnam"] ∧
    vedicCompound true false "pitf" "yA" "am" = ["pitfyAnam"] ∧
    vedicCompound true true "guru" "yA" "am" = ["guruyAnam"] := by decide

inductive NasSource where
  | verb (root ending : String)
  | word (text : String)

def pronounNas (vedic : Bool) (src : NasSource) (rest : String) : List String :=
  let (word, ok) := match src with
    | .verb root ending => (root ++ ending, pending root && ending.toList.all transparent)
    | .word s => (s, s == "uru" || s == "zu")
  edit word "" rest (if vedic && ok then .change else .keep)

-- coverage: 8.4.27 | vedicNas | Vedic enclitic nas after a root-internal cause, uru or ṣu, excluding a trigger in the ending alone.
theorem vedicNas :
    pronounNas true (.verb "rakz" "A") "aH" = ["rakzARaH"] ∧
    pronounNas true (.verb "Sikz" "A") "o" = ["SikzARo"] ∧
    pronounNas true (.word "uru") "as" = ["uruRas"] ∧
    pronounNas true (.word "zu") "aH" = ["zuRaH"] ∧
    pronounNas false (.word "zu") "aH" = ["zunaH"] ∧
    pronounNas true (.verb "pa" "ra") "aH" = ["paranaH"] := by decide

/-- Bahulam in the supplied reading. We project over *different* attestations
of pra + nas in the Vedic examples. This is not free choice for every verse.
The nāsikā substitute in the secular example has a different scope.
An empty list means that this small collection makes no prediction. -/
inductive NasUse where
  | vedicPronoun | classicalNose

def attestedNas (p : Preverb) (useOfNas : NasUse) (rest : String) : List String :=
  if p.text != "pra" then [] else
  match useOfNas with
  | .vedicPronoun =>
    if rest == "aH" || rest == "o" then edit p.text "" rest .both else []
  | .classicalNose => if rest == "asam" then edit p.text "" rest .change else []

-- coverage: 8.4.28 | praNas | Across attested pra plus pronominal no or naḥ both outcomes occur, with a separate secular nose compound.
theorem praNas :
    attestedNas .pra .vedicPronoun "o" = ["prano", "praRo"] ∧
    attestedNas .pra .vedicPronoun "aH" = ["pranaH", "praRaH"] ∧
    attestedNas .pra .classicalNose "asam" = ["praRasam"] ∧
    attestedNas .pra .vedicPronoun "asam" = [] := by decide

/-! ## 8.4.29–30
The target belongs to a kṛt suffix and the pre-n part includes the base
and any intervening suffix material. The derivational origin in ṇic is
retained even with a passive marker intervening. Root-specific overrides
of 8.4.31–34 and the separate nirviṇṇa case are excluded. -/
def krtN (p : Preverb) (nic : Bool) (b r : String) : List String :=
  let vocalic := vowel (b.toList.getLast?.getD '_')
  let t := if vocalic then (if nic then Treatment.both else .change) else .keep
  edit p.text b r t

-- coverage: 8.4.29 | postVocalicKrt | Postvocalic kṛt n with a triggering preverb and an ordinary base outside subsequent exceptions.
theorem postVocalicKrt (p : Preverb) (b r : String)
    (hv : vowel (b.toList.getLast?.getD '_') = true)
    (h : reaches p.text b = true) (hr : r ≠ "") :
    krtN p false b r = [p.text ++ b ++ "R" ++ r] := by
  unfold krtN
  rw [hv]
  simp [edit, h, hr, Treatment.variants]

-- coverage: 8.4.30 | nicKrt | In the same postvocalic environment derivation from ṇic gives two forms.
theorem nicKrt (p : Preverb) (b r : String)
    (hv : vowel (b.toList.getLast?.getD '_') = true)
    (h : reaches p.text b = true) (hr : r ≠ "") :
    krtN p true b r = [p.text ++ b ++ "n" ++ r, p.text ++ b ++ "R" ++ r] := by
  unfold krtN
  rw [hv]
  simp [edit, h, hr, Treatment.variants]

theorem krt_examples :
    krtN .pra false "yA" "am" = ["prayARam"] ∧
    krtN .pra false "mag" "aH" = ["pramagnaH"] ∧
    krtN .pari false "Bug" "aH" = ["pariBugnaH"] ∧
    krtN .pra true "yApa" "am" = ["prayApanam", "prayApaRam"] ∧
    krtN .pra true "yApyamA" "am" = ["prayApyamAnam", "prayApyamARam"] := by decide

end Panini.Batch.B198
