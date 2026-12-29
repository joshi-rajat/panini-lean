import Std

/-!
# Local affix operations, 2.4.67–85 and the heading 3.1.1

The pinned enumeration gives rows 601–620 of
https://github.com/ashtadhyayi-com/data/blob/1ad4bfdf66bf73763e4be689d37382e46288bfe4/sutraani/data.txt .
For the interpretation, examples, and lexical contrasts throughout 2.4 see
Jayāditya's Kāśikāvṛtti ad loc.
https://sa.wikisource.org/wiki/काशिका/द्वितीयोऽध्यायः/चतुर्थः_पादः
and Haradatta's Padamañjarī
https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/द्वितीयोऽध्यायः/चतुर्थः_पादः .

These functions act at one already parsed morphological site. Lists of
outcomes encode alternative local derivations. A retained affix can undergo
other rules later. Strings are normalized IAST. No general sandhi, root
gradation, accent, generation of the input affixes or full gaṇapāṭha is
assumed. In particular the examples under bahulam are deliberately local.
-/

namespace Panini.Batch.B031

inductive Num where
  | sg | du | pl
  deriving DecidableEq, Repr

inductive Action where
  | keep | luk | shlu | replaceAm
  deriving DecidableEq, Repr

/-- A whole affix has at most one surviving token here. -/
def Action.visible (a : Action) (original : String) : List String :=
  match a with
  | .keep => [original]
  | .luk | .shlu => []
  | .replaceAm => ["am"]

/-! ## Gotra, 2.4.67–70

Work with non-feminine gotra expressions where number counts the
descendants themselves. Exclude a further affix blocking luk by 4.1.89.
The coordinate pairs here are listed in their cited order. Each member
is tested at its own position. No claim about mixed optional derivations.
-/

inductive Founder where
  | gopavana | shigru | harita | tika | kitava | upaka | lamaka
  | pandaraka | andaraka | agastya | kundini
  deriving DecidableEq, Repr

inductive GotraForm where
  | alone (f : Founder)
  | pair (left right : Founder)
  deriving DecidableEq, Repr

def GotraForm.members : GotraForm → List Founder
  | .alone f => [f]
  | .pair x y => [x, y]

def GotraForm.listedPair : GotraForm → Bool
  | .pair .tika .kitava | .pair .upaka .lamaka => true
  | _ => false

/-- The two sample exceptions and an unblocked member of the same
añ class. Agastya and Kuṇḍinī have aṇ and yañ respectively. -/
def hasAnj (f : Founder) : Bool :=
  f ∈ [.gopavana, .shigru, .harita]

def upakaGroup (f : Founder) : Bool :=
  f ∈ [.upaka, .lamaka, .pandaraka, .andaraka]

def gotraActions (f : Founder) (n : Num) (listedPair : Bool) : List Action :=
  if n ≠ .pl then [.keep]
  else if f ∈ [Founder.gopavana, .shigru] then [.keep]
  else if listedPair then [.luk]
  else if upakaGroup f then [.keep, .luk]
  else if hasAnj f || f ∈ [Founder.agastya, .kundini] then [.luk]
  else [.keep]

/-- One list of options per position. -/
def gotra (form : GotraForm) (n : Num) : List (List Action) :=
  form.members.map fun f => gotraActions f n form.listedPair

-- coverage: 2.4.67 | anj_exception | Gopavana and Śigru resist plural añ loss, Harita does not.
theorem anj_exception (f : Founder) (h : hasAnj f = true) :
    gotra (.alone f) .pl = [[.keep]] ↔ f = .gopavana ∨ f = .shigru := by
  cases f <;> first | contradiction | decide

-- coverage: 2.4.68 | both_members | Both positions lose their gotra affix in the two listed plural dvandvas, even in the Upaka overlap.
theorem both_members (form : GotraForm) (h : form.listedPair = true) (n : Num) :
    gotra form n = [[.luk], [.luk]] ↔ n = .pl := by
  cases form with
  | alone => contradiction
  | pair x y =>
    have hp : (x = .tika ∧ y = .kitava) ∨ (x = .upaka ∧ y = .lamaka) := by
      unfold GotraForm.listedPair at h
      split at h <;> simp_all
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases n <;> decide

-- coverage: 2.4.69 | upaka_variation | Optional loss outside listed pairs, including a coordinate example outside the mandatory list.
theorem upaka_variation (f : Founder) (h : upakaGroup f = true) :
    gotra (.alone f) .pl = [[.keep, .luk]] ∧
    gotra (.pair .pandaraka .andaraka) .pl = [[.keep, .luk], [.keep, .luk]] ∧
    gotra (.pair .upaka .lamaka) .pl = [[.luk], [.luk]] := by
  cases f <;> first | contradiction | decide

/-- For the two exceptional stems record whether the affix was elided,
then supply the residue only on that branch. The marker c of kuṇḍinac
is left out of the visible stem. -/
def exceptionalResidue (f : Founder) (n : Num) : Option String :=
  if .luk ∈ gotraActions f n false then
    match f with
    | .agastya => some "agasti"
    | .kundini => some "kuṇḍina"
    | _ => none
  else none

-- coverage: 2.4.70 | residues | The Agastya and Kuṇḍinī stem changes accompany plural luk only, in the restricted gotra domain.
theorem residues (n : Num) :
    (exceptionalResidue .agastya n, exceptionalResidue .kundini n) =
      if n = .pl then (some "agasti", some "kuṇḍina") else (none, none) := by
  cases n <;> decide

/-! ## Internal and external nominal endings, 2.4.71 and 2.4.82–84

The internal operation has a separate domain from the external one.
Compounds with independent aluk prescriptions are excluded. Sites in
the external operation already have the avyaya analysis when appropriate.
We retain the formal āp candidate, without asserting its prior generation.
-/

inductive Case where
  | nom | acc | ins | dat | abl | gen | loc
  deriving DecidableEq, Repr

inductive NominalAffix where
  | sup (gramCase : Case) (number : Num)
  | ap | other
  deriving DecidableEq, Repr

inductive Site where
  | inDhatu | inPratipadika | independent
  deriving DecidableEq, Repr

def internal : Site → NominalAffix → Action
  | .inDhatu, .sup .. | .inPratipadika, .sup .. => .luk
  | _, _ => .keep

-- coverage: 2.4.71 | internal_luk | Whole sup loss exactly at a root-internal or stem-internal position, excluding independent aluk prescriptions.
theorem internal_luk (s : Site) (a : NominalAffix) (token : String) :
    (internal s a).visible token = [] ↔
      (s = .inDhatu ∨ s = .inPratipadika) ∧ ∃ c n, a = .sup c n := by
  cases s <;> cases a <;> simp [internal, Action.visible]

inductive CompoundKind where
  | proximity | prosperity | river | numeralMember
  deriving DecidableEq, Repr

inductive Host where
  | ordinary | simpleAvyaya
  | avyayibhava (stem : String) (kind : CompoundKind)
  deriving DecidableEq, Repr

/-- In the Kāśikā examples upakumbha is the proximity type. The other
three readings have obligatory am for the locative. -/
def aFinalCases (k : CompoundKind) : Case → List Action
  | .abl => [.keep]
  | .ins => [.keep, .replaceAm]
  | .loc => if k = .proximity then [.keep, .replaceAm] else [.replaceAm]
  | _ => [.replaceAm]

def external : Host → NominalAffix → List Action
  | .ordinary, _ | _, .other => [.keep]
  | .avyayibhava stem k, .sup c _ =>
    if stem.toList.getLast? = some 'a' then aFinalCases k c else [.luk]
  | _, _ => [.luk]

-- coverage: 2.4.82 | avyaya_elision | Formal āp and all sup positions disappear after a simple indeclinable, leaving unrelated affixes visible.
theorem avyaya_elision (a : NominalAffix) (token : String) :
    (external .simpleAvyaya a).map (fun x => x.visible token) = [[]] ↔
    a = .ap ∨ ∃ c n, a = .sup c n := by
  cases a <;> simp [external, Action.visible]

-- coverage: 2.4.83 | no_loss_after_a | Final short a blocks sup loss in the modeled avyayībhāva types, with am available exactly off the ablative.
theorem no_loss_after_a (stem : String) (k : CompoundKind) (c : Case) (n : Num)
    (a : stem.toList.getLast? = some 'a') :
    .luk ∉ external (.avyayibhava stem k) (.sup c n) ∧
    (.replaceAm ∈ external (.avyayibhava stem k) (.sup c n) ↔ c ≠ .abl) ∧
    external (.avyayibhava stem k) (.sup .abl n) = [.keep] := by
  simp only [external, if_pos a]
  cases c <;> cases k <;> decide

example (n : Num) (k : CompoundKind) : external (.avyayibhava "adhistri" k) (.sup .abl n) = [.luk] := by
  rfl

-- coverage: 2.4.84 | varied_am | The two am alternatives occur in instrumental and proximity locative, with the cited forced locative subclasses.
theorem varied_am (stem : String) (k : CompoundKind) (c : Case) (n : Num)
    (a : stem.toList.getLast? = some 'a') :
    external (.avyayibhava stem k) (.sup c n) = [.keep, .replaceAm] ↔
      c = .ins ∨ (c = .loc ∧ k = .proximity) := by
  simp only [external, if_pos a]
  cases c <;> cases k <;> decide

example : external (.avyayibhava "upakumbha" .proximity) (.sup .loc .sg) =
      [.keep, .replaceAm] ∧
    external (.avyayibhava "sumadra" .prosperity) (.sup .loc .sg) = [.replaceAm] := by
  decide

/-! ## Śap and yaṅ, 2.4.72–76

For the two different suppressions in the Vedic examples see the
Nyāsa on 2.4.73 and 2.4.76, including the reading vivakti.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.73.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.76.htm
For yaṅ before the actual affix ac and the additional finite examples see
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.74.htm .
-/

inductive Root where
  | ad | han | dvish | vash | vac | shi
  | hu | bhr | da | dha | trai | pac
  deriving DecidableEq, Repr

inductive Gana where
  | bhvadi | adadi | juhotyadi
  deriving DecidableEq, Repr

def gana : Root → Gana
  | .ad | .han | .dvish | .vash | .vac | .shi => .adadi
  | .hu | .bhr | .da | .dha => .juhotyadi
  | .trai | .pac => .bhvadi

def shap (r : Root) : Action :=
  match gana r with
  | .adadi => .luk
  | .juhotyadi => .shlu
  | .bhvadi => .keep

/-- Observe the surviving marker and the doubling trigger of 6.1.10.
This computes no phonology of the reduplicant. -/
def shapView (a : Action) : List String × Bool :=
  (a.visible "śap", decide (a = .shlu))

-- coverage: 2.4.72 | adadi_silent | In the sampled primary present classes adādi alone has silent śap without the ślu doubling trigger.
theorem adadi_silent (r : Root) :
    shapView (shap r) = ([], false) ↔ gana r = .adadi := by
  cases r <;> decide

-- coverage: 2.4.75 | juhotyadi_silent | In the sampled present classes juhotyādi alone combines silent śap with the ślu doubling trigger.
theorem juhotyadi_silent (r : Root) :
    shapView (shap r) = ([], true) ↔ gana r = .juhotyadi := by
  cases r <;> decide

/-- Exceptional witnesses only. None leaves the Vedic question open.
Here hanati, śayate and trādhvam illustrate 73. Dāti, dhāti, vivaṣṭi
and vivakti illustrate 76. -/
def vedicShap : Root → Option Action
  | .han | .shi => some .keep
  | .trai | .da | .dha => some .luk
  | .vash | .vac => some .shlu
  | _ => none

-- coverage: 2.4.73 | vedic_luk_shift | The han and śī witnesses restore śap, while trai loses the normally overt marker.
theorem vedic_luk_shift (r : Root) :
    (shap r = .luk ∧ vedicShap r = some .keep ↔ r = .han ∨ r = .shi) ∧
    (shap r = .keep ∧ vedicShap r = some .luk ↔ r = .trai) := by
  cases r <;> decide

-- coverage: 2.4.76 | vedic_doubling_shift | Four cited Vedic witnesses reverse the ślu trigger with the same empty visible marker.
theorem vedic_doubling_shift (r : Root) :
    vedicShap r = some (if shap r = .shlu then .luk else .shlu) ∧
      (shapView (shap r)).1 = [] ↔
    r = .da ∨ r = .dha ∨ r = .vash ∨ r = .vac := by
  cases r <;> decide

inductive IntensiveRoot where
  | lu | pu | lap | vad
  deriving DecidableEq, Repr

inductive Following where
  | pacadiAc | an | finite
  deriving DecidableEq, Repr

/-- One attested route to luk. The finite branch is limited to lālapīti
and vāvadīti. The aṇ control has the same onset as ac. Absence means
no license from this fragment. -/
def yangLuk (r : IntensiveRoot) (f : Following) : Option Action :=
  if f = .pacadiAc then some .luk
  else if f = .finite ∧ (r = .lap ∨ r = .vad) then some .luk
  else none

-- coverage: 2.4.74 | intensive_luk | The ac affix licenses yaṅ loss, with two further finite witnesses and a vowel-initial control.
theorem intensive_luk (r : IntensiveRoot) :
    (yangLuk r .pacadiAc).map (fun a => a.visible "yaṅ") = some [] ∧
    yangLuk r .an = none ∧
    (yangLuk r .finite = some .luk ↔ r = .lap ∨ r = .vad) := by
  cases r <;> decide

/-! ## Sic after the root, 2.4.77–79

The same ending features are used below for luṭ. Person is numbered
in the modern English convention, so Pāṇini's prathama is third.
The root identity precedes transformations that might make two forms
look alike. In particular gā from iṇ differs from singing, and pā
'drink' differs from 'protect'. Dhēṭ participates in the ghu proposal
but has a later option under 78. Only dā, dhā and dheṭ represent ghu.
The input here has already selected sic.
-/

inductive Pada where
  | parasmai | atmane
  deriving DecidableEq, Repr

inductive Person where
  | third | second | first
  deriving DecidableEq, Repr

structure Ending where
  pada : Pada
  person : Person
  number : Num
  deriving DecidableEq, Repr

inductive SicRoot where
  | gaFromI | gaSing | stha | da | dha | dhet | paDrink | paProtect | bhu
  | ghra | sha | cha | sa | tan | san | pac
  deriving DecidableEq, Repr

def rule77 (r : SicRoot) : Bool :=
  r ∈ [.gaFromI, .stha, .da, .dha, .dhet, .paDrink, .bhu]

def rule78 (r : SicRoot) : Bool :=
  r ∈ [.ghra, .dhet, .sha, .cha, .sa]

def sic (r : SicRoot) (e : Ending) : List Action :=
  match e.pada with
  | .parasmai =>
    if rule78 r then [.keep, .luk]
    else if rule77 r then [.luk] else [.keep]
  | .atmane =>
    if r ∈ [SicRoot.tan, .san] ∧ e.number = .sg ∧ e.person ≠ .first then [.keep, .luk]
    else [.keep]

-- coverage: 2.4.77 | mandatory_sic | Mandatory sic loss in the parasmaipada sample after resolving the dheṭ exception and homonyms.
theorem mandatory_sic (r : SicRoot) (p : Person) (n : Num) :
    sic r ⟨.parasmai, p, n⟩ = [.luk] ↔
      r ∈ [SicRoot.gaFromI, .stha, .da, .dha, .paDrink, .bhu] := by
  change sic r ⟨.parasmai, .third, .sg⟩ = _ ↔ _
  cases r <;> decide

example : sic .gaSing ⟨.parasmai, .third, .sg⟩ = [.keep] ∧
    sic .paProtect ⟨.parasmai, .third, .sg⟩ = [.keep] ∧
    sic .gaFromI ⟨.atmane, .third, .du⟩ = [.keep] := by
  decide

-- coverage: 2.4.78 | optional_sic | Exactly five roots offer two parasmaipada sic outcomes, including the overlap with 77.
theorem optional_sic (r : SicRoot) (p : Person) (n : Num) :
    sic r ⟨.parasmai, p, n⟩ = [.keep, .luk] ↔
      r = .ghra ∨ r = .dhet ∨ r = .sha ∨ r = .cha ∨ r = .sa := by
  change sic r ⟨.parasmai, .third, .sg⟩ = _ ↔ _
  cases r <;> decide

theorem sic_overlap (r : SicRoot) :
    (rule77 r = true ∧ rule78 r = true) ↔ r = .dhet := by
  cases r <;> decide

-- coverage: 2.4.79 | middle_sic | Only the third and second singular middle endings permit the tan and san option.
theorem middle_sic (r : SicRoot) (p : Person) (n : Num) :
    .luk ∈ sic r ⟨.atmane, p, n⟩ ↔
      (r = .tan ∨ r = .san) ∧ n = .sg ∧ (p = .third ∨ p = .second) := by
  cases p <;> simp [sic] <;> split <;> simp_all

example : sic .tan ⟨.parasmai, .second, .pl⟩ = [.keep] ∧
    sic .tan ⟨.atmane, .second, .sg⟩ = [.keep, .luk] ∧
    sic .tan ⟨.atmane, .third, .sg⟩ = [.keep, .luk] := by
  decide

/-! ## Earlier cli versus perfect liṭ, 2.4.80–81

For 80 the target is cli before its substitution by sic. The root
spelling is already normalized (both vṛ roots have that spelling).
The sample domain of registers contrasts mantra with ordinary language,
leaving aside the extension to Brāhmaṇa passages. For 81 we distinguish
the perfect marker ām from a root that merely ends with those sounds.
See also https://sanskritdictionary.com/panini/2-4-81 .
-/

inductive Register where
  | mantra | ordinary
  deriving DecidableEq, Repr

inductive Predecessor where
  | root (stem : String)
  | withAm (stem : String)
  deriving DecidableEq, Repr

inductive LiSite where
  | cli (root : String)
  | lit (left : Predecessor)
  deriving DecidableEq, Repr

def cliLexicon : List String :=
  ["ghas", "hvṛ", "naś", "vṛ", "dah", "vṛc", "kṛ", "gam", "jan"]

def li (reg : Register) (site : LiSite) : Action :=
  match site with
  | .cli r =>
    if reg = .mantra ∧ (r ∈ cliLexicon ∨ r.toList.getLast? = some 'ā') then .luk
    else .keep
  | .lit (.withAm _) => .luk
  | .lit (.root _) => .keep

-- coverage: 2.4.80 | cli_loss | At the cli stage the mantra rule targets the specified roots and roots in long ā.
theorem cli_loss (reg : Register) (r : String) :
    (li reg (.cli r)).visible "cli" = [] ↔
      reg = .mantra ∧ (r ∈ cliLexicon ∨ r.toList.getLast? = some 'ā') := by
  simp only [li]
  split <;> simp_all [Action.visible]

example : li .mantra (.cli "prā") = .luk ∧ li .mantra (.cli "gam") = .luk ∧
    li .mantra (.cli "pac") = .keep ∧ li .ordinary (.cli "gam") = .keep := by
  decide

-- coverage: 2.4.81 | perfect_loss | Liṭ elision depends on a preceding morphological ām and does not inherit the mantra restriction.
theorem perfect_loss (reg : Register) (left : Predecessor) :
    (li reg (.lit left)).visible "liṭ" = [] ↔ ∃ s, left = .withAm s := by
  cases left <;> simp [li, Action.visible]

example : li .ordinary (.lit (.withAm "īkṣ")) = .luk ∧
    li .ordinary (.lit (.root "śām")) = .keep := by
  decide

/-! ## Number correspondence at luṭ, 2.4.85

Compute the replacement before it-marker removal. First and second
person retain their incoming tiṅ slot in this local step.
-/

inductive LutEnding where
  | unchanged (e : Ending)
  | da | rau | ras
  deriving DecidableEq, Repr

def lut (e : Ending) : LutEnding :=
  if e.person = .third then
    match e.number with
    | .sg => .da
    | .du => .rau
    | .pl => .ras
  else .unchanged e

-- coverage: 2.4.85 | lut_correspondence | Across both padas the ḍā, rau and ras replacements coincide exactly at corresponding third-person numbers.
theorem lut_correspondence (p q : Person) (n m : Num) :
    lut ⟨.parasmai, p, n⟩ = lut ⟨.atmane, q, m⟩ ↔
      p = .third ∧ q = .third ∧ n = m := by
  cases p <;> cases q <;> cases n <;> cases m <;> decide

theorem lut_order (v : Pada) :
    [Num.sg, .du, .pl].map (fun n => lut ⟨v, .third, n⟩) = [.da, .rau, .ras] := by
  rfl

/-! ## Scope of pratyaya, 3.1.1

The Kāśikā excludes prakṛti, upapada, upādhi, vikāra and āgama.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.1.htm
https://sanskritvidya.com/panini/3/1/1

Use one-based positions in the pinned source. 620 is the heading itself
and 2440 is 5.4.160. A parser has decomposed each prescription into
individual mentions and instructions. We compute only the designation
contributed by this heading. No transfer of properties from a substituend
is asserted or denied.
-/

inductive Role where
  | introduce | base | upapada | condition | replacement | augment
  deriving DecidableEq, Repr

structure Entry where
  row : Nat
  role : Role
  text : String
  deriving DecidableEq, Repr

def pratyayas (entries : List Entry) : List String :=
  entries.filterMap fun e =>
    if 620 < e.row ∧ e.row ≤ 2440 then
      match e.role with
      | .introduce => some e.text
      | _ => none
    else none

-- coverage: 3.1.1 | pratyaya_scope | Arbitrary parsed instruction lists contribute newly introduced items strictly after the heading through chapter five.
theorem pratyaya_scope (entries : List Entry) (t : String) :
    t ∈ pratyayas entries ↔
      ∃ i, ⟨i, .introduce, t⟩ ∈ entries ∧ 620 < i ∧ i ≤ 2440 := by
  rw [pratyayas, List.mem_filterMap]
  constructor
  · rintro ⟨⟨i, role, s⟩, mem, h⟩
    by_cases b : 620 < i ∧ i ≤ 2440
    · cases role <;> simp [b] at h
      subst t
      exact ⟨i, mem, b⟩
    · simp [b] at h
  · rintro ⟨i, mem, b⟩
    exact ⟨⟨i, .introduce, t⟩, mem, by simp [b]⟩

example : pratyayas [⟨619, .replacement, "ḍā"⟩, ⟨687, .introduce, "śap"⟩,
    ⟨715, .introduce, "anīyar"⟩, ⟨1252, .introduce, "su"⟩] =
      ["śap", "anīyar", "su"] := by
  decide

end Panini.Batch.B031
