import Panini.Derivation.Regional
import Panini.Grammar.Paradigm
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B170
import Panini.Batch.B173

/-!
# Regional adjectives in the śaiṣika domain, 4.2.132–145

The input already has a licensed residual relation, an analysed base in SLP1
and its geographical status. A compound supplies its surface members. We
separate a lexical plural district, a boundary district, a Vāhīka village
outside the special lists, and an ordinary context. These features need
independent evidence. The comparison assumes no other special provisions.
In particular it does not cover birth exceptions of chapter 4.3. Kacchādi,
gahādi and 4.2.142 have B079's four-entry samples. Only the phonological
vṛddha test of B079 is used for 141–142. No supplementary penultimate k
extension of 141, eastern e/o cases or disputed fifth final of 142.

The Kāśikā on 4.2.124 explicitly protects district vuñ against the garta
provision on Traigarta. Its comment on 137 instead gives cha priority over
the Vāhīka village provision. On 140 the edit to rājak matters even when
ordinary vṛddha already gives cha. See
https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/द्वितीयः_पादः
under 124 and 132–145. For the treatment of the final u of Ikṣvāku see
the Nyāsa on 132 and the gaṇa of 6.4.174, at
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.132.htm .

Realization is limited to aṇ, vuñ and cha on the transparent a/ā bases
below, Sindhu, Varṇu, Ikṣvāku and the edited rājak. No accents, arbitrary
internal sandhi, gaṇa inference or alternate regional readings. The
nominatives are illustrative agreements with specific head nouns.
-/

namespace Panini.Derivation.TownForms

open Panini.Batch Panini.Grammar
open B079 (Base Geography Referent Analysis)

inductive Setting where
  | ordinary (g : Geography)
  | vahika (usinara : Bool)
  | district
  | boundary
  deriving DecidableEq, Repr

def Setting.geo : Setting → Geography
  | .ordinary g => g
  | _ => .elsewhere

def Setting.area (c : Setting) : B078.Area :=
  match c.geo with
  | .nonPlace => .nonPlace
  | .eastern => .eastern
  | _ => .otherPlace

/-- Earlier competitors before 132, retaining even the village proposals
whose spelling is outside this fragment. -/
def prior (c : Setting) (b : Base) : List B078.Affix :=
  match c with
  | .ordinary _ => B078.landscape b.sounds c.area false
  | .vahika u => B078.village b.sounds true u
  | .district => B078.district b.sounds c.area .country .lexicalPlural
  | .boundary => B078.district b.sounds c.area .boundaryCountry .ordinary

def stage132 (c : Setting) (b : Base) : List B078.Affix :=
  if c.area ≠ .nonPlace ∧ B078.upadha b.sounds = some 'k' then
    match c with
    | .district => B078.country b.sounds c.area .country .lexicalPlural
    | .boundary => B078.country b.sounds c.area .boundaryCountry .ordinary
    | _ => B078.country b.sounds c.area .village .ordinary
  else prior c b

def project : B078.Affix → Option B079.Affix
  | .aN => some .aN
  | .cha => some .Ca
  | .vuY => some .vuY
  | _ => none

def earlier (c : Setting) (b : Base) (r : Referent) : List Analysis :=
  let raw := String.mk b.sounds
  let country := match b with
    | .simple w => B079.fromCountry w (c.geo != .nonPlace) r
    | _ => none
  match country with
  | some a => [(raw, a)]
  | none => ((stage132 c b).filterMap project).map (raw, ·)

/-- The named conflict of 124 with 137 requires an actual district offer. -/
def protectedDistrict (c : Setting) (b : Base) : Bool :=
  match b with
  | .compound _ "garta" =>
    (c == .boundary) && (prior c b).contains .vuY
  | _ => false

def select (c : Setting) (b : Base) (r : Referent) : List Analysis :=
  if protectedDistrict c b then [(String.mk b.sounds, .vuY)]
  else match B079.chaOffers c.geo b r with
    | [] => earlier c b r
    | xs => xs

def suffix : B079.Affix → Option (B170.Marker × List Char)
  | .aN => some (.nit, ['a'])
  | .vuY => some (.nyit, B159.glideAffix true ['v','u'])
  | .Ca => some (.plain, B159.expandInitial ['C','a'])
  | _ => none

/-- The lexical u-loss is not a generalization to other u-stems. -/
def spell (p : Analysis) : Option String := do
  let (marker, v :: rest) ← suffix p.2 | none
  let strong := B170.strengthen (.taddhita marker false) p.1.toList
  let left :=
    if p.2 == .aN && p.1 == "ikzvAku" then strong.dropLast
    else if strong.getLast? == some 'u' then B158.uEdit (.tad .other) strong
    else B158.aiEdit (.tad .other) strong
  return String.mk (B175.joinO left { kind := .other, first := v, rest })

def stems (c : Setting) (b : Base) (r : Referent) : List String :=
  (select c b r).filterMap spell

/-- Single phonemes in the examples, including aspirates and diphthongs. -/
def iast (s : String) : String :=
  String.join (s.toList.map fun
    | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'E' => "ai" | 'O' => "au"
    | 'f' => "ṛ" | 'K' => "kh" | 'C' => "ch" | 'w' => "ṭ" | 'T' => "th"
    | 'S' => "ś" | 'R' => "ṇ" | 'z' => "ṣ" | 'G' => "gh" | 'D' => "dh"
    | 'H' => "ḥ" | 'B' => "bh" | 'W' => "ṭh" | 'N' => "ṅ"
    | c => String.singleton c)

/-- Masculine person, soldier or go, neuter fruits (plural), water,
laughter and speech (singular). For feminine yavāgū the sole attested
agreement modelled here is that of Sālva, with the pre-k change. -/
def agree (b : Base) (r : Referent) (stem : String) : List String :=
  let front := (iast stem).dropRight 1
  match r with
  | .person | .infantry | .cow => [Paradigm.form front .masc .nom .sg]
  | .fruit => [Paradigm.form front .neuter .nom .pl]
  | .gruel =>
    if b = .simple "sAlva" ∧ stem.toList.reverse.take 3 = ['a','k','a'] then
      (B173.feminine (stem.dropRight 3) .simple).map iast
    else []
  | _ => [Paradigm.form front .neuter .nom .sg]

def forms (c : Setting) (b : Base) (r : Referent) : List String :=
  (stems c b r).flatMap (agree b r)

/-! ### Priority and spelling on open classes -/

theorem acceptCha {c : Setting} {b : Base} {r : Referent} {w : String}
    (hp : protectedDistrict c b = false)
    (h : B079.chaOffers c.geo b r = [(w, .Ca)]) :
    select c b r = [(w, .Ca)] := by
  simp [select, hp, h]

-- connects: Panini.Batch.B158 | Panini.Batch.B159 | chaAfter | Combine final a-loss with expansion of cha after an arbitrary prefix and a non-o penult.
theorem chaAfter (xs : List Char) (k : Char) (hk : k ≠ 'o') :
    spell (String.mk (xs ++ [k, 'a']), .Ca) =
      some (String.mk (xs ++ [k, 'I', 'y', 'a'])) := by
  have he := (B158.ai_loss (xs ++ [k]) 'a' (by decide) .other).1
  simp at he
  change some (String.mk (B175.joinO
    (if (xs ++ [k, 'a']).getLast? == some 'u'
      then B158.uEdit (.tad .other) (xs ++ [k, 'a'])
      else B158.aiEdit (.tad .other) (xs ++ [k, 'a']))
    {kind := .other, first := 'I', rest := ['y','a']})) = _
  simp [he, B175.joinO, B175.Affix.text, hk]

-- coverage: 4.2.132 | penultimateK | In geographical contexts the intermediate result on every k-penult is aṇ, before later exceptions.
theorem penultimateK (c : Setting) (hc : c.area ≠ .nonPlace)
    (xs : List Char) (v : Char) :
    stage132 c (.simple (String.mk (xs ++ ['k', v]))) = [.aN] := by
  unfold stage132
  simp only [Base.sounds, String.toList, B078.penultimate, hc, ne_eq,
    not_false_eq_true, true_and, ↓reduceIte]
  cases c <;> apply B078.kOverrides <;> exact hc

-- coverage: 4.2.132 | districtForms | Ikṣvāku displaces ṭhañ and district vuñ successively, with stipulated u-loss. Ṛṣika also yields aṇ.
-- connects: Panini.Batch.B078 | Panini.Grammar.Paradigm | districtForms | Carry competing district offers through grade and nominal agreement.
theorem districtForms :
    B078.uForm "ikzvAku".toList .otherPlace = [.ThaY] ∧
    prior .district (.simple "ikzvAku") = [.vuY] ∧
    select .district (.simple "ikzvAku") .person = [("ikzvAku", .aN)] ∧
    forms .district (.simple "ikzvAku") .person = ["aikṣvākaḥ"] ∧
    prior .district (.simple "fzika") = [.vuY] ∧
    forms .district (.simple "fzika") .person = ["ārṣikaḥ"] := by decide

-- coverage: 4.2.137 | garta | Outside the protected district conflict, every geographical garta compound selects cha, including Vāhīka villages.
theorem garta (c : Setting) (hg : c.geo ≠ .nonPlace) (f : String)
    (r : Referent) (hp : protectedDistrict c (.compound f "garta") = false) :
    select c (.compound f "garta") r = [(f ++ "garta", .Ca)] ∧
    stems c (.compound f "garta") r = [f ++ "gartIya"] := by
  have h := acceptCha hp (B079.garta_member c.geo hg f r).1
  refine ⟨h, ?_⟩
  rw [stems, h]
  have hs : spell (f ++ "garta", .Ca) = some (f ++ "gartIya") := by
    simpa only [List.append_assoc] using chaAfter (f.toList ++ ['g','a','r']) 't' (by decide)
  simp [hs]

-- coverage: 4.2.124 | gartaPriority | At a district boundary with vuñ, a garta compound retains vuñ despite the competing cha.
-- connects: Panini.Batch.B078 | Panini.Batch.B079 | gartaPriority | On the same name, separate the district override, the village precedence and the bahuc construction.
theorem gartaPriority (r : Referent) :
    B079.chaOffers .elsewhere (.compound "trE" "garta") r = [("trEgarta", .Ca)] ∧
    select .boundary (.compound "trE" "garta") r = [("trEgarta", .vuY)] ∧
    prior (.vahika false) (.compound "trE" "garta") = [.ThaY, .YiTha] ∧
    select (.vahika false) (.compound "trE" "garta") r = [("trEgarta", .Ca)] ∧
    select (.ordinary .elsewhere) (.bahuc "garta") r = [("bahugarta", .aN)] := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem gartaForms :
    forms .boundary (.compound "trE" "garta") .person = ["traigartakaḥ"] ∧
    forms (.ordinary .elsewhere) (.compound "vfka" "garta") .water = ["vṛkagartīyam"] ∧
    forms (.ordinary .elsewhere) (.bahuc "garta") .water = ["bāhugartam"] := by decide

-- coverage: 4.2.138 | gahaForms | Four unedited gahādi members have the same masculine forms with or without geography.
theorem gahaForms (g : Geography) :
    B079.gahadi.map (fun w => forms (.ordinary g) (.simple w) .person) =
      [["gahīyaḥ"], ["antaḥsthīyaḥ"], ["samīyaḥ"], ["viṣamīyaḥ"]] := by
  cases g <;> decide

-- coverage: 4.2.139 | easternForms | Every eastern compound with initial kaṭa takes cha, and the Kaṭaghoṣa contrast recovers the region.
theorem easternForms (l : String) (r : Referent) (g : Geography) :
    select (.ordinary .eastern) (.compound "kawa" l) r = [("kawa" ++ l, .Ca)] ∧
    (forms (.ordinary g) (.compound "kawa" "Goza") .water = ["kaṭaghoṣīyam"] ↔
      g = .eastern) := by
  constructor
  · apply acceptCha
    · unfold protectedDistrict
      split <;> rfl
    · exact (B079.eastern_kata l r).1
  · cases g <;> decide

-- coverage: 4.2.140 | kingEdit | Rājan would have cha already. The final replacement distinguishes rājakīyam from a direct attachment.
theorem kingEdit (r : Referent) :
    prior (.ordinary .nonPlace) (.simple "rAjan") = [.cha] ∧
    select (.ordinary .nonPlace) (.simple "rAjan") r = [("rAjak", .Ca)] ∧
    forms (.ordinary .nonPlace) (.simple "rAjan") .water = ["rājakīyam"] ∧
    spell ("rAjan", .Ca) ≠ some "rAjakIya" := by
  exact ⟨by decide, acceptCha rfl (B079.final_k r).1, by decide, by decide⟩

private theorem singleCha {c : Setting} {r : Referent} {w : String}
    (hp : w ≠ "parvata") (hk : w ≠ "rAjan")
    (hm : (B079.chaStem (.simple w), .Ca) ∈ B079.chaOffers c.geo (.simple w) r) :
    select c (.simple w) r = [(w, .Ca)] := by
  apply acceptCha rfl
  simp [B079.chaOffers, hp, B079.chaStem, hk] at hm ⊢
  rw [if_pos hm]
  rfl

-- coverage: 4.2.141 | nameOverride | For every phonologically vṛddha prefix, geographical aka and ika override penultimate k, with unchanged grade and final īya.
-- connects: Panini.Batch.B078 | Panini.Batch.B079 | nameOverride | Compare the penultimate-k result with B079's later geographical exception on an open class.
theorem nameOverride (g : Geography) (hg : g ≠ .nonPlace) (xs : List Char)
    (hx : B079.vrddha xs = true) (v : Char) (hv : v = 'a' ∨ v = 'i') (r : Referent) :
    let w := String.mk (xs ++ [v,'k','a'])
    stage132 (.ordinary g) (.simple w) = [.aN] ∧
    select (.ordinary g) (.simple w) r = [(w, .Ca)] ∧
    stems (.ordinary g) (.simple w) r = [String.mk (xs ++ [v,'k','I','y','a'])] := by
  intro w
  have ha : (Setting.ordinary g).area ≠ .nonPlace := by cases g <;> first | contradiction | decide
  have hk : B078.upadha w.toList = some 'k' := by
    simpa [w] using B078.penultimate (xs ++ [v]) 'k' 'a'
  have hn : w ≠ "parvata" := by intro h; rw [h] at hk; revert hk; decide
  have hr : w ≠ "rAjan" := by intro h; rw [h] at hk; revert hk; decide
  have h := B079.shaped_names g hg xs hx 'a' r [v,'k','a']
    (by rcases hv with rfl | rfl <;> decide)
  have hs := singleCha (c := .ordinary g) hn hr h
  refine ⟨?_, hs, ?_⟩
  · simpa [w] using penultimateK (.ordinary g) ha (xs ++ [v]) 'a'
  · have e : spell (w, .Ca) = some (String.mk (xs ++ [v,'k','I','y','a'])) := by
      simpa [w] using chaAfter (xs ++ [v]) 'k' (by decide)
    simp [stems, hs, e]

-- coverage: 4.2.142 | memberOverride | A phonologically vṛddha first member and a sampled last member displace earlier village or landscape choices.
theorem memberOverride (c : Setting) (hg : c.geo ≠ .nonPlace) (f l : String)
    (hf : B079.vrddha f.toList = true) (hl : l ∈ B079.finals142) (r : Referent) :
    select c (.compound f l) r = [(f ++ l, .Ca)] := by
  apply acceptCha _ (B079.vrddha_compound c.geo hg f l hf hl r)
  simp [B079.finals142] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> rfl

-- coverage: 4.2.141 | shapedExamples | All three endings realized, including kh, on the Kāśikā examples.
-- coverage: 4.2.142 | shapedExamples | Both the Vāhīka village pair and eastern r-penult vuñ yield to cha after dākṣi.
theorem shapedExamples :
    ["ArIhaRaka", "ASvapaTika", "kOwiSiKa"].map
      (fun w => forms (.ordinary .elsewhere) (.simple w) .water) =
      [["ārīhaṇakīyam"], ["āśvapathikīyam"], ["kauṭiśikhīyam"]] ∧
    prior (.vahika false) (.compound "dAkzi" "grAma") = [.ThaY, .YiTha] ∧
    forms (.vahika false) (.compound "dAkzi" "grAma") .water = ["dākṣigrāmīyam"] ∧
    prior (.ordinary .eastern) (.compound "dAkzi" "nagara") = [.vuY] ∧
    forms (.ordinary .eastern) (.compound "dAkzi" "nagara") .water = ["dākṣinagarīyam"] ∧
    forms (.ordinary .elsewhere) (.compound "dakzi" "grAma") .water = ["dākṣigrāmam"] := by
  decide

/-! ### Reading-sensitive choices and their inverse -/

-- coverage: 4.2.133 | regionalAgreement | Agreement with the independent Regional spelling of the four Kacchādi sites before birth exceptions.
-- coverage: 4.2.134 | regionalAgreement | For all eight referents test the human and associated-property switch through final stem realization.
-- connects: Panini.Derivation.Regional | Panini.Batch.B170 | regionalAgreement | The independent spellings agree including first-vowel grade and the u to av path on Sindhu and Varṇu.
theorem regionalAgreement (s : Regional.Site)
    (hs : s ∈ [.kaccha, .sindhu, .varnu, .salva]) (r : Referent) :
    stems (.ordinary .elsewhere) (.simple s.slp) r =
      (Regional.regional s r).map (Regional.spell s) := by
  simp at hs
  rcases hs with rfl | rfl | rfl | rfl <;> cases r <;> decide

def atSite (s : Regional.Site) (r : Referent) : List String :=
  forms (.ordinary .elsewhere) (.simple s.slp) r

-- coverage: 4.2.135 | soldierAndCow | In the Kaccha and Sālva contrast the masculine forms distinguish the soldier only at Sālva.
-- coverage: 4.2.136 | soldierAndCow | Sālva cows and ordinary people share a form. The gruel takes feminine -ikā by the pre-k change.
-- connects: Panini.Batch.B079 | Panini.Batch.B173 | soldierAndCow | Carry Sālva vuñ in the gruel reading into feminine formation, preserving the ordinary masculine cow form.
theorem soldierAndCow (r : Referent) :
    ("kācchakaḥ" ∈ atSite .kaccha r ↔ r = .person ∨ r = .infantry) ∧
    ("kācchaḥ" ∈ atSite .kaccha r ↔ r = .cow) ∧
    ("sālvaḥ" ∈ atSite .salva r ↔ r = .infantry) ∧
    ("sālvakaḥ" ∈ atSite .salva r ↔ r = .person ∨ r = .cow) ∧
    ("sālvikā" ∈ atSite .salva r ↔ r = .gruel) ∧
    ("saindhavakam" ∈ atSite .sindhu r ↔ r = .laughter ∨ r = .speech) := by
  cases r <;> decide

-- coverage: 4.2.143 | mountainStems | The cha stem remains available even for human readings. Its presence alone cannot identify a human.
-- coverage: 4.2.144 | mountainStems | The alternative aṇ stem recovers nonhuman status exactly, including person-associated properties.
theorem mountainStems (g : Geography) (r : Referent) :
    let ys := stems (.ordinary g) (.simple "parvata") r
    "parvatIya" ∈ ys ∧ ("pArvata" ∈ ys ↔ r.human = false) ∧
    (ys = ["parvatIya"] ↔ r.human = true) := by
  intro ys
  have e : ys = if r.human then ["parvatIya"] else ["parvatIya", "pArvata"] := by
    cases r <;> rfl
  rw [e]
  cases r.human <;> decide

-- coverage: 4.2.144 | fruitAndWater | Both suffixes yield the attested plural for fruits and singular for water. The masculine person lacks the second form.
-- connects: Panini.Batch.B079 | Panini.Grammar.Paradigm | fruitAndWater | Preserve stem choice through different genders and numbers of nominative agreement.
theorem fruitAndWater (g : Geography) :
    forms (.ordinary g) (.simple "parvata") .fruit = ["parvatīyāni", "pārvatāni"] ∧
    forms (.ordinary g) (.simple "parvata") .water = ["parvatīyam", "pārvatam"] ∧
    forms (.ordinary g) (.simple "parvata") .person = ["parvatīyaḥ"] := by
  exact ⟨rfl, rfl, rfl⟩

-- coverage: 4.2.145 | locationContrast | Both stems select cha exactly in the Bhāradvāja territory, with the contrasting aṇ spellings outside.
theorem locationContrast (g : Geography) :
    let both := ["kfkaRa", "parRa"].map (fun w => forms (.ordinary g) (.simple w) .water)
    (both = [["kṛkaṇīyam"], ["parṇīyam"]] ↔ g = .bharadvaja) ∧
    (both = [["kārkaṇam"], ["pārṇam"]] ↔ g ≠ .bharadvaja) := by
  cases g <;> decide

/-- Search a supplied inventory without discarding ambiguous analyses. -/
abbrev Reading := Setting × Base × Referent

def recover (inventory : List Reading) (word : String) : List (Reading × Analysis) :=
  inventory.flatMap fun x =>
    let (c, b, r) := x
    ((select c b r).filter fun a =>
      ((spell a).toList.flatMap (agree b r)).contains word).map (x, ·)

theorem recover_iff (inventory : List Reading) (w : String) (c : Setting)
    (b : Base) (r : Referent) (a : Analysis) :
    ((c,b,r),a) ∈ recover inventory w ↔
      (c,b,r) ∈ inventory ∧ a ∈ select c b r ∧
        ∃ s, spell a = some s ∧ w ∈ agree b r s := by
  simp [recover, List.mem_flatMap, List.mem_filter]

theorem roundTrip (inventory : List Reading) (w : String) (c : Setting)
    (b : Base) (r : Referent) :
    (∃ a, ((c,b,r),a) ∈ recover inventory w) ↔
      (c,b,r) ∈ inventory ∧ w ∈ forms c b r := by
  simp only [recover_iff, forms, stems, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨a, hi, ha, s, he, hw⟩
    exact ⟨hi, s, ⟨a, ha, he⟩, hw⟩
  · rintro ⟨hi, s, ⟨a, ha, he⟩, hw⟩
    exact ⟨a, hi, ha, s, he, hw⟩

def salvaReading (r : Referent) : Reading :=
  (.ordinary .elsewhere, .simple "sAlva", r)

def samples : List Reading :=
  [.person, .infantry, .cow, .gruel].map salvaReading ++
  [(.ordinary .elsewhere, .simple "parvata", .fruit),
   (.ordinary .elsewhere, .simple "parvata", .water),
   (.ordinary .nonPlace, .simple "rAjan", .water)]

theorem recoverControls :
    recover samples "sālvakaḥ" =
      [(salvaReading .person, "sAlva", .vuY), (salvaReading .cow, "sAlva", .vuY)] ∧
    recover samples "sālvaḥ" = [(salvaReading .infantry, "sAlva", .aN)] ∧
    recover samples "pārvatāni" =
      [((.ordinary .elsewhere, .simple "parvata", .fruit), "parvata", .aN)] ∧
    recover samples "rājakīyam" =
      [((.ordinary .nonPlace, .simple "rAjan", .water), "rAjak", .Ca)] ∧
    recover samples "rājanīyam" = [] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

end Panini.Derivation.TownForms
