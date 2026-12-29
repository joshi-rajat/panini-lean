import Panini.Derivation.Material
import Panini.Derivation.Feminine
import Panini.Grammar.Paradigm
import Panini.Batch.B008

/-!
# Products and parts, from the affix citation to agreement

For a new genitive material reading in ordinary speech, compare the
competing sound rules in 4.3.137–142. In particular, tarku and devadāru
both show -ava, with different lost nasals. Trapu instead has ṣuk.
The ṭ and ñ of ṭlañ on śamī have separate consequences for feminine
agreement and first-vowel grade. Accent is an input, not printed.

We use the seven sources of Material plus ten botanical examples.
Tarku here is the tree of the Bālamanoramā on 137. The initial pitch
of tarku and other stems at a lexical override is a control feature.
The high first syllables of devadāru and bhadradāru and the low initial
syllables of the two -ittha stems and śamī follow the commentaries.
Āmra and śara are controls for the compulsory branch in ordinary use.
Pitch outside that branch for these controls is supplied for model
comparison and is not an independent lexical claim.

This fragment assumes the supplied object, source category and use
are meaningful. It does not infer the semantic relation from a spelling.
No naming exception, Vedic rules, single-vowel extension of 144, later
special product, subordinate use or other lexical feminine exception.
Spelling uses SLP1 internally and IAST at the nominative singular.
The other feminine direct cells are available separately.

* Kāśikā, 4.3.134–144, https://sa.wikisource.org/wiki/काशिका/चतुर्थोऽध्यायः/तृतीयः_पादः
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.136.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.137.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.139.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.140.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.142.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.143.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.144.htm
* https://avg-sanskrit.org/sutras/4-1-15.html
-/

namespace Panini.Derivation.MaterialForms

open Panini.Batch Panini.Grammar
open Material (Request)

inductive Base where
  | prior (b : Material.Base)
  | iksu | venu | tarku | devadaru | bhadradaru | dadhittha | kapittha
  | sami | amra | sara
  deriving DecidableEq, Repr

def Base.source : Base → B086.Source
  | .prior b => b.src
  | .iksu => ⟨"ikzu", .herb, .low⟩
  | .venu => ⟨"veRu", .tree, .low⟩
  | .tarku => ⟨"tarku", .tree, .high⟩
  | .devadaru => ⟨"devadAru", .tree, .high⟩
  | .bhadradaru => ⟨"BadradAru", .tree, .high⟩
  | .dadhittha => ⟨"daDitTa", .tree, .low⟩
  | .kapittha => ⟨"kapitTa", .tree, .low⟩
  | .sami => ⟨"SamI", .tree, .low⟩
  | .amra => ⟨"Amra", .tree, .high⟩
  | .sara => ⟨"Sara", .herb, .high⟩

inductive Suffix where
  | an | anj | tlan | mayat
  deriving DecidableEq, Repr

def Suffix.early : Suffix → B086.Affix
  | .an => .an
  | .anj => .anj
  | .tlan => .tlan
  | .mayat => .mayat

def read? : B086.Affix → Option Suffix
  | .an => some .an
  | .anj => some .anj
  | .tlan => some .tlan
  | .mayat => some .mayat
  | _ => none

def select (b : Base) (q : Request) : List Suffix :=
  (B086.material b.source q.context).filterMap read?

def core : Base → List Suffix
  | .prior .palasa | .prior .karira => [.an, .anj]
  | .prior .kapota | .devadaru | .bhadradaru | .dadhittha | .kapittha => [.anj]
  | .sami => [.tlan]
  | _ => [.an]

def forced (b : Base) : Bool := b == .amra || b == .sara

def eligible (b : Base) (q : Request) : Prop :=
  q.genitive = true ∧ (q.sense = .product ∨
    q.sense = .part ∧ b ≠ .prior .trapu ∧ b ≠ .prior .jatu)

instance (b : Base) (q : Request) : Decidable (eligible b q) := by
  unfold eligible
  infer_instance

private theorem traits (b : Base) :
    b.source.stem ≠ "pizwa" ∧ B086.core b.source = (core b).map Suffix.early ∧
    (B086.vrddha b.source.stem = true ∨ b.source.stem ∈ B086.saraGroup ↔
      forced b = true) ∧
    (b.source.kind ≠ .other ↔ b ≠ .prior .trapu ∧ b ≠ .prior .jatu) := by
  cases b <;> first | decide | (rename_i x; cases x <;> decide)

theorem scope (b : Base) (q : Request) :
    B086.inScope b.source.kind q.context = true ↔ eligible b q := by
  cases q with
  | mk g s u =>
    cases s <;> simp [B086.inScope, Request.context, eligible, (traits b).2.2.2]

def options (b : Base) (q : Request) : List Suffix :=
  if eligible b q then
    if q.useAs = .ordinary then
      if forced b then [.mayat] else .mayat :: core b
    else core b
  else []

-- coverage: 4.3.134 | options_eq | Every source permits a genitive product. Neither a non-genitive nor an unrelated reading yields a path.
-- coverage: 4.3.135 | options_eq | Products and parts share all options on the included living sources. Tin and lac allow no part reading.
-- coverage: 4.3.143 | options_eq | Keep the special alternatives alongside mayaṭ in ordinary use, excluding food and clothing.
-- coverage: 4.3.144 | options_eq | Āmra and śara take compulsory mayaṭ instead of a choice under the speech and use assumptions.
theorem options_eq (b : Base) (q : Request) :
    B086.material b.source q.context = (options b q).map Suffix.early := by
  obtain ⟨hp, hc, hv, _⟩ := traits b
  simp only [B086.material, hp, false_and, if_false, scope, B086.generalChoices,
    hv, hc, options]
  simp only [Request.context, true_and]
  split <;> try split
  all_goals first | rfl | (split <;> rfl)

theorem selection (b : Base) (q : Request) : select b q = options b q := by
  rw [select, options_eq]
  generalize options b q = xs
  induction xs with
  | nil => rfl
  | cons a as ih => cases a <;> simp [Suffix.early, read?, ih]

theorem available {b : Base} {q : Request} {a : Suffix} (h : a ∈ select b q) :
    a ∈ .mayat :: core b := by
  rw [selection, options] at h
  split at h
  · split at h
    · split at h
      · simp only [List.mem_singleton] at h
        simp [h]
      · exact h
    · exact .tail _ h
  · contradiction

theorem domain (b : Base) (q : Request) : select b q ≠ [] ↔ eligible b q := by
  have h := B086.materialScope b.source q.context
  rw [options_eq, scope] at h
  simpa [selection] using h

/-! ## Read the surviving sounds and the two kinds of lost marker -/

def na : B008.Phone := .c (.stop .retroflex .nasal)
def nya : B008.Phone := .c (.stop .palatal .nasal)
def ta : B008.Phone := .c (.stop .retroflex .voiceless)

def citation : Suffix → List B008.Phone
  | .an => [B008.oral .a, na]
  | .anj => [B008.oral .a, nya]
  | .tlan => [ta, .c .l, B008.oral .a, nya]
  | .mayat => [.c (.stop .labial .nasal), B008.oral .a, .c .y, B008.oral .a, ta]

def marks (a : Suffix) :=
  (B008.analyse (.affix true false) (citation a)).flatMap B008.Piece.lost

def audible (a : Suffix) : List Char :=
  (B008.surface (.affix true false) (citation a)).filterMap fun
    | .v .a _ _ => some 'a'
    | .c .l => some 'l'
    | .c .y => some 'y'
    | .c (.stop .labial .nasal) => some 'm'
    | _ => none

def marker (a : Suffix) : B170.Marker :=
  if na ∈ marks a then .nit else if nya ∈ marks a then .nyit else .plain

def Suffix.name : Suffix → String
  | .an => "aṇ"
  | .anj => "añ"
  | .tlan => "ṭlañ"
  | .mayat => "mayaṭ"

def feminineRoute (a : Suffix) : B064.Route :=
  B064.fromSuffix a.name ((marks a).contains ta)

-- coverage: 4.1.15 | signals | The two named suffixes and both positions of ṭ license ṅīp in the independent short-a branch.
-- connects: Panini.Batch.B008 | Panini.Batch.B064 | signals | Deleting initial and final markers retains evidence for feminine selection.
-- connects: Panini.Batch.B008 | Panini.Batch.B170 | signals | A deleted nasal controls grade independently of the deleted retroflex stop.
theorem signals (a : Suffix) :
    feminineRoute a = .ngip ∧
    (marker a = .nyit ↔ a = .anj ∨ a = .tlan) ∧
    (marker a = .nit ↔ a = .an) ∧
    (B064.fromSuffix a.name false = .tap ↔ a = .tlan ∨ a = .mayat) ∧
    (audible a = ['a'] ↔ a = .an ∨ a = .anj) := by
  cases a <;> decide

def strong (b : Base) (a : Suffix) : List Char :=
  B170.strengthen (.taddhita (marker a) false)
    (B086.prepared b.source.stem a.early)

/-- Only a vowel-initial exponent triggers the bha operations in this
sample. ṣuk, when present, already hides the u from those operations. -/
def join (xs : List Char) : List Char → List Char
  | [] => xs
  | v :: rest =>
    if B158.vowel v then
      let tmp := if xs.getLast? = some 'u' then B158.uEdit (.tad .other) xs
        else B158.aiEdit (.tad .other) xs
      B175.joinO tmp { kind := .other, first := v, rest }
    else xs ++ v :: rest

def render (b : Base) (a : Suffix) : String :=
  String.mk (join (strong b a) (audible a))

-- coverage: 6.4.146 | uBefore | The final short u of any prepared stem has guṇa before either vowel exponent and survives before mayaṭ.
-- connects: Panini.Batch.B158 | Panini.Batch.B175 | uBefore | Guṇa o becomes av before the residual a of either aṇ or añ.
theorem uBefore (xs : List Char) :
    join (xs ++ ['u']) (audible .an) = xs ++ "ava".toList ∧
    join (xs ++ ['u']) (audible .anj) = xs ++ "ava".toList ∧
    join (xs ++ ['u']) (audible .mayat) = xs ++ "umaya".toList := by
  have e : join (xs ++ ['u']) ['a'] = xs ++ ['a', 'v', 'a'] := by
    simp [join, show B158.vowel 'a' = true from rfl, (B158.u_grade xs .other (by decide)).1,
      B175.joinO, B175.Affix.text, show 'a' ∈ B175.vowels from by decide]
  refine ⟨e, e, ?_⟩
  rw [show audible .mayat = ['m','a','y','a'] from rfl, join]
  simp [show B158.vowel 'm' = false from rfl]

-- connects: Panini.Batch.B086 | Panini.Batch.B170 | spelling | Marker analysis, strengthening and exponent-conditioned vowel treatment agree with B086 throughout the sample.
theorem spelling (b : Base) (a : Suffix) (ha : a ∈ .mayat :: core b) :
    render b a = B086.spell b.source.stem a.early := by
  revert ha
  cases b with
  | prior x => cases x <;> cases a <;> decide
  | _ => cases a <;> decide

def stems (b : Base) (q : Request) := (select b q).map (render b)

theorem stems_eq (b : Base) (q : Request) : stems b q = B086.forms b.source q.context := by
  rw [stems, B086.forms, options_eq, List.map_map, ← selection]
  exact List.map_congr_left fun a ha => spelling b a (available ha)

-- connects: Panini.Derivation.Material | Panini.Batch.B008 | priorAgreement | On each earlier source the expanded citation analysis preserves all output stems in order, including duplicates.
theorem priorAgreement (b : Material.Base) (q : Request) :
    stems (.prior b) q = Material.stems b q := by
  rw [stems_eq, Material.all_stems]
  rfl

/-! ## From the realized stem to the head noun's agreement -/

def iast (s : String) : String :=
  String.join (s.toList.map fun
    | 'A' => "ā" | 'I' => "ī" | 'U' => "ū" | 'E' => "ai" | 'O' => "au"
    | 'f' => "ṛ" | 'K' => "kh" | 'C' => "ch" | 'w' => "ṭ" | 'T' => "th"
    | 'S' => "ś" | 'R' => "ṇ" | 'z' => "ṣ" | 'G' => "gh" | 'D' => "dh"
    | 'H' => "ḥ" | 'B' => "bh" | 'W' => "ṭh" | 'N' => "ṅ"
    | c => String.singleton c)

def front (b : Base) (a : Suffix) := (iast (render b a)).dropRight 1

def stri (a : Suffix) : B063.Stri :=
  if feminineRoute a = .ngip then .ngip else .tap

def word (b : Base) (a : Suffix) : B008.Gender → String
  | .masc => Paradigm.form (front b a) .masc .nom .sg
  | .neut => Paradigm.form (front b a) .neuter .nom .sg
  | .fem => Feminine.stem (front b a) (stri a)

def forms (b : Base) (q : Request) (g : B008.Gender) :=
  (select b q).map fun a => word b a g

def feminine (b : Base) (q : Request) (d : B160.Direct) (n : B160.Count) :=
  (select b q).flatMap fun a => Feminine.inflect (front b a) (stri a) d n

-- connects: Panini.Batch.B064 | Panini.Derivation.Feminine | femaleCells | Each lost ṭ or named a-suffix supplies the actual six-cell ī paradigm, retaining every suffix alternative.
theorem femaleCells (b : Base) (q : Request) (d : B160.Direct) (n : B160.Count) :
    feminine b q d n =
      (select b q).map fun a => front b a ++ Feminine.tail .ngip d n := by
  have h (a : Suffix) : stri a = .ngip := by simp [stri, (signals a).1]
  simp [feminine, Feminine.inflect_eq, h]
  induction select b q with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem feminineNom (b : Base) (q : Request) :
    feminine b q .nom .sg = forms b q .fem := by
  rw [femaleCells, forms]
  apply List.map_congr_left
  intro a _
  simp [word, Feminine.stem_eq, stri, (signals a).1]
  rfl

-- coverage: 4.3.142 | samiContrast | Ṭlañ beats the low-initial añ. With initial grade and preserved ī it gives śāmīlam for ash and śāmīlī for the ladle.
-- connects: Panini.Batch.B086 | Panini.Batch.B008 | samiContrast | The lexical exception carries both the initial ṭ and the final ñ markers into subsequent operations.
theorem samiContrast :
    B086.bySound "SamI" .low = .anj ∧
    select .sami {} = [.mayat, .tlan] ∧
    select .sami {sense := .part} = [.mayat, .tlan] ∧
    marks .tlan = [ta, nya] ∧ audible .tlan = ['l','a'] ∧
    strong .sami .tlan = "SAmI".toList ∧
    forms .sami {} .neut = ["śamīmayam", "śāmīlam"] ∧
    feminine .sami {} .nom .sg = ["śamīmayī", "śāmīlī"] ∧
    feminine .sami {} .acc .pl = ["śamīmayīḥ", "śāmīlīḥ"] := by decide

-- coverage: 4.3.136 | uContrast | The sampled bilvādi u-stems also defeat sound-based añ and undergo the av treatment.
-- coverage: 4.3.137 | uContrast | The tree tarku has a k penult and takes aṇ for either a part or a modification, unlike devadāru.
-- coverage: 4.3.138 | uContrast | The aṇ of trapu and jatu gives uṣa rather than ava. Neither source allows parts.
-- coverage: 4.3.139 | uContrast | Both high-initial dāru examples select añ by final u and reach ava in the resulting adjective.
-- connects: Panini.Batch.B086 | Panini.Batch.B175 | uContrast | Four competing rules separate the u-stems before o to av treatment. The same -ava admits two different histories.
theorem uContrast (b : Base) (h : B086.uFinal b.source.stem = true) :
    let x := b.source
    B086.bySound x.stem x.initialPitch = .anj ∧
    (select b {} = [.mayat, .anj] ↔ b = .devadaru ∨ b = .bhadradaru) ∧
    (select b {} = [.mayat, .an] ↔ B086.kPenult x.stem = true ∨
      x.stem ∈ B086.bilvaGroup ∨ x.stem ∈ ["trapu","jatu"]) ∧
    ((core b).map (fun a => (render b a).toList.reverse.take 3) =
      if select b {sense := .part} = [] then [['a','z','u']] else [['a','v','a']]) := by
  revert h
  cases b with
  | prior x => cases x <;> decide
  | _ => decide

-- coverage: 4.3.140 | pitchPair | On the two ittha trees, low pitch by itself changes the suffix history. The two paths have the same segmental output.
theorem pitchPair (b : Base) (h : b = .dadhittha ∨ b = .kapittha) (p : B086.Pitch) :
    B086.uFinal b.source.stem = false ∧
    B086.core { b.source with initialPitch := p } =
      (if p = .low then [.anj] else [.an]) ∧
    render b .anj = render b .an ∧
    forms b {} .neut = forms b {sense := .part} .neut := by
  rcases h with rfl | rfl <;> cases p <;> decide

/-! ## What the unaccented nominative can recover -/

def ending : B008.Gender → String
  | .masc => "aḥ"
  | .neut => "am"
  | .fem => "ī"

theorem word_eq (b : Base) (a : Suffix) (g : B008.Gender) :
    word b a g = front b a ++ ending g := by
  cases g with
  | fem =>
    simp only [word, Feminine.stem_eq, stri, (signals a).1, if_true]
    rfl
  | masc =>
    have h := Paradigm.form_mem (front b a) .masc .nom .sg
    rw [Paradigm.forms] at h
    cases e : (Panini.Integration.Retroflex.nasalAfter (front b a) == 'R') <;>
      rw [e] at h <;> exact List.mem_singleton.mp h
  | neut =>
    have h := Paradigm.form_mem (front b a) .neuter .nom .sg
    rw [Paradigm.forms] at h
    cases e : (Panini.Integration.Retroflex.nasalAfter (front b a) == 'R') <;>
      rw [e] at h <;> exact List.mem_singleton.mp h

private theorem suffix_cancel (x y : String) (g h : B008.Gender) :
    x ++ ending g = y ++ ending h ↔ g = h ∧ x = y := by
  constructor
  · intro he
    have hl := congrArg (fun s : String => s.data.reverse.head?) he
    simp only [String.data_append, List.reverse_append] at hl
    have hg : g = h := by
      cases g <;> cases h <;> first | rfl | (simp [ending] at hl)
    subst h
    apply And.intro rfl
    apply String.ext
    have hw := congrArg String.data he
    rw [String.data_append, String.data_append] at hw
    exact List.append_cancel_right hw
  · rintro ⟨rfl, rfl⟩
    rfl

def lexicon : List Base := Material.lexicon.map Base.prior ++
  [.iksu, .venu, .tarku, .devadaru, .bhadradaru, .dadhittha, .kapittha, .sami, .amra, .sara]

theorem present (b : Base) : b ∈ lexicon := by
  cases b with
  | prior x => cases x <;> decide
  | _ => decide

def possible := lexicon.flatMap fun b => (.mayat :: core b).map (b, ·)

theorem present_pair {b : Base} {q : Request} {a : Suffix} (h : a ∈ select b q) :
    (b,a) ∈ possible := by
  exact List.mem_flatMap.mpr ⟨b, present b, List.mem_map.mpr ⟨a, available h, rfl⟩⟩

def twin (b : Base) (a d : Suffix) : Prop :=
  (b = .prior .palasa ∨ b = .prior .karira) ∧
    ((a = .an ∧ d = .anj) ∨ (a = .anj ∧ d = .an))

instance (b : Base) (a d : Suffix) : Decidable (twin b a d) := by
  unfold twin
  infer_instance

private theorem fronts :
    ∀ p ∈ possible, ∀ r ∈ possible,
      front p.1 p.2 = front r.1 r.2 ↔ p.1 = r.1 ∧ (p.2 = r.2 ∨ twin p.1 p.2 r.2) := by
  decide +kernel

-- coverage: 4.3.141 | sameWord | Only palāśa and karīra admit two distinct histories with the same nominative across all accepted requests.
-- connects: Panini.Batch.B086 | Panini.Grammar.Paradigm | sameWord | All three genders distinguish the source and gender, but optional nasal markers can be invisible.
theorem sameWord {b c : Base} {q t : Request} {a d : Suffix}
    (ha : a ∈ select b q) (hd : d ∈ select c t) (g h : B008.Gender) :
    word b a g = word c d h ↔ g = h ∧ b = c ∧ (a = d ∨ twin b a d) := by
  rw [word_eq, word_eq, suffix_cancel]
  exact and_congr_right fun _ => fronts (b,a) (present_pair ha) (c,d) (present_pair hd)

abbrev Reading := Base × Suffix × B008.Gender

def genders : List B008.Gender := [.masc, .fem, .neut]

def recover (q : Request) (w : String) : List Reading :=
  lexicon.flatMap fun b =>
    (select b q).flatMap fun a =>
      (genders.filter (fun g => word b a g == w)).map (b, a, ·)

theorem recover_iff (q : Request) (w : String) (b : Base) (a : Suffix) (g : B008.Gender) :
    (b,a,g) ∈ recover q w ↔ a ∈ select b q ∧ word b a g = w := by
  have hg : g ∈ genders := by cases g <;> decide
  simp [recover, List.mem_flatMap, present, hg]
  constructor
  · rintro ⟨_, _, ha, _, ⟨_, hw⟩, rfl, rfl, rfl⟩
    exact ⟨ha, hw⟩
  · rintro ⟨ha, hw⟩
    exact ⟨b, a, ha, g, ⟨hg, hw⟩, rfl, rfl, rfl⟩

theorem roundTrip (q : Request) (w : String) (b : Base) (g : B008.Gender) :
    (∃ a, (b,a,g) ∈ recover q w) ↔ w ∈ forms b q g := by
  simp only [recover_iff, forms, List.mem_map]

/-- Retain both invisible histories under the same conditions. -/
theorem alsoAllowed {b : Base} {q : Request} {a d : Suffix}
    (ha : a ∈ select b q) (ht : twin b a d) : d ∈ select b q := by
  rw [selection, options] at ha ⊢
  split
  · unfold twin at ht
    rcases ht with ⟨hb, hd⟩
    rcases hb with rfl | rfl <;> rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      split <;> decide
  · rename_i he
    rw [if_neg he] at ha
    contradiction

theorem recoverExact {b : Base} {q : Request} {a : Suffix}
    (ha : a ∈ select b q) (g : B008.Gender) (c : Base) (d : Suffix) (h : B008.Gender) :
    (c,d,h) ∈ recover q (word b a g) ↔ g = h ∧ b = c ∧ (a = d ∨ twin b a d) := by
  rw [recover_iff]
  constructor
  · rintro ⟨hd, he⟩
    exact (sameWord ha hd g h).mp he.symm
  · rintro ⟨rfl, rfl, ht⟩
    have hd : d ∈ select b q := ht.elim (fun he => he ▸ ha) (alsoAllowed ha)
    exact ⟨hd, ((sameWord ha hd g g).mpr ⟨rfl, rfl, ht⟩).symm⟩

theorem productOrPart (b : Base) (g : B008.Gender) (u : B086.Use) :
    forms b {sense := .part, useAs := u} g =
      if b = .prior .trapu ∨ b = .prior .jatu then []
      else forms b {useAs := u} g := by
  simp only [forms, selection, options, eligible]
  by_cases h : b = .prior .trapu ∨ b = .prior .jatu
  · rcases h with rfl | rfl <;> simp
  · simp [h, (not_or.mp h).1, (not_or.mp h).2]

-- coverage: 4.3.137 | formsChecked | Tārkavam contrasts with the other represented routes to ava and with the ṣuk path to uṣa.
-- coverage: 4.3.139 | formsChecked | The two dāru bases give daivadāravam and bhādradāravam without initial low pitch.
-- coverage: 4.3.140 | formsChecked | The two low-initial trees give dādhittham and kāpittham.
theorem formsChecked :
    [.tarku, .iksu, .venu, .devadaru, .bhadradaru, .dadhittha, .kapittha,
      .prior .trapu, .prior .jatu, .amra, .sara].map (fun b => forms b {} .neut) =
    [["tarkumayam", "tārkavam"], ["ikṣumayam", "aikṣavam"], ["veṇumayam", "vaiṇavam"],
     ["devadārumayam", "daivadāravam"], ["bhadradārumayam", "bhādradāravam"],
     ["dadhitthamayam", "dādhittham"], ["kapitthamayam", "kāpittham"],
     ["trapumayam", "trāpuṣam"], ["jatumayam", "jātuṣam"], ["āmramayam"], ["śaramayam"]] ∧
    forms (.prior .mudga) {useAs := .food} .masc = ["maudgaḥ"] := by decide

theorem readingsChecked :
    recover {} "śāmīlī" = [(.sami, .tlan, .fem)] ∧
    recover {sense := .part} "daivadāravam" = [(.devadaru, .anj, .neut)] ∧
    recover {} "tārkavam" = [(.tarku, .an, .neut)] ∧
    recover {} "pālāśam" =
      [(.prior .palasa, .an, .neut), (.prior .palasa, .anj, .neut)] ∧
    recover {sense := .part} "trāpuṣam" = [] ∧
    recover {} "trāpavam" = [] ∧
    recover {useAs := .food} "mudgamayaḥ" = [] := by decide +kernel

end Panini.Derivation.MaterialForms
