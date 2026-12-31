import Panini.Certified.FeminineDerivations
import Panini.Certified.ItMarkers
import Panini.Certified.Bases
import Panini.Certified.StemEndings
import Panini.Certified.Sandhi
import Panini.Whole.Pass

/-!
# 4.1.31–38 from an analysed sense to a feminine stem

Kāśikā on 4.1.31–38, especially the contrasts at 32–35 and the three
forms at 38. The key at 31 is rātri. For kusida we use the spelling of
the Kāśikā examples in the Sanskrit Documents recension at 37.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/01/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.37.htm
For the contacts see the readings in Certified.StemEndings and
Certified.Sandhi and the forms in those same 4.1 examples.

The caller supplies principal status, sense, register, naming, prospective
jas and the constituent analysis. The simple keys precede the special
operations, including matup at 32. For 34–35 we admit nonritual compounds
whose first member is already in its concatenative shape before pati.
The one internal reduction performed here is samāna → sa. A simultaneous
ritual and possessive reading, ritual compounds, external juxtaposition,
other supplementary grants (including bahvādi), general accent resolution,
further sound changes and case endings are outside this interface.
The output flag records an explicit high-ai instruction, not final pitch.
An empty result means no derivation in this family.

Termination uses a fixed scan of eight finite menus, then one right-edge
decomposition per licensed operation and one deterministic spelling.
No intermediate feeds back into the scan. The handoff proof covers every
option, including the Vedic absence of nuk and unchanged stems.
-/

namespace Panini.Whole.WifeStem

open Certified
open Certified.FeminineAffixes (Stem Operation Query Principal Ritual Special)
open Batch.B008 (Phone oral)

inductive Rule where
  | night | possession | sacrifice | paired | compulsory | putakratu | wife | manu
  deriving DecidableEq, Repr

def rules : List Rule :=
  [.night,.possession,.sacrifice,.paired,.compulsory,.putakratu,.wife,.manu]

private theorem listed (r : Rule) : r ∈ rules := by cases r <;> decide

def menu : Rule → FeminineAffixes.Menu
  | .night => FeminineAffixes.night
  | .possession => FeminineAffixes.possessive
  | .sacrifice => FeminineAffixes.sacrifice
  | .paired => FeminineAffixes.paired
  | .compulsory => FeminineAffixes.required
  | .putakratu => FeminineAffixes.putakratu
  | .wife => FeminineDerivations.Particular.wives
  | .manu => FeminineAffixes.manu

def Evidence : Rule → Query → Prop
  | .night => FeminineAffixes.nightSpec
  | .possession => FeminineAffixes.possessiveSpec
  | .sacrifice => FeminineAffixes.sacrificeSpec
  | .paired => FeminineAffixes.pairedSpec
  | .compulsory => FeminineAffixes.requiredSpec
  | .putakratu => FeminineAffixes.putakratuSpec
  | .wife => FeminineDerivations.Particular.wifeSpec
  | .manu => FeminineAffixes.manuSpec

private theorem local_iff (r : Rule) (q : Query) :
    FeminineAffixes.check (menu r) q = true ↔ Evidence r q := by
  cases r with
  | night => exact FeminineAffixes.exactNight.iff_spec q
  | possession => exact FeminineAffixes.exactPossessive.iff_spec q
  | sacrifice => exact FeminineAffixes.exactSacrifice.iff_spec q
  | paired => exact FeminineAffixes.exactPaired.iff_spec q
  | compulsory => exact FeminineAffixes.exactRequired.iff_spec q
  | putakratu => exact FeminineAffixes.exactPutakratu.iff_spec q
  | wife => exact FeminineDerivations.Particular.exactWives.iff_spec q
  | manu => exact FeminineAffixes.exactManu.iff_spec q

def Simple (s : Stem) := s.first = "" ∧ s.last = ""

def Frame (s : Stem) : Rule → Prop
  | .paired | .compulsory =>
    s.link = .none ∧ s.ritual = .none ∧ s.word = s.first ++ s.last
  | .night => Simple s ∧ s.link = .none ∧ s.ritual = .none
  | .sacrifice => Simple s ∧ s.link = .none
  | _ => Simple s ∧ s.ritual = .none

def frame (s : Stem) : Rule → Bool
  | .paired | .compulsory =>
    s.link == .none && s.ritual == .none && s.word == s.first ++ s.last
  | .night => s.first == "" && s.last == "" && s.link == .none && s.ritual == .none
  | .sacrifice => s.first == "" && s.last == "" && s.link == .none
  | _ => s.first == "" && s.last == "" && s.ritual == .none

private theorem frame_iff (s : Stem) (r : Rule) : frame s r = true ↔ Frame s r := by
  cases r <;> simp [frame,Frame,Simple,and_assoc]

/-- A domain test stated entirely in terms of the incoming analysis. -/
def Ground (s : Stem) : Rule → Prop
  | .night => s.jas = false ∧ (s.name ∨ s.vedic) ∧ s.word = "rātri"
  | .possession =>
    (s.link = .pregnant ∧ s.word = "antar") ∨ (s.link = .livingHusband ∧ s.word = "pati")
  | .sacrifice =>
    s.word = "pati" ∧ (s.ritual = .instrumental ∨
      s.ritual = .participatesInFruit ∨ s.ritual = .byComparison)
  | .paired => s.last = "pati" ∧ s.first ≠ "" ∧ s.ritual = .none ∧ ¬ Special s
  | .compulsory => s.last = "pati" ∧ s.first ≠ "" ∧ Special s
  | .putakratu => s.link = .throughMale ∧ s.word = "pūtakratu"
  | .wife => s.link = .throughMale ∧
    (s.word = "vṛṣākapi" ∨ s.word = "agni" ∨ s.word = "kusita" ∨ s.word = "kusida")
  | .manu => s.link = .throughMale ∧ s.word = "manu"

def Licensed (s : Stem) (r : Rule) (o : Operation) :=
  Frame s r ∧ Evidence r ⟨s,o⟩

private theorem ground_iff (s : Stem) (r : Rule) :
    (∃ o, Evidence r ⟨s,o⟩) ↔ Principal s ∧ Ground s r := by
  cases r <;>
    simp [Ground,Evidence,FeminineAffixes.nightSpec,FeminineAffixes.possessiveSpec,
      FeminineAffixes.sacrificeSpec,FeminineAffixes.pairedSpec,FeminineAffixes.requiredSpec,
      FeminineAffixes.putakratuSpec,FeminineDerivations.Particular.wifeSpec,
      FeminineAffixes.manuSpec,FeminineAffixes.Appends,exists_or,and_assoc]

def offers (s : Stem) (r : Rule) : List Operation :=
  if frame s r && FeminineAffixes.active s then menu r s else []

theorem offers_iff (s : Stem) (r : Rule) (o : Operation) :
    o ∈ offers s r ↔ Licensed s r o := by
  rw [Licensed,← local_iff,FeminineAffixes.check_iff,← FeminineAffixes.active_iff,
    ← frame_iff]
  cases hf : frame s r <;> cases ha : FeminineAffixes.active s <;> simp [offers,hf,ha]

def select : Pass Stem Rule Operation where
  accepts s := ∃ r, Frame s r ∧ Principal s ∧ Ground s r
  allows := Licensed
  run s := rules.flatMap fun r => (offers s r).map (r,·)
  checked := by
    intro s r o
    simp [List.mem_flatMap,List.mem_map,offers_iff,listed]
  progress := by
    intro s
    simp only [Licensed,exists_and_left,ground_iff]

/-! ## Decoding the actual marked object at the handoff -/

inductive VowelEdit where
  | ai | highAi | au
  deriving DecidableEq, Repr

inductive Site where
  | bare (word : String)
  | nasal (front : String)
  | dental (front : String)
  | pair (first : String)
  | night
  | vowel (front : String) (edit : VowelEdit)
  deriving DecidableEq, Repr

def Site.code : Site → Operation
  | .bare w => .attach w .bare
  | .nasal x => .attach (x ++ "n") .ngip
  | .dental x => .attach (x ++ "t") .ngip
  | .pair x => .join x "patn" .ngip
  | .night => .attach "rātri" .ngip
  | .vowel x .ai => .attach (x ++ "ai") .ngip
  | .vowel x .highAi => .highAi (x ++ "ai") .ngip
  | .vowel x .au => .attach (x ++ "au") .ngip

/-- No recourse to the original semantic tag when interpreting an edit. -/
def parse : Operation → Option Site
  | .attach b .bare => some (.bare b)
  | .join f last .ngip => if last = "patn" then some (.pair f) else none
  | .attach b .ngip =>
    match b.data.reverse with
    | 'n' :: cs => some (.nasal (String.mk cs.reverse))
    | 't' :: cs => some (.dental (String.mk cs.reverse))
    | 'i' :: 'a' :: cs => some (.vowel (String.mk cs.reverse) .ai)
    | 'u' :: 'a' :: cs => some (.vowel (String.mk cs.reverse) .au)
    | _ => if b = "rātri" then some .night else none
  | .highAi b .ngip =>
    match b.data.reverse with
    | 'i' :: 'a' :: cs => some (.vowel (String.mk cs.reverse) .highAi)
    | _ => none
  | _ => none

theorem roundtrip (j : Site) : parse j.code = some j := by
  cases j with
  | vowel x e =>
    cases e <;> simp [Site.code,parse,show "ai".data = ['a','i'] from rfl,
      show "au".data = ['a','u'] from rfl]
  | nasal x => simp [Site.code,parse,show "n".data = ['n'] from rfl]
  | dental x => simp [Site.code,parse,show "t".data = ['t'] from rfl]
  | _ => rfl

theorem unique_site {a b : Site} (h : a.code = b.code) : a = b := by
  exact Option.some.inj ((roundtrip a).symm.trans ((congrArg parse h).trans (roundtrip b)))

/-- Every branch at the interface has the required sound boundary. -/
theorem handoff (s : Stem) (r : Rule) (o : Operation) (h : Licensed s r o) :
    ∃ j : Site, j.code = o := by
  have e := h.2
  cases r with
  | night =>
    obtain ⟨_,_,_,hw,ho⟩ := e
    change o = .attach s.word .ngip at ho
    change s.word = "rātri" at hw
    rw [ho,hw]
    exact ⟨.night,rfl⟩
  | possession =>
    obtain ⟨_,_,h | ⟨_,h⟩⟩ := e
    · exact ⟨.nasal (s.word ++ "vat"),by rw [Site.code,String.append_assoc]; exact h.symm⟩
    · exact ⟨.dental (s.word ++ "va"),by rw [Site.code,String.append_assoc]; exact h.symm⟩
  | sacrifice => exact ⟨.nasal "pat",e.2.2.2.symm⟩
  | paired =>
    obtain ⟨_,_,_,_,_,h | h⟩ := e
    · exact ⟨.pair s.first,h.symm⟩
    · exact ⟨.bare s.word,Eq.symm h⟩
  | compulsory =>
    exact ⟨.pair (if s.first = "samāna" then "sa" else s.first),e.2.2.2.2.symm⟩
  | putakratu => exact ⟨.vowel "pūtakrat" .ai,e.2.2.2.symm⟩
  | wife =>
    obtain ⟨_,_,⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩⟩ := e
    · exact ⟨.vowel "vṛṣākap" .highAi,h.symm⟩
    · exact ⟨.vowel "agn" .highAi,h.symm⟩
    · exact ⟨.vowel "kusit" .highAi,h.symm⟩
    · exact ⟨.vowel "kusid" .highAi,h.symm⟩
  | manu =>
    obtain ⟨_,_,_,h | h | h⟩ := e
    · exact ⟨.vowel "man" .highAi,h.symm⟩
    · exact ⟨.vowel "man" .au,h.symm⟩
    · exact ⟨.bare s.word,Eq.symm h⟩

/-! ## Marker removal and actual phonological contacts -/

def velar : Phone := .c (.stop .velar .nasal)
def labial : Phone := .c (.stop .labial .voiceless)
def initial : ItMarkers.Site :=
  {domain := .affix false false, text := [velar,oral .ii,labial], pos := 0, span := [velar]}
def lastMarker : ItMarkers.Site := {initial with pos := 2, span := [labial]}
def deletion (xs : List Phone) : ItMarkers.Deletion :=
  ⟨[.it velar [],.sound (oral .ii),.it labial []],xs⟩

def Released (xs : List Phone) :=
  ItMarkers.startSpec ItMarkers.lashakuSpec initial ∧ ItMarkers.finalSpec lastMarker ∧
  ItMarkers.deletionSpec (deletion xs)

def release (xs : List Phone) :=
  ItMarkers.affixStart ItMarkers.lashaku initial && ItMarkers.atEnd .mark lastMarker &&
  ItMarkers.erase (deletion xs)

theorem release_iff (xs : List Phone) : release xs = true ↔ Released xs := by
  simp only [release,Released,Bool.and_eq_true,ItMarkers.exactLashaku.iff_spec,
    ItMarkers.exactFinal.iff_spec,ItMarkers.exactDeletion.iff_spec,and_assoc]

theorem survivors (xs : List Phone) : Released xs ↔ xs = [oral .ii] := by
  rw [← release_iff]
  change (true && decide ([oral .ii] = xs)) = true ↔ _
  simp [eq_comm]

/-- Sound classes in Bases project away vowel length. The stem in
StemEndings uses its SLP1 transliteration rAtri. -/
def ratriEdge : Bases.Edge :=
  ⟨[.r,.a,.t,.r,.i],some {family := .afterSupThroughKap "ṅīp", onset := .i, markers := [.«ṅ»,.p]},.bha⟩

def nightQuery (xs : List Char) : StemEndings.Junction :=
  ⟨Bases.classify Bases.bha ratriEdge,"rAtr".data,'i',
    {tag := .feminineNi, taddhita := false, exposed := ['I']},xs⟩

theorem cut_iff (xs : List Char) :
    StemEndings.elideAI (nightQuery xs) = true ↔
      Bases.bhaSpec ratriEdge ∧ xs = "rAtr".data := by
  rw [StemEndings.exactAI.iff_spec,← Bases.exactBha.iff_spec]
  simp [nightQuery]

def VowelEdit.sound : VowelEdit → Sound
  | .ai | .highAi => .ai
  | .au => .au

def expanded (e : VowelEdit) : List Sandhi.Letter :=
  (Sandhi.ec e.sound).getD [] ++ [Sandhi.ii]

def Contact (e : VowelEdit) (xs : List Sandhi.Letter) :=
  Sandhi.BeforeVowel Sandhi.ecRows ⟨Sandhi.basic e.sound,Sandhi.ii,true,xs⟩

theorem expansion_iff (e : VowelEdit) (xs : List Sandhi.Letter) :
    Contact e xs ↔ xs = expanded e := by
  rw [Contact,← Sandhi.exactExpansion.iff_spec]
  have run : Sandhi.beforeVowel Sandhi.ec ⟨Sandhi.basic e.sound,Sandhi.ii,true,xs⟩ =
      [expanded e].contains xs := by cases e <;> rfl
  rw [run]
  simp

/-- Only ā, y, v and ī can reach this transcription, as audited by
the two concrete right-hand sides in the following theorem. -/
def transcribe (xs : List Sandhi.Letter) : String :=
  String.mk (xs.map fun c =>
    if c = Sandhi.aa then 'ā' else if c = Sandhi.basic .y then 'y'
    else if c = Sandhi.basic .v then 'v' else 'ī')

theorem contact_text (e : VowelEdit) (xs : List Sandhi.Letter) (h : Contact e xs) :
    (xs = [Sandhi.aa,Sandhi.basic .y,Sandhi.ii] ∧ transcribe xs = "āyī" ∧ e ≠ .au) ∨
    (xs = [Sandhi.aa,Sandhi.basic .v,Sandhi.ii] ∧ transcribe xs = "āvī" ∧ e = .au) := by
  rw [(expansion_iff e xs).mp h]
  cases e <;> decide

structure Form where
  word : String
  highAi : Bool := false
  deriving DecidableEq, Repr

def carriesNgip : Site → Bool
  | .bare _ => false
  | _ => true

def spell : Site → Form
  | .bare w => ⟨w,false⟩
  | .nasal x => ⟨x ++ "n" ++ "ī",false⟩
  | .dental x => ⟨x ++ "t" ++ "ī",false⟩
  | .pair x => ⟨x ++ "patn" ++ "ī",false⟩
  | .night =>
    let keep := if StemEndings.elideAI (nightQuery "rAtr".data) then "" else "i"
    ⟨"rātr" ++ keep ++ "ī",false⟩
  | .vowel x e => ⟨x ++ transcribe (expanded e),e == .highAi⟩

def Reading (j : Site) (f : Form) : Prop :=
  match j with
  | .bare w => f = ⟨w,false⟩
  | .nasal x => f = ⟨x ++ "nī",false⟩
  | .dental x => f = ⟨x ++ "tī",false⟩
  | .pair x => f = ⟨x ++ "patnī",false⟩
  | .night => Bases.bhaSpec ratriEdge ∧ f = ⟨"rātrī",false⟩
  | .vowel x e =>
    ∃ ys, Contact e ys ∧ f.word = x ++ transcribe ys ∧ (f.highAi = true ↔ e = .highAi)

theorem reading_iff (j : Site) (f : Form) : Reading j f ↔ f = spell j := by
  cases j with
  | bare w => rfl
  | nasal x | dental x | pair x =>
    simp only [Reading,spell,String.append_assoc]
    rfl
  | night =>
    have b := (Bases.exactBha.iff_spec ratriEdge).mp (by decide)
    have cut := (cut_iff "rAtr".data).mpr ⟨b,rfl⟩
    simp only [Reading,b,true_and,spell,cut,if_true]
    rfl
  | vowel x e =>
    cases f with
    | mk w a =>
      cases e <;> cases a <;> simp [Reading,expansion_iff,spell]

def Realized (o : Operation) (j : Site) (f : Form) :=
  j.code = o ∧ (carriesNgip j = true → Released [oral .ii]) ∧ Reading j f

def realize : Pass Operation Site Form where
  accepts o := ∃ j : Site, j.code = o
  allows := Realized
  run o :=
    ((parse o).toList.filter fun j =>
      decide (j.code = o) && (!carriesNgip j || release [oral .ii])).map fun j => (j,spell j)
  checked := by
    intro o j f
    have ok := (survivors [oral .ii]).mpr rfl
    simp [List.mem_map,Realized,reading_iff,release_iff,ok]
    constructor
    · rintro ⟨_,⟨_,a⟩,rfl,b⟩
      exact ⟨a,b.symm⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨j,⟨roundtrip j,rfl⟩,rfl,rfl⟩
  progress := by
    intro o
    simp [Realized,reading_iff,(survivors [oral .ii]).mpr rfl]

def derive := select.chain realize handoff

/-- The intermediate object and its segmentation are externally auditable.
Each successful result has the actual local evidence and every licensed
continuation occurs, including on inputs with more than one output. -/
-- connects: Panini.Certified.FeminineAffixes | Panini.Certified.FeminineDerivations | complete | All eight analysed grounds feed a common checked boundary, preserving bare alternatives and the explicit high-ai contrast.
-- connects: Panini.Certified.FeminineAffixes | Panini.Certified.Sandhi | complete | An ai or au substitution governs the actual expansion before the surviving ī of ṅīp.
theorem complete (s : Stem) (r : Rule) (o : Operation) (j : Site) (f : Form) :
    ((r,o,j),f) ∈ derive.run s ↔ Licensed s r o ∧ Realized o j f :=
  derive.checked s (r,o,j) f

theorem productive (s : Stem) :
    derive.run s ≠ [] ↔ ∃ r, Frame s r ∧ Principal s ∧ Ground s r :=
  (derive.productive s).symm

/-- Exactly one form for each *operation*. Optional rules can still
select multiple different operations on the same analysis. -/
theorem per_operation (s : Stem) (r : Rule) (o : Operation) (h : Licensed s r o) :
    ∃ j f, ((r,o,j),f) ∈ derive.run s ∧
      ∀ j' f', ((r,o,j'),f') ∈ derive.run s → j' = j ∧ f' = f := by
  obtain ⟨j,rfl⟩ := handoff s r o h
  refine ⟨j,spell j,(complete ..).mpr ⟨h,rfl,fun _ => (survivors _).mpr rfl,
    (reading_iff ..).mpr rfl⟩,?_⟩
  intro k g hg
  obtain ⟨_,hk,_,hr⟩ := (complete ..).mp hg
  have he := unique_site hk
  exact ⟨he,((reading_iff ..).mp hr).trans (congrArg spell he)⟩

theorem output_iff (s : Stem) (f : Form) :
    f ∈ derive.outputs s ↔ ∃ r j, Licensed s r j.code ∧ f = spell j := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨r,o,j⟩,h⟩
    obtain ⟨hs,rfl,_,hr⟩ := (complete ..).mp ((derive.checked ..).mpr h)
    exact ⟨r,j,hs,(reading_iff ..).mp hr⟩
  · rintro ⟨r,j,h,rfl⟩
    exact ⟨⟨r,j.code,j⟩,h,rfl,fun _ => (survivors _).mpr rfl,(reading_iff ..).mpr rfl⟩


/-! ## Effective priority after the trace has been erased -/

structure Compound (s : Stem) : Prop where
  principal : Principal s
  link : s.link = .none
  ritual : s.ritual = .none
  joined : s.word = s.first ++ s.last
  last : s.last = "pati"
  nonempty : s.first ≠ ""

def reduced (s : Stem) := if s.first = "samāna" then "sa" else s.first

private theorem unreduced (s : Stem) (h : ¬ Special s) : reduced s = s.first :=
  if_neg (fun e => h (Or.inl (Or.inl e)))

private theorem pair_spell (x : String) : spell (.pair x) = ⟨x ++ "patnī",false⟩ :=
  ((reading_iff (.pair x) ⟨x ++ "patnī",false⟩).mp rfl).symm

/-- A surface characterization independent of rules, proposals, traces,
and intermediate forms. In particular Vedic dāsa loses its bare option.
The reduced first member is heard in the obligatory form of samāna. -/
theorem compound_iff (s : Stem) (h : Compound s) (f : Form) :
    f ∈ derive.outputs s ↔
      f = ⟨reduced s ++ "patnī",false⟩ ∨ (¬ Special s ∧ f = ⟨s.word,false⟩) := by
  rw [output_iff]
  constructor
  · rintro ⟨r,j,⟨fr,e⟩,rfl⟩
    have which : r = .paired ∨ r = .compulsory := by
      cases r <;> simp [Frame,Simple,h.nonempty] at fr ⊢
    rcases which with rfl | rfl
    · obtain ⟨_,_,_,_,hn,ho | ho⟩ := e
      · have hj : j = .pair s.first := unique_site ho
        exact Or.inl (by rw [hj,unreduced s hn,pair_spell])
      · have hj : j = .bare s.word := unique_site ho
        exact Or.inr ⟨hn,by rw [hj]; rfl⟩
    · have hj : j = .pair (reduced s) := unique_site e.2.2.2.2
      exact Or.inl (by rw [hj,pair_spell])
  · rintro (rfl | ⟨hn,rfl⟩)
    · by_cases hs : Special s
      · exact ⟨.compulsory,.pair (reduced s),
          ⟨⟨h.link,h.ritual,h.joined⟩,h.principal,h.last,h.nonempty,hs,rfl⟩,
          (pair_spell _).symm⟩
      · rw [unreduced s hs]
        exact ⟨.paired,.pair s.first,⟨⟨h.link,h.ritual,h.joined⟩,
          h.principal,h.last,h.nonempty,h.ritual,hs,Or.inl rfl⟩,(pair_spell _).symm⟩
    · exact ⟨.paired,.bare s.word,⟨⟨h.link,h.ritual,h.joined⟩,
        h.principal,h.last,h.nonempty,h.ritual,hn,Or.inr rfl⟩,rfl⟩

/-! ## Computed inventories and controls -/

example : derive.outputs {word := "rātri",name := true} = [⟨"rātrī",false⟩] := by decide
example : derive.outputs {word := "rātri",vedic := true,jas := true} = [] := by decide
example : derive.outputs {word := "antar",link := .pregnant,vedic := true} =
    [⟨"antarvatnī",false⟩,⟨"antarvatī",false⟩] := by decide
example : derive.outputs {word := "pati",link := .livingHusband} =
    [⟨"pativatnī",false⟩] := by decide
example : derive.outputs {word := "pati",ritual := .participatesInFruit} =
    [⟨"patnī",false⟩] := by decide
example : derive.outputs {word := "pati",link := .livingHusband,ritual := .instrumental} =
    [] := by decide
example : derive.outputs {word := "vṛddhapati",first := "vṛddha",last := "pati"} =
    [⟨"vṛddhapatnī",false⟩,⟨"vṛddhapati",false⟩] := by decide
example : derive.outputs {word := "samānapati",first := "samāna",last := "pati"} =
    [⟨"sapatnī",false⟩] := by decide
example : derive.outputs {word := "dāsapati",first := "dāsa",last := "pati"} =
    [⟨"dāsapatnī",false⟩,⟨"dāsapati",false⟩] := by decide
example : derive.outputs {word := "dāsapati",first := "dāsa",last := "pati",vedic := true} =
    [⟨"dāsapatnī",false⟩] := by decide
example : derive.outputs {word := "pati",first := "eka",last := "pati"} = [] := by decide
example : derive.outputs {word := "pūtakratu",link := .throughMale} =
    [⟨"pūtakratāyī",false⟩] := by decide
example : derive.outputs {word := "agni",link := .throughMale} =
    [⟨"agnāyī",true⟩] := by decide
example : derive.outputs {word := "agni"} = [] := by decide
example : derive.outputs {word := "kusida",link := .throughMale} =
    [⟨"kusidāyī",true⟩] := by decide
example : derive.outputs {word := "manu",link := .throughMale} =
    [⟨"manāyī",true⟩,⟨"manāvī",false⟩,⟨"manu",false⟩] := by decide
example : derive.outputs {word := "manu",link := .throughMale,dependent := true} =
    [] := by decide
example : realize.outputs (.highAi "manau" .ngip) = [] := by decide
example : realize.outputs (.attach "patn" .ngis) = [] := by decide

end Panini.Whole.WifeStem
