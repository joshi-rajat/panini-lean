import Panini.Certified.VerbalAttestations
import Panini.Certified.StemChanges
import Panini.Whole.BhujSuffix
import Panini.Whole.VanStem
import Panini.Whole.AgeStem

/-!
# Which van history survives into a feminine agent stem?

We project 3.2.74–75 onto the two suffixes in 4.1.7. The input supplies a
register, an intended role and a lexical frame. For dhā (placing) and pā
(protecting) allow a single analysed companion or none. For pā (drinking)
study the bare extension only. Thus the su and ghṛta drink compounds in
Derivation.VedicNouns are outside. ShortContact concerns dental niṣṭhā.
VanStem starts from an already supplied noun. Here even the host series
for testing an exceptional use is computed from the two marker histories.
No incoming word has a suffix label. The external records have the
normalization and independent rivals of Certified.VerbalAttestations.

The regular Vedic rule offers both suffixes. Elsewhere we require a
diagnostic record of the pre-feminine stem. Ambiguous evidence is silence
in this test. With protecting pā the two grades coincide. A citation of
pāvan alone then fails to identify either history. The lexical keys of
the two pā entries differ. Outputs retain earlier members separately and
replace the head by its feminine derivative. We assume direct contact
without iṭ and unchanged marker status, and stop before accent, inflection
and member sandhi. No additional material intervenes. This is the primary
feminine prescription on these vowel-final hosts, outside bahuvrīhi and
the haś caveat. There is no claim of textual occurrence for every regular
proposal or completeness for suffixes outside the two van formations.

Kāśikā and Nyāsa on sudhīvan, the pronunciation vowel i and the bare
extension pīvan, on the exclusion of protecting pā, and on the two
histories underlying the n to r change with ṅīp (including pīvarī)
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.74.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.75.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.8.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.114.htm
-/

namespace Panini.Whole.LongKrt

open Certified Derivation
open Batch.B008 (Phone oral)
open Batch.B043 (Companion Register Role)
open RecurringActs (Frame)
open VerbalAttestations (Corpus Use Word)

inductive Root where
  | place | drink | guard
  deriving DecidableEq

inductive Scene where
  | placing (left : Companion)
  | drinking
  | guarding (left : Companion)

def Scene.root : Scene → Root
  | .placing _ => .place
  | .drinking => .drink
  | .guarding _ => .guard

def Scene.left : Scene → Companion
  | .placing u | .guarding u => u
  | .drinking => .bare

def Root.key : Root → String
  | .place => "ḍudhāñ"
  | .drink => "pā"
  | .guard => "pā (rakṣaṇe)"

structure Input where
  scene : Scene
  register : Register
  gloss : String
  role : Role := .agent
  corpus : Corpus Use := {citations := []}

def frame (x : Input) : Frame :=
  {root := x.scene.root.key, last := "ā", u := x.scene.left,
   meaning := x.role, register := x.register}

inductive Suffix where
  | kvanip | vanip
  deriving DecidableEq

def Suffix.label : Suffix → String
  | .kvanip => "kvanip"
  | .vanip => "vanip"

/-! Separate the pronunciation vowel of -nip before the phonemic
recitation. Final p protects the preceding n while markers are read. -/

def teaching (s : Suffix) : List Phone :=
  (if s = .kvanip then [Bhuj.ka] else []) ++
    [.c .v,oral .a,.c (.stop .dental .nasal),AgeStem.pSound]

def log (s : Suffix) := Markers.parse (.affix false false) (teaching s)
def residue (s : Suffix) := Markers.spell (Markers.audible (log s))
def tags (s : Suffix) := (Markers.spell (Markers.deleted (log s))).toList

def spot (s : Suffix) (pos : Nat) (v : Phone) : ItMarkers.Site :=
  {domain := .affix false false,text := teaching s,pos,span := [v]}

def classify (s : Suffix) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := tags s,out := [.ardhadhatuka]}

structure Parse (s : Suffix) : Prop where
  original : Markers.source (log s) = teaching s
  opening : s = .kvanip → ItMarkers.startSpec ItMarkers.lashakuSpec (spot s 0 Bhuj.ka)
  closing : ItMarkers.finalSpec (spot s ((teaching s).length - 1) AgeStem.pSound)
  erase : ItMarkers.deletionSpec
    ⟨(log s).map (ItMarkers.block ∘ Markers.Event.piece),Markers.audible (log s)⟩
  markers : tags s = (if s = .kvanip then ['k','p'] else ['p'])
  audible : residue s = "van"
  classed : Absolutives.RemainderSpec (classify s)

theorem parsed (s : Suffix) : Parse s := by
  refine ⟨?_,?_,(ItMarkers.exactFinal.iff_spec _).mp ?_,
    (ItMarkers.exactDeletion.iff_spec _).mp ?_,?_,?_,
    (Absolutives.exactRemainder.iff_spec _).mp ?_⟩
  · cases s <;> rfl
  · rintro rfl
    exact (ItMarkers.exactLashaku.iff_spec _).mp rfl
  all_goals cases s <;> rfl

def Root.id : Root → Labels.Root
  | .place => .«ḍudhāñ»
  | _ => .other

def Root.entry : Root → StemChanges.LongEntry
  | .drink => .paDrink
  | .guard => .paProtect
  | .place => .other

def Root.left (r : Root) := if r = .place then ['D'] else ['p']

def contact (r : Root) (s : Suffix) : StemChanges.LongSite :=
  {left := r.left,last := 'A',entry := r.entry,ghu := Labels.ghu r.id,
   out := r.left ++ ['I'],following :=
    {tag := if s = .vanip then .vanip else .other
     sounds := (residue s).toList
     marks := tags s
     secondary := Absolutives.assigns (classify s) .ardhadhatuka}}

theorem domain (r : Root) (s : Suffix) :
    StemChanges.LongDomain (contact r s) ↔ s = .kvanip := by
  have p := parsed s
  have c := (Absolutives.exactRemainder.iff_spec _).mpr p.classed
  have onset : StemChanges.Begins StemChanges.Hal (contact r s).following := by
    refine ⟨'v',['a','n'],?_,.inr (.inr (by decide))⟩
    change (residue s).toList = _
    rw [p.audible]
    rfl
  rw [StemChanges.LongDomain,and_iff_left onset]
  simp only [StemChanges.Marked,contact,c,p.markers]
  cases s <;> simp

-- connects: Panini.Certified.ItMarkers | Panini.Certified.StemChanges | grade_iff | Both exponents start in v. The lost k conditions ī only on the two eligible lexical entries.
-- connects: Panini.Certified.PronounScope | Panini.Certified.StemChanges | grade_iff | The ghu test admits placing dhā while the explicit pā entry distinguishes the two homonyms.
theorem grade_iff (r : Root) (s : Suffix) :
    StemChanges.ghuI (contact r s) = true ↔ s = .kvanip ∧ r ≠ .guard := by
  rw [StemChanges.exactGhuI.iff_spec,StemChanges.GhuI,domain]
  simp only [StemChanges.Group,contact,PronounScope.exactGhu.iff_spec]
  cases r <;> simp [Root.id,Root.entry,PronounScope.ghuRoots]

def host (r : Root) (s : Suffix) :=
  (if r = .place then "dh" else "p") ++
    (if StemChanges.ghuI (contact r s) then "ī" else "ā")

/-- The independent grades are also used to describe what is observable
without recovering a marker from an unmarked van sequence. -/
def vowel (r : Root) (s : Suffix) : String :=
  if s = .kvanip ∧ r ≠ .guard then "ī" else "ā"

def expected (r : Root) (s : Suffix) :=
  (if r = .place then "dh" else "p") ++ vowel r s

theorem host_eq (r : Root) (s : Suffix) : host r s = expected r s := by
  simp only [host,grade_iff,expected,vowel]

/-! The plain host has no nasal adjustment for any of these three ā
entries. The competitors manin and vic remain in the diagnostic test
even though they cannot supply the suffix history needed at 4.1.7. -/

def grades (r : Root) : VerbalAttestations.Series :=
  ⟨host r .vanip,host r .kvanip,host r .vanip⟩

def observed (r : Root) (s : Suffix) := expected r s ++ "van"

section
open VerbalAttestations RecurringActs

theorem spelling (r : Root) (s : Suffix) (w : String) :
    Reflex (grades r) s.label w ↔ w = observed r s := by
  simp only [Reflex,grades,host_eq]
  cases r <;> cases s <;> simp [Suffix.label] <;> rfl

theorem unique (r : Root) (s : Suffix) :
    (∀ a, Reflex (grades r) a (observed r s) → a = s.label) ↔ r ≠ .guard := by
  rw [← enough_iff]
  simp only [grades,host_eq]
  cases r <;> cases s <;> decide

theorem takes (f : Frame) (a b : String) : Takes (attach f a) b ↔ a = b := by
  simp [Takes,TakesAs,attach,attachAs,formation_iff,build]

def Regular (x : Input) := x.register ≠ .bhasa ∧ x.scene.left ≠ .bare

def Witness (x : Input) (s : Suffix) :=
  x.scene.root ≠ .guard ∧ Seen x.corpus x.gloss (frame x) (observed x.scene.root s)

def License (x : Input) (s : Suffix) :=
  x.role = .agent ∧ (Regular x ∨ Witness x s)

def extra (x : Input) (s : Suffix) : FourInput :=
  ⟨attach (frame x) s.label,x.gloss,grades x.scene.root,x.corpus⟩

def allowed (x : Input) (s : Suffix) :=
  longA (attach (frame x) s.label) || additional (extra x s)

private theorem env (x : Input) :
    (Vedic (frame x) ↔ x.register ≠ .bhasa) ∧
    (CompanionSet (frame x) ↔ x.scene.left ≠ .bare) := by
  rw [← vedic_iff,← companion_iff]
  simp [vedic,companion,frame]

theorem regular_iff (x : Input) (s : Suffix) :
    longA (attach (frame x) s.label) = true ↔ x.role = .agent ∧ Regular x := by
  have base : (attach (frame x) s.label).f = frame x := rfl
  rw [exactLongA.iff_spec,LongASpec,base,(env x).1,(env x).2]
  cases s <;> simp [takes,Suffix.label,Agent,frame,Regular]

theorem extra_iff (x : Input) (s : Suffix) :
    additional (extra x s) = true ↔ x.role = .agent ∧ ¬ Regular x ∧ Witness x s := by
  have outside :
      (¬Vedic (frame x) ∨ ¬CompanionSet (frame x) ∨ (frame x).last ≠ "ā") ↔
        ¬ Regular x := by
    rw [(env x).1,(env x).2]
    by_cases h : x.register = .bhasa <;> simp [Regular,h,frame]
  rw [exactFour.iff_spec,Additional]
  simp only [extra,show (attach (frame x) s.label).f = frame x from rfl,outside,takes]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨a,w,h,_,uniq,seen,rfl⟩
    rw [(spelling _ _ _).mp h] at uniq seen
    exact ⟨(unique _ _).mp uniq,seen⟩
  · rintro ⟨h,seen⟩
    exact ⟨s.label,_,(spelling _ _ _).mpr rfl,
      fun eq => by cases s <;> contradiction,(unique _ _).mpr h,seen,rfl⟩

-- connects: Panini.Certified.RecurringActs | Panini.Certified.VerbalAttestations | license_iff | Outside the Vedic companion grant the same two candidates must be identifiable by a whole word.
-- connects: Panini.Certified.StemChanges | Panini.Certified.VerbalAttestations | license_iff | The computed grade series collapses for guarding pā, making neither van suffix diagnostic there.
theorem license_iff (x : Input) (s : Suffix) : allowed x s = true ↔ License x s := by
  rw [allowed,Bool.or_eq_true,regular_iff,extra_iff,License]
  by_cases h : Regular x <;> simp [h]

end

/-! Feed the generated head and its actual terminal suffix identity to
the existing feminine pass. The left context stays segmented. -/

def noun (r : Root) (s : Suffix) : Feminines.Stem :=
  {word := host r s ++ residue s,suffixName := s.label}

theorem noun_eq (r : Root) (s : Suffix) :
    noun r s = {word := observed r s,suffixName := s.label} := by
  rw [noun,host_eq,(parsed s).audible]
  rfl

theorem paired (r : Root) (s : Suffix) :
    VanStem.grammar.outputs (noun r s) = [VanStem.shifted (noun r s)] := by
  rw [noun_eq]
  cases r <;> cases s <;> rfl

-- connects: Panini.Certified.StemChanges | Panini.Whole.VanStem | coupled | The generated radical and tagged van exponent supply the complete input to the coupled n to r and ṅīp prescription.
theorem coupled (r : Root) (s : Suffix) (f : VanStem.Form) :
    f ∈ VanStem.grammar.outputs (noun r s) ↔
      FeminineDerivations.Early.vanSpec ⟨noun r s,f⟩ := by
  rw [paired,List.mem_singleton,VanStem.paired_iff]
  have ok : VanStem.Van (noun r s) := by
    rw [noun_eq]
    exact ⟨⟨rfl,rfl⟩,by cases s <;> first | exact .inl rfl | exact .inr rfl,
      (expected r s).toList,by cases r <;> cases s <;> rfl⟩
  rw [and_iff_right ok]

def write (f : VanStem.Form) : String :=
  String.mk f.1 ++
    (if f.2 = .ngip then Markers.spell (AgeStem.audible .ngip) else "")

def finish (r : Root) (s : Suffix) := (VanStem.grammar.outputs (noun r s)).map write

def feminine (r : Root) (s : Suffix) := expected r s ++ "varī"

-- connects: Panini.Whole.VanStem | Panini.Whole.AgeStem | finish_eq | Realize the marked ending on the shifted body as a single surviving long ī.
theorem finish_eq (r : Root) (s : Suffix) : finish r s = [feminine r s] := by
  have emission : AgeStem.Emission .ngip (AgeStem.pieces .ngip) (.ngip,[oral .ii]) :=
    (AgeStem.emitted _ _ _).mpr ⟨rfl,rfl⟩
  have audible := congrArg Prod.snd ((AgeStem.emitted _ _ _).mp emission).2
  change [oral .ii] = AgeStem.audible .ngip at audible
  rw [finish,paired,noun_eq,List.map_singleton,write,← audible]
  cases r <;> cases s <;> rfl

def parts (x : Input) := VerbalAttestations.members (frame x)

def candidates (x : Input) := [Suffix.kvanip,.vanip].filter (allowed x)

def run (x : Input) : List (Suffix × Word) :=
  (candidates x).flatMap fun s =>
    (finish x.scene.root s).map fun w => (s,parts x ++ [w])

def Reading (x : Input) (s : Suffix) (w : Word) :=
  License x s ∧ w = parts x ++ [feminine x.scene.root s]

theorem candidates_iff (x : Input) (s : Suffix) : s ∈ candidates x ↔ License x s := by
  rw [candidates,List.mem_filter,license_iff]
  exact and_iff_right (by cases s <;> simp)

theorem normalize (x : Input) :
    run x = (candidates x).map fun s => (s,parts x ++ [feminine x.scene.root s]) := by
  simp only [run,finish_eq,List.map_singleton]
  induction candidates x with
  | nil => rfl
  | cons s l ih => simp [ih]

-- connects: Panini.Certified.VerbalAttestations | Panini.Whole.VanStem | sound_complete | Each diagnostic extension or regular grant reaches exactly its predicted feminine agent head with context preserved.
theorem sound_complete (x : Input) (s : Suffix) (w : Word) :
    (s,w) ∈ run x ↔ Reading x s w := by
  rw [normalize,List.mem_map]
  constructor
  · rintro ⟨a,h,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨(candidates_iff _ _).mp h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨s,(candidates_iff _ _).mpr h,rfl⟩

def Admitted (x : Input) :=
  x.role = .agent ∧ (Regular x ∨ Witness x .kvanip ∨ Witness x .vanip)

theorem progress (x : Input) : Admitted x ↔ ∃ s w, (s,w) ∈ run x := by
  simp only [sound_complete,Reading]
  constructor
  · rintro ⟨agent,h | h | h⟩
    · exact ⟨.kvanip,_,⟨agent,.inl h⟩,rfl⟩
    · exact ⟨.kvanip,_,⟨agent,.inr h⟩,rfl⟩
    · exact ⟨.vanip,_,⟨agent,.inr h⟩,rfl⟩
  · rintro ⟨s,_,⟨a,h | h⟩,_⟩
    · exact ⟨a,.inl h⟩
    · cases s
      · exact ⟨a,.inr (.inl h)⟩
      · exact ⟨a,.inr (.inr h)⟩

def grammar : Pass Input Suffix Word where
  accepts := Admitted
  allows := Reading
  run := run
  checked := sound_complete
  progress x := by simpa only [sound_complete] using progress x

/-- All scans are structural on finite lists. Corpus size affects the
membership checks but cannot multiply a licensed history. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  rw [normalize,List.length_map]
  exact List.length_filter_le _ _

theorem common_output (x : Input) :
    (∃ w, (Suffix.kvanip,w) ∈ run x ∧ (Suffix.vanip,w) ∈ run x) ↔
      x.role = .agent ∧ Regular x ∧ x.scene.root = .guard := by
  constructor
  · rintro ⟨w,k,v⟩
    obtain ⟨⟨a,h⟩,ek⟩ := (sound_complete _ _ _).mp k
    obtain ⟨_,ev⟩ := (sound_complete _ _ _).mp v
    have e := List.append_cancel_left (ek.symm.trans ev)
    have g : x.scene.root = .guard := by
      cases d : x.scene.root <;> simp [d,feminine,expected,vowel] at e ⊢
    exact ⟨a,h.resolve_right (fun q => q.1 g),g⟩
  · rintro ⟨a,h,g⟩
    exact ⟨_,(sound_complete _ _ _).mpr ⟨⟨a,.inl h⟩,rfl⟩,
      (sound_complete _ _ _).mpr ⟨⟨a,.inl h⟩,by rw [g]; rfl⟩⟩

private def well : Input :=
  {scene := .placing (.preverb "su"),register := .mantra,gloss := "place well"}

private def drink : Input :=
  {scene := .drinking,register := .mantra,gloss := "drink"}

private def cited (x : Input) (w : Word) (rival : Bool := false) : Input :=
  let entries := [VerbalAttestations.Record.mk ⟨frame x,x.gloss⟩ w]
  {x with corpus := {citations := entries,rivals := if rival then entries else []}}

private def guard : Input :=
  {scene := .guarding .bare,register := .mantra,gloss := "protect"}

/-- The first pair are generated proposals. The bare extension illustrates
the pīvan and pīvarī examples of the commentaries. -/
theorem examples :
    run well = [(.kvanip,["su","dhīvarī"]),(.vanip,["su","dhāvarī"])] ∧
    run (cited drink ["pīvan"]) = [(.kvanip,["pīvarī"])] := by decide

theorem controls :
    run {well with register := .bhasa} = [] ∧
    run {well with role := .object} = [] ∧
    run drink = [] ∧ run (cited drink ["pīvan"] true) = [] ∧
    run (cited drink ["pīvarī"]) = [] ∧ run (cited guard ["pāvan"]) = [] := by decide

end Panini.Whole.LongKrt
