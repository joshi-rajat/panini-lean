import Panini.Certified.WordJoins
import Panini.Certified.LengthConditions
import Panini.Certified.Sandhi
import Panini.Grammar.Phonemes
import Panini.Whole.Pass

/-!
# Which forms at a compound boundary require independent testimony?

Read the individual prescriptions as in `WordJoins` and `LengthConditions`,
following [Puṣpā Kāśikā 6.3](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/03/).
At 109 both the underlying pair and the *ordinary derivations of that
same pair* matter. Here the latter include every surviving regular
alternative of the boundary calculation, even one that an observer did
not choose. We compare records normalized at the same segmental stage.
An independent supplement can contribute further regular forms, never
a list of exceptional spellings to be granted automatically.

Input uses the shared segmented alphabet. The IAST keys, consonant
onset, final vowel and SLP1 pieces all come from these same phones.
For a direct affix the second string is the exposed exponent and the
technical key is in the site. For compound members assume full lexical
forms, including the citation final of tri's neighbour when appropriate.
The caller supplies one licensed analysis with its history and senses.
This pass concerns the specified local substitutions, simple first
members and the unaccented join before later junction changes. Thus
padá and sá are tested with their actual substitution accents, trayas
still ends in s and satyam still ends in m. The separate contact
calculation below follows vowel quantity through tuk before ch.
No claim about later phonetic realizations, compound formation or
exhaustiveness of usage. Lists represent alternatives by membership,
so repeated lexical attestations can repeat an output.
-/

namespace Panini.Whole.StemJoining

open Panini.Batch Panini.Integration Panini.Grammar Panini.Certified
open B163 (Stem Phone)
open Nasal (spell)
open WordJoins
open NominalBases (Text w)

structure Input where
  left : Stem
  right : Stem
  site : Site := .member .tatpurusa
  reading : Reading := .other
  purpose : Bool := false
  name : Bool := false
  toFill : Bool := false
  cardinal : Option Nat := none
  family : Family := .other
  timeWord : Bool := false
  bookEnd : Bool := false
  surplus : Bool := false
  negative : SourceNa := .other
  root : String := ""
  affix : String := ""
  zeroSuffix : Bool := false
  pronominal : Bool := false
  animate : Bool := false
  origin : Source := .other
  nadi : Bool := false
  glideClass : Bool := false
  indeclinable : Bool := false
  bhruGroup : Bool := false
  feminine : Bool := false
  ung : Bool := false
  basis : Nat := 0
  lexicon : List (Nat × Stem) := []
  firstRef : Nat := 0
  nextRef : Nat := 0
  nextFeminine : Bool := false
  principalOrdinal : Bool := false
  kOrigin : B145.Origin := .other
  firstName : Bool := false
  ordinal : Bool := false
  jati : Bool := false
  svanga : Bool := false
  secondary : Option Secondary := none
  marks : List String := []
  denotation : Nat := 0
  otherRegular : List Text := []
  citations : List LengthConditions.Record := []

def code (p : Stem) := (Phonemes.slp p).toList

def frame (i : Input) : Frame where
  left := spell i.left
  right := spell i.right
  nextSounds := i.right.map Phone.base
  site := i.site
  reading := i.reading
  purpose := i.purpose
  name := i.name
  toFill := i.toFill
  cardinal := i.cardinal
  family := i.family
  timeWord := i.timeWord
  bookEnd := i.bookEnd
  surplus := i.surplus

def grant (b : Bool) (s : Text) : List Text := if b then [s] else []

private theorem grant_iff (b : Bool) (s t : Text) : t ∈ grant b s ↔ b = true ∧ t = s := by
  cases b <;> simp [grant]

/-! ## A candidate masculine, its vetoes and the reassertion

Enumerate the actual lexicon of this use. A prior proposal must exist
before a block can restore anything. Absence of a corresponding masculine
is handled directly. We use the ordinary routes, outside the supplemental
taddhita proposals of 6.3.35. -/

def proposal (i : Input) (p : Stem) : FQuery :=
  ⟨{ form := spell i.left, feminine := i.feminine, ung := i.ung, basis := i.basis,
     masculine := i.lexicon.map fun e => (e.1, spell e.2)
     site := i.site, next := spell i.right, firstRef := i.firstRef,
     nextRef := i.nextRef, nextFeminine := i.nextFeminine,
     principalOrdinal := i.principalOrdinal }, spell p⟩

def history (i : Input) (p : Stem) : History :=
  { proposal := proposal i p, out := spell i.left, origin := i.kOrigin,
    name := i.firstName, ordinal := i.ordinal, jati := i.jati,
    svanga := i.svanga, secondary := i.secondary, marks := i.marks }

def propose (q : FQuery) :=
  masculine agreement q || masculine tas q || masculine thinks q

def Candidate (q : FQuery) := Agreement q ∨ Tas q ∨ Thinks q

theorem propose_iff (q : FQuery) : propose q = true ↔ Candidate q := by
  simp only [propose, Bool.or_eq_true, exactAgreement.iff_spec, exactTas.iff_spec,
    exactManin.iff_spec, Candidate, or_assoc]

def blocked (h : History) :=
  veto penultimate h || veto fixedUse h || veto vrddhi h || veto longBody h || veto classWord h

def Block (i : Input) :=
  ((∃ xs, (spell i.left).toList.dropLast = xs ++ ['k']) ∧
     (i.kOrigin = .vu ∨ i.kOrigin = .taddhita)) ∨
  (i.firstName ∨ i.ordinal) ∨
  ((∃ s, i.secondary = some s ∧ s ≠ .dyed ∧ s ≠ .material) ∧
    ("ñ" ∈ i.marks ∨ "ṇ" ∈ i.marks ∨ "k" ∈ i.marks)) ∨
  (i.svanga ∧ (∃ xs, (spell i.left).toList = xs ++ ['ī']) ∧
    ¬(Inside i.site ∧ spell i.right = "mānin")) ∨
  (i.jati ∧ ¬(Inside i.site ∧ spell i.right = "mānin"))

theorem blocked_iff (i : Input) (p : Stem) (c : Candidate (proposal i p)) :
    blocked (history i p) = true ↔ Block i := by
  have restored : Restored (history i p) := ⟨.inr ⟨rfl,c⟩,rfl⟩
  simp only [blocked, Bool.or_eq_true, exactPenultimate.iff_spec, exactFixedUse.iff_spec,
    exactVrddhi.iff_spec, exactLongBody.iff_spec, exactClass.iff_spec, Penultimate,
    FixedUse, Vrddhi, LongBody, ClassWord, restored, true_and]
  simp only [Block, history, proposal, Manin, and_true, or_assoc]

def eligible (i : Input) (p : Stem) :=
  masculine reaffirm (proposal i p) ||
    (propose (proposal i p) && !blocked (history i p))

def Masculine (i : Input) (p : Stem) :=
  (i.basis,p) ∈ i.lexicon ∧
    (Reaffirm (proposal i p) ∨ (Candidate (proposal i p) ∧ ¬Block i))

def counterparts (i : Input) :=
  (i.lexicon.filter fun e => e.1 == i.basis && eligible i e.2).map (code ∘ Prod.snd)

theorem eligible_iff (i : Input) (p : Stem) :
    eligible i p = true ↔
      Reaffirm (proposal i p) ∨ (Candidate (proposal i p) ∧ ¬Block i) := by
  simp only [eligible, Bool.or_eq_true, exactReaffirm.iff_spec, Bool.and_eq_true,
    propose_iff, Bool.not_eq_true]
  by_cases c : Candidate (proposal i p)
  · simp [c, ← Bool.not_eq_true, blocked_iff i p c]
  · simp [c]

theorem counterparts_iff (i : Input) (s : Text) :
    s ∈ counterparts i ↔ ∃ p, Masculine i p ∧ s = code p := by
  simp only [counterparts, List.mem_map, List.mem_filter, Prod.exists,
    Bool.and_eq_true, beq_iff_eq, eligible_iff, Function.comp_apply]
  constructor
  · rintro ⟨_,p,⟨m,rfl,g⟩,rfl⟩
    exact ⟨p,⟨m,g⟩,rfl⟩
  · rintro ⟨p,⟨m,g⟩,rfl⟩
    exact ⟨_,p,⟨m,rfl,g⟩,rfl⟩

/-! ## Lexical changes

The right term can be a member or a suffix, never both. On the numeral
route we compare 48 with 49 on exactly the same right numeral. For
the negative particle we restrict the comparison to ga. The regular
deletion of n is independently present even in animate reference. -/

def footEdits (f : Frame) : List Text :=
  grant (form "pāda" four "padá" false ⟨f,"padá"⟩) (w "pada") ++
  grant (form "pāda" noPurpose "pad" false ⟨f,"pad"⟩ ||
    form "pāda" ice "pad" false ⟨f,"pad"⟩ ||
    form "pāda" verse "pad" false ⟨f,"pad"⟩) (w "pad")

def Foot (f : Frame) (s : Text) :=
  ((f.left = "pāda" ∧ f.reading = .foot ∧ Inside f.site ∧
    (f.right = "āji" ∨ f.right = "āti" ∨ f.right = "ga" ∨ f.right = "upahata")) ∧
    s = w "pada") ∨
  (((f.left = "pāda" ∧ f.reading = .foot ∧ f.site = .affix "yat" ∧ f.purpose = false) ∨
    (f.left = "pāda" ∧ f.reading = .foot ∧ Inside f.site ∧
      (f.right = "hima" ∨ f.right = "kāṣin" ∨ f.right = "hati")) ∨
    (f.left = "pāda" ∧ f.reading = .rcQuarter ∧ f.site = .affix "śas")) ∧ s = w "pad")

theorem foot_iff (f : Frame) (s : Text) : s ∈ footEdits f ↔ Foot f s := by
  simp only [footEdits, List.mem_append, grant_iff, Bool.or_eq_true,
    exactVocalic.iff_spec, exactNonPurposive.iff_spec, exactIce.iff_spec, exactQuarter.iff_spec,
    Vocalic, NonPurposive, Ice, Quarter, Takes, and_true, Foot, or_assoc]

def words (i : Input) : List Text :=
  let f := frame i
  footEdits f ++
  grant (form "udaka" named "uda" false ⟨f,"uda"⟩ ||
    form "udaka" water "uda" false ⟨f,"uda"⟩) (w "uda") ++
  grant (form "saha" named "sá" false ⟨f,"sá"⟩ ||
    form "saha" extra "sá" false ⟨f,"sá"⟩ ||
    form "saha" accompanying "sá" false ⟨f,"sá"⟩) (w "sa") ++
  grant (form "ekā" afterOne "eka" false ⟨f,"eka"⟩) (w "eka") ++
  grant (addM maker ⟨f,f.left ++ "m"⟩) (code i.left ++ ['m'])

def Lexical (i : Input) (s : Text) :=
  let f := frame i
  Foot f s ∨
  (((f.left = "udaka" ∧ Inside f.site ∧ f.name) ∨
    (f.left = "udaka" ∧ Inside f.site ∧
      (f.right = "peṣam" ∨ f.right = "vāsa" ∨ f.right = "vāhana" ∨ f.right = "dhi"))) ∧
      s = w "uda") ∨
  (((f.left = "saha" ∧ Inside f.site ∧ f.name) ∨
    (f.left = "saha" ∧ Inside f.site ∧ (f.bookEnd ∨ f.surplus)) ∨
    (f.left = "saha" ∧ f.site = .member .avyayibhava ∧ f.timeWord = false)) ∧
      s = w "sa") ∨
  ((f.left = "ekā" ∧ (Inside f.site ∨ (f.family = .taddhita ∧ ∃ k, f.site = .affix k))) ∧
      s = w "eka") ∨
  ((Inside f.site ∧ f.right = "kāra" ∧ (f.left = "satya" ∨ f.left = "agada")) ∧
      s = code i.left ++ ['m'])

theorem words_iff (i : Input) (s : Text) : s ∈ words i ↔ Lexical i s := by
  simp only [words, Lexical, List.mem_append, grant_iff, foot_iff, Bool.or_eq_true,
    exactNamedWater.iff_spec, exactWater.iff_spec, exactNamedCompanion.iff_spec,
    exactExtra.iff_spec, exactAccompanying.iff_spec, exactOne.iff_spec, exactMaker.iff_spec,
    NamedWater, Water, NamedCompanion, Extra, Accompanying, One, Maker, Takes, WithM,
    and_true, or_assoc]

def pairEdits (f : Frame) :=
  grant (shortenPair ⟨"",f,"iṣṭaka"⟩) (w "izwaka") ++
  grant (shortenPair ⟨"",f,"iṣīka"⟩) (w "izIka") ++
  grant (shortenPair ⟨"",f,"māla"⟩) (w "mAla")

def PairedShort (f : Frame) (s : Text) :=
  Inside f.site ∧
    ((f.left = "iṣṭakā" ∧ f.right = "cita" ∧ s = w "izwaka") ∨
     (f.left = "iṣīkā" ∧ f.right = "tūla" ∧ s = w "izIka") ∨
     (f.left = "mālā" ∧ f.right = "bhārin" ∧ s = w "mAla"))

theorem pairs_iff (f : Frame) (s : Text) : s ∈ pairEdits f ↔ PairedShort f s := by
  simp [pairEdits, grant_iff, exactPairs.iff_spec, OrderedPair, PairedShort,
    and_assoc, or_assoc, and_or_left]

def changes (f : Frame) :=
  grant (form "tri" (number 1) "trayas" false ⟨f,"trayas"⟩) (w "trayas")

def TripleStem (f : Frame) (s : Text) :=
  (f.left = "tri" ∧ Number f 1) ∧ s = w "trayas"

theorem changes_iff (f : Frame) (s : Text) : s ∈ changes f ↔ TripleStem f s := by
  simp only [changes, grant_iff, exactTriple.iff_spec, Triple, Takes, and_true, TripleStem]

def relax (f : Frame) := higher ⟨f,"tri"⟩
def Relax (f : Frame) := f.left = "tri" ∧ Number f 40

theorem relax_iff (f : Frame) : relax f = true ↔ Relax f := by
  simp [relax, exactForty.iff_spec, Higher, Allows, Relax]

def negSite (i : Input) (s : String) : Negative :=
  ⟨i.negative,i.site,spell i.right,(s,spell i.right)⟩

def deletes (i : Input) :=
  spell i.left == "na" && spell i.right == "ga" && deleteN (negSite i "a")

def Deletes (i : Input) :=
  spell i.left = "na" ∧ spell i.right = "ga" ∧ i.negative = .particle ∧ Inside i.site

theorem deletes_iff (i : Input) : deletes i = true ↔ Deletes i := by
  simp [deletes, Deletes, exactNegative.iff_spec, DeletedN, negSite, and_assoc]

def retainedN (i : Input) :=
  naga ⟨negSite i "na",i.root,i.affix,i.animate⟩

def RetainedN (i : Input) :=
  i.animate = false ∧ i.root = "gam" ∧ i.affix = "ḍa"

theorem retained_iff (i : Input) (d : Deletes i) :
    retainedN i = true ↔ RetainedN i := by
  simp [retainedN, exactNaga.iff_spec, Naga, negSite, RetainedN, d.2.1, d.2.2.1, d.2.2.2]

/-! ## Length at a surviving first member

The last phone is read once in both alphabets. The fallback for an
empty first member cannot enter a licensed result. Same-sense use is
computed from the very lexicon used in the masculine test. -/

def base (i : Input) := i.left.dropLast
def endPhone (i : Input) := i.left.getLast?.getD (.listed .a)

theorem split_first (i : Input) (h : i.left ≠ []) :
    code i.left = code (base i) ++ [Strong.slp (endPhone i)] := by
  have p : base i ++ [endPhone i] = i.left := by
    unfold base endPhone
    rw [List.getLast?_eq_getLast h]
    exact List.dropLast_concat_getLast h
  conv => lhs; rw [← p]
  simp [code, Phonemes.slp]

def gha (i : Input) (change : String) : Length :=
  { base := spell (base i), finalSound := Nasal.iast (endPhone i), source := i.origin
    site := i.site, next := spell i.right, nadi := i.nadi, markers := i.marks
    sameSense := i.lexicon.any fun e => e.1 == i.basis
    result := spell (base i) ++ change }

def ghaFirm (i : Input) :=
  grant (ngi (gha i "i") && !afterUgit (gha i "i")) (code (base i) ++ ['i'])

def GhaFirm (i : Input) (s : Text) :=
  ((Ghadi (gha i "i") ∧ i.origin = .ngi ∧ Nasal.iast (endPhone i) = "ī" ∧
    (∃ p, (i.basis,p) ∈ i.lexicon) ∧ More (spell (base i))) ∧ ¬AfterUgit (gha i "i")) ∧
    s = code (base i) ++ ['i']

private theorem neg_true (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide

theorem ghaFirm_iff (i : Input) (s : Text) : s ∈ ghaFirm i ↔ GhaFirm i s := by
  rw [ghaFirm, grant_iff, Bool.and_eq_true, neg_true, exactUgit.iff_spec,
    exactNgi.iff_spec]
  simp [GhaFirm, Ngi, gha]

def ghaFree (i : Input) :=
  grant (residue (gha i "i") || afterUgit (gha i "i")) (code (base i) ++ ['i']) ++
  grant (residue (gha i "u") || afterUgit (gha i "u")) (code (base i) ++ ['u'])

def GhaFree (i : Input) (s : Text) :=
  ((Residue (gha i "i") ∨ AfterUgit (gha i "i")) ∧ s = code (base i) ++ ['i']) ∨
  ((Residue (gha i "u") ∨ AfterUgit (gha i "u")) ∧ s = code (base i) ++ ['u'])

theorem ghaFree_iff (i : Input) (s : Text) : s ∈ ghaFree i ↔ GhaFree i s := by
  simp only [ghaFree, GhaFree, List.mem_append, grant_iff, Bool.or_eq_true,
    exactResidue.iff_spec, exactUgit.iff_spec]

def galavaSite (i : Input) (c : Char) : LengthConditions.Short :=
  ⟨inside i.site, code (base i), Strong.slp (endPhone i), i.origin == .ngi,
    i.indeclinable, i.glideClass, i.bhruGroup, code (base i) ++ [c]⟩

def reductions (i : Input) :=
  (['i','u','f'].filter fun c => LengthConditions.galava (galavaSite i c)).map
    fun c => code (base i) ++ [c]

def Reduced (i : Input) (s : Text) :=
  Inside i.site ∧ i.origin ≠ .ngi ∧ i.indeclinable = false ∧
    code i.left ≠ w "kArIzaganDI" ∧ (i.bhruGroup ∨ i.glideClass = false) ∧
    ∃ c, LengthConditions.ShortPair (Strong.slp (endPhone i)) c ∧ s = code (base i) ++ [c]

private theorem inside_iff (a : Site) : inside a = true ↔ Inside a := by
  cases a <;> simp [inside, Inside]

theorem reductions_iff (i : Input) (h : i.left ≠ []) (s : Text) :
    s ∈ reductions i ↔ Reduced i s := by
  rw [reductions, List.mem_map, Reduced, split_first i h]
  simp only [List.mem_filter, LengthConditions.exactGalava.iff_spec,
    LengthConditions.Galava, galavaSite, inside_iff, beq_eq_false_iff_ne,
    List.append_cancel_left_eq, List.cons.injEq, and_true]
  constructor
  · rintro ⟨c,⟨mem,m,a,d,e,b,z,k,r⟩,rfl⟩
    refine ⟨m,a,d,e,b,c,?_,rfl⟩
    rcases r with rfl | ⟨_,rfl⟩
    · exact k
    · simp [LengthConditions.ShortPair] at k
      simp at mem
      rcases k with ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨eq,_⟩ <;> simp [eq] at mem
  · rintro ⟨m,a,d,e,b,c,k,rfl⟩
    refine ⟨c,⟨?_,m,a,d,e,b,c,k,.inl rfl⟩,rfl⟩
    rcases k with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide

/-! ## A replacement from the last vowel

For 92 a cut need not be supplied. Search all splits of the same
first member. Only a vowel with no later vowel can survive the
local test. The written output forgets the local high on the new i.
-/

abbrev Split := Text × Char × Text

def cuts : Text → List Split
  | [] => []
  | c :: cs => ([],c,cs) :: (cuts cs).map (fun z => (c :: z.1,z.2))

theorem cuts_iff (xs a : Text) (v : Char) (b : Text) :
    (a,v,b) ∈ cuts xs ↔ xs = a ++ v :: b := by
  induction xs generalizing a with
  | nil => cases a <;> simp [cuts]
  | cons c cs ih =>
    cases a with
    | nil => simp [cuts, eq_comm]
    | cons d ds =>
      simp [cuts, ih, and_assoc, exists_and_left, and_left_comm]

def direction (i : Input) (z : Split) : LengthConditions.Direction :=
  ⟨Phonemes.slp i.left,i.pronominal,z.1,z.2.1,z.2.2,i.root,i.zeroSuffix,
    z.1 ++ w "adri",0⟩

def directions (i : Input) :=
  ((cuts (code i.left)).filter fun z =>
    inside i.site && LengthConditions.adri (direction i z)).map fun z => z.1 ++ w "adri"

def Directional (i : Input) (s : Text) :=
  Inside i.site ∧
  ((Phonemes.slp i.left = "vizvak" ∨ Phonemes.slp i.left = "deva") ∨ i.pronominal) ∧
  i.root = "aYc" ∧ i.zeroSuffix ∧
    ∃ a v b, code i.left = a ++ v :: b ∧ v ∈ NominalBases.vowels ∧
      (∀ c ∈ b, c ∉ NominalBases.vowels) ∧ s = a ++ w "adri"

theorem directions_iff (i : Input) (s : Text) :
    s ∈ directions i ↔ Directional i s := by
  simp only [directions, List.mem_map, Prod.exists, List.mem_filter, cuts_iff,
    Bool.and_eq_true, inside_iff, LengthConditions.exactAdri.iff_spec,
    LengthConditions.Adri, direction, and_true]
  constructor
  · rintro ⟨a,v,b,⟨k,m,n,r,t,u,w⟩,rfl⟩
    exact ⟨m,n,r,t,a,v,b,k,u,w,rfl⟩
  · rintro ⟨m,n,r,t,a,v,b,k,u,w,rfl⟩
    exact ⟨a,v,b,⟨k,m,n,r,t,u,w⟩,rfl⟩

/-! ## Competition

An applicable categorical prescription is resolved first. The
numeral relaxation and the optional retention of n withdraw the
unconditional character of their own defaults. The residual nadī
and Gālava options both contribute to the short possibilities.
Where two such grounds license the same stem we compare extensionally.
-/

def whenTrue (b : Bool) (xs : List Text) := if b then xs else []

private theorem when_iff (b : Bool) (xs : List Text) (s : Text) :
    s ∈ whenTrue b xs ↔ b = true ∧ s ∈ xs := by
  cases b <;> simp [whenTrue]

def required (i : Input) :=
  words i ++ pairEdits (frame i) ++ whenTrue (!relax (frame i)) (changes (frame i)) ++
  grant (deletes i && !retainedN i) (w "a") ++ ghaFirm i ++
  whenTrue i.bhruGroup (reductions i) ++ directions i

def Required (i : Input) (s : Text) :=
  Lexical i s ∨ PairedShort (frame i) s ∨
  (¬Relax (frame i) ∧ TripleStem (frame i) s) ∨
  ((Deletes i ∧ ¬RetainedN i) ∧ s = w "a") ∨ GhaFirm i s ∨
  (i.bhruGroup ∧ Reduced i s) ∨ Directional i s

theorem required_iff (i : Input) (h : i.left ≠ []) (s : Text) :
    s ∈ required i ↔ Required i s := by
  have n : (deletes i && !retainedN i) = true ↔ Deletes i ∧ ¬RetainedN i := by
    rw [Bool.and_eq_true, deletes_iff, neg_true]
    exact and_congr_right fun d => not_congr (retained_iff i d)
  have r : (!relax (frame i)) = true ↔ ¬Relax (frame i) := by
    rw [neg_true, relax_iff]
  simp only [required, Required, List.mem_append, words_iff, pairs_iff, when_iff,
    grant_iff, n, r, changes_iff, ghaFirm_iff, reductions_iff i h, directions_iff, or_assoc]

def optional (i : Input) :=
  let f := frame i
  grant (form "pāda" noise "pad" true ⟨f,"pad"⟩) (w "pad") ++
  grant (form "udaka" fill "uda" true ⟨f,"uda"⟩ ||
    form "udaka" nine "uda" true ⟨f,"uda"⟩) (w "uda") ++
  grant (form "saha" subordinate "sá" true ⟨f,"sá"⟩) (w "sa") ++
  changes f ++ grant (deletes i) (w "a") ++ ghaFree i ++ reductions i

def Alternative (i : Input) (s : Text) :=
  let f := frame i
  ((f.left = "pāda" ∧ Inside f.site ∧
    (f.right = "ghoṣa" ∨ f.right = "miśra" ∨ f.right = "śabda")) ∧ s = w "pad") ∨
  (((f.left = "udaka" ∧ Inside f.site ∧ f.toFill ∧ Lone (i.right.map Phone.base)) ∨
    (f.left = "udaka" ∧ Inside f.site ∧
      (f.right = "mantha" ∨ f.right = "odana" ∨ f.right = "saktu" ∨ f.right = "bindu" ∨
        f.right = "vajra" ∨ f.right = "bhāra" ∨ f.right = "hāra" ∨ f.right = "vīvadha" ∨
        f.right = "gāha"))) ∧ s = w "uda") ∨
  ((f.left = "saha" ∧ f.site = .member .bahuvrihi) ∧ s = w "sa") ∨
  TripleStem f s ∨ (Deletes i ∧ s = w "a") ∨ GhaFree i s ∨ Reduced i s

theorem optional_iff (i : Input) (h : i.left ≠ []) (s : Text) :
    s ∈ optional i ↔ Alternative i s := by
  simp only [optional, Alternative, List.mem_append, grant_iff, Bool.or_eq_true,
    exactNoise.iff_spec, exactVessel.iff_spec, exactNine.iff_spec, exactSubordinate.iff_spec,
    Noise, Vessel, Nine, Subordinate, Allows, true_or, and_true, changes_iff, deletes_iff,
    ghaFree_iff, reductions_iff i h, or_assoc]
  rfl

/-! ## Regular joined strings

We limit the comparison to the cited rules on one immediate site.
A surviving masculine counterpart replaces the feminine stem, so
there is then no feminine ending for a shortening rule to read.
The branches below presuppose no further lexical changes to those
counterparts. A categorical change removes the unchanged alternative.
Other competing mandatory treatments are outside this local comparison.
The listed special saha uses exclude blessings and inference-only
associations, as in the distinction at 6.3.80 and 83.
-/

def selected (i : Input) :=
  let ms := counterparts i
  if ms.isEmpty then
    let req := required i
    if req.isEmpty then optional i ++ [code i.left] else req
  else ms

def Selected (i : Input) (s : Text) :=
  (∃ p, Masculine i p ∧ s = code p) ∨
  ((¬∃ p, Masculine i p) ∧
   (Required i s ∨ ((¬∃ t, Required i t) ∧ (Alternative i s ∨ s = code i.left))))

private theorem empty_iff (xs : List Text) :
    xs.isEmpty = true ↔ ¬∃ x, x ∈ xs := by
  cases xs <;> simp

theorem selected_iff (i : Input) (h : i.left ≠ []) (s : Text) :
    s ∈ selected i ↔ Selected i s := by
  have noMale : (counterparts i).isEmpty = true ↔ ¬∃ p, Masculine i p := by
    rw [empty_iff]
    simp only [counterparts_iff]
    constructor
    · rintro no ⟨p,m⟩
      exact no ⟨_,p,m,rfl⟩
    · rintro no ⟨_,p,m,_⟩
      exact no ⟨p,m⟩
  have noReq : (required i).isEmpty = true ↔ ¬∃ t, Required i t := by
    simp only [empty_iff, required_iff i h]
  unfold selected
  dsimp only
  split
  · rename_i e
    have mm := noMale.mp e
    have no : ¬∃ p, Masculine i p ∧ s = code p := by
      rintro ⟨p,m,_⟩
      exact mm ⟨p,m⟩
    split
    · rename_i r
      have rr := noReq.mp r
      have n : ¬Required i s := fun p => rr ⟨_,p⟩
      simp [Selected, no, mm, n, rr, optional_iff i h]
    · rename_i r
      simp only [Selected, no, false_or, and_iff_right mm,
        mt noReq.mpr r, false_and, or_false, required_iff i h]
  · rename_i e
    simp only [Selected, mt noMale.mpr e, false_and, or_false, counterparts_iff]

def regular (i : Input) :=
  (selected i).map fun s => s ++ code i.right

def Ordinary (i : Input) (t : Text) :=
  ∃ s, Selected i s ∧ t = s ++ code i.right

theorem regular_iff (i : Input) (h : i.left ≠ []) (t : Text) :
    t ∈ regular i ↔ Ordinary i t := by
  simp only [regular, List.mem_map, selected_iff i h, Ordinary, eq_comm (a := t)]

/-! ## Subtracting the regular results from the matching records -/

def record (i : Input) (t : Text) : LengthConditions.Received :=
  ⟨code i.left, code i.right, i.denotation, regular i ++ i.otherRegular, i.citations, t⟩

def received (i : Input) :=
  whenTrue (inside i.site) (LengthConditions.collect (record i []))

def Exceptional (i : Input) (t : Text) :=
  Inside i.site ∧
    (∃ r ∈ i.citations, r.first = code i.left ∧ r.last = code i.right ∧
      r.denotation = i.denotation ∧ r.form = t) ∧
    t ≠ code i.left ++ code i.right ∧ ¬Ordinary i t ∧ t ∉ i.otherRegular

theorem received_iff (i : Input) (h : i.left ≠ []) (t : Text) :
    t ∈ received i ↔ Exceptional i t := by
  rw [received, when_iff, inside_iff]
  change Inside i.site ∧ t ∈ LengthConditions.collect (record i t) ↔ _
  have law := LengthConditions.exactReceived.iff_spec (record i t)
  change (LengthConditions.collect (record i t)).contains t = true ↔ _ at law
  rw [List.contains_iff] at law
  rw [law, LengthConditions.ReceivedSpec]
  simp only [record, List.mem_append, regular_iff i h, not_or, Exceptional]
  constructor
  · rintro ⟨m,r,c,f,l,d,e,u,n⟩
    exact ⟨m,⟨r,c,f,l,d,e⟩,u,n⟩
  · rintro ⟨m,⟨r,c,f,l,d,e⟩,u,n⟩
    exact ⟨m,r,c,f,l,d,e,u,n⟩

def valid (i : Input) :=
  !i.left.isEmpty && !i.right.isEmpty && i.site != .outside &&
    (i.negative != .particle || deletes i)

def Domain (i : Input) :=
  i.left ≠ [] ∧ i.right ≠ [] ∧ i.site ≠ .outside ∧
    (i.negative = .particle → Deletes i)

theorem valid_iff (i : Input) : valid i = true ↔ Domain i := by
  by_cases n : i.negative = .particle <;>
    simp [valid, Domain, n, deletes_iff, and_assoc]

inductive Path where
  | ordinary | received
  deriving DecidableEq

def run (i : Input) : List (Path × Text) :=
  if valid i then
    (regular i).map (Prod.mk Path.ordinary) ++ (received i).map (Prod.mk Path.received)
  else []

def Derives (i : Input) (p : Path) (t : Text) :=
  Domain i ∧ match p with
    | .ordinary => Ordinary i t
    | .received => Exceptional i t

-- connects: Panini.Certified.WordJoins | Panini.Certified.LengthConditions | run_iff | All surviving regular joins and both lengths of optional first members exclude the same spellings from the received class.
theorem run_iff (i : Input) (p : Path) (t : Text) :
    (p,t) ∈ run i ↔ Derives i p t := by
  unfold run
  split
  · rename_i v
    have h := (valid_iff i).mp v
    cases p <;> simp [Derives, h, regular_iff i h.1, received_iff i h.1]
  · rename_i v
    simp [Derives, mt (valid_iff i).mpr v]

theorem progress (i : Input) : Domain i ↔ ∃ p t, Derives i p t := by
  constructor
  · intro d
    have choice : ∃ s, Selected i s := by
      by_cases m : ∃ p, Masculine i p
      · obtain ⟨p,g⟩ := m
        exact ⟨_,.inl ⟨p,g,rfl⟩⟩
      by_cases req : ∃ t, Required i t
      · obtain ⟨t,r⟩ := req
        exact ⟨t,.inr ⟨m,.inl r⟩⟩
      exact ⟨_,.inr ⟨m,.inr ⟨req,.inr rfl⟩⟩⟩
    obtain ⟨s,g⟩ := choice
    exact ⟨.ordinary,_,d,s,g,rfl⟩
  · rintro ⟨_,_,d,_⟩
    exact d

def grammar : Pass Input Path Text := ⟨Domain,Derives,run,run_iff,progress⟩

theorem provenance {i : Input} {p q : Path} {t : Text}
    (a : (p,t) ∈ run i) (b : (q,t) ∈ run i) : p = q := by
  have x := ((run_iff i p t).mp a).2
  have y := ((run_iff i q t).mp b).2
  cases p <;> cases q
  · rfl
  · exact False.elim (y.2.2.2.1 x)
  · exact False.elim (x.2.2.2.1 y)
  · rfl

/-! ## Checks on the subtraction and on competing edits

The controls use the local examples at 37, 41, 44, 48–49, 59, 77,
79, 92 and 109. The extra vessel records and changes to the features
are test data, with no independent claim of attestation.
-/

private def phones (s : String) := (Phonemes.readSLP? s).getD []

private def waterPot : Input :=
  { left := phones "udaka", right := phones "kumBa", toFill := true, denotation := 1,
    citations := [⟨w "udaka",w "kumBa",1,w "udakumBa"⟩,
      ⟨w "udaka",w "kumBa",1,w "udakakumBa"⟩,⟨w "udaka",w "kumBa",2,w "udkumBa"⟩] }

theorem vessels :
    run waterPot = [(.ordinary,w "udakumBa"),(.ordinary,w "udakakumBa")] ∧
    run {waterPot with right := phones "sTAla"} = [(.ordinary,w "udakasTAla")] ∧
    run {waterPot with toFill := false} =
      [(.ordinary,w "udakakumBa"),(.received,w "udakumBa")] := by
  exact ⟨rfl,rfl,rfl⟩

private def belly : Input :=
  { left := phones "pfzad", right := phones "udara", denotation := 1,
    citations := [⟨w "pfzad",w "udara",1,w "pfzodara"⟩] }

theorem citation :
    run belly = [(.ordinary,w "pfzadudara"),(.received,w "pfzodara")] ∧
    run {belly with otherRegular := [w "pfzodara"]} = [(.ordinary,w "pfzadudara")] ∧
    run {belly with denotation := 2} = [(.ordinary,w "pfzadudara")] := by
  exact ⟨rfl,rfl,rfl⟩

private def cook : Input :=
  { left := phones "pAcikA", right := phones "BAryA", feminine := true,
    site := .member .bahuvrihi, nextFeminine := true, lexicon := [(0,phones "pAcaka")],
    kOrigin := .vu }

private def className : Input :=
  { left := phones "kaWI", right := phones "mAnin", feminine := true,
    lexicon := [(0,phones "kaWa")], jati := true, origin := .ngi }

theorem veto_and_reassertion :
    regular cook = [w "pAcikABAryA"] ∧
    regular {cook with kOrigin := .other} = [w "pAcakaBAryA"] ∧
    regular {cook with site := .member .karmadharaya} = [w "pAcakaBAryA"] ∧
    regular className = [w "kaWamAnin"] ∧
    regular {className with basis := 1} = [w "kaWImAnin"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private def woman : Input :=
  { left := phones "strI", right := phones "tara", feminine := true, origin := .ngi,
    nadi := true, site := .affix "tarap" }

private def three : Input :=
  { left := phones "tri", right := phones "daSan", cardinal := some 10,
    site := .member .dvandva }

private def mountain : Input :=
  { left := phones "na", right := phones "ga", negative := .particle, root := "gam",
    affix := "ḍa" }

theorem contrasts :
    regular woman = [w "stritara", w "strItara"] ∧
    regular three = [w "trayasdaSan"] ∧
    regular {three with right := phones "paYcASat", cardinal := some 50} =
      [w "trayaspaYcASat", w "tripaYcASat"] ∧
    regular mountain = [w "aga", w "naga"] ∧
    regular {mountain with animate := true} = [w "aga"] ∧
    run {mountain with site := .outside} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private def sectionEnd : Input :=
  { left := phones "saha", right := phones "muhUrta", timeWord := true,
    site := .member .avyayibhava, bookEnd := true }

private def toward : Input :=
  { left := phones "vizvak", right := phones "aYc", root := "aYc", zeroSuffix := true }

theorem environments :
    regular sectionEnd = [w "samuhUrta"] ∧
    regular {sectionEnd with bookEnd := false} = [w "sahamuhUrta"] ∧
    selected toward = [w "vizvadri"] ∧
    selected {toward with zeroSuffix := false} = [w "vizvak"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def limb : Input :=
  { left := phones "pAda", right := phones "ga", reading := .foot }

theorem foot_contrasts :
    regular limb = [w "padaga"] ∧
    regular {limb with right := phones "hima"} = [w "padhima"] ∧
    regular {limb with right := phones "miSra", reading := .coin} =
      [w "padmiSra", w "pAdamiSra"] ∧
    selected {limb with right := phones "ya", site := .affix "yat"} = [w "pad"] ∧
    selected {limb with right := phones "ya", site := .affix "yat", purpose := true} =
      [w "pAda"] ∧
    selected {limb with right := phones "Sas", site := .affix "śas", reading := .rcQuarter} =
      [w "pad"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem obligatory_and_optional :
    regular {waterPot with right := phones "meGa", name := true, toFill := false} =
      [w "udameGa"] ∧
    regular {waterPot with right := phones "odana", toFill := false} =
      [w "udaodana",w "udakaodana"] ∧
    regular {left := phones "ekA", right := phones "kzIra"} = [w "ekakzIra"] ∧
    regular {left := phones "mAlA", right := phones "BArin"} = [w "mAlaBArin"] ∧
    regular {left := phones "satya", right := phones "kAra"} = [w "satyamkAra"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-! ## What a following ch can see

Compare an ordinary pada seam in the compound calculation with
the end of a separately analysed word in connected speech. In the
latter case the unit can also be word-final tra from tral or the
ṅ-marked replacement of tha, with any earlier material outside the
window. Only the connected ṛc prescription of 6.3.133 is compared
against ordinary unchanged quantity there. We use plain hosts, outside
the marked particles of 6.1.74. See Kāśikā on
[6.1.73–76](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/)
and the reading of 133 in `LengthConditions`.

This second operation asks which regular derivations feed tuk or its
omission. It keeps the inserted dental prior to further assimilation.
An external unit is not eligible for the compound reception rule.
-/

structure Contact where
  i : Input
  connected : Bool
  rc : Bool := false
  origin : LengthConditions.Origin := .word
  markers : Text := []

def extended (i : Input) :=
  code (base i) ++ [B151.lengthen (Strong.slp (endPhone i))]

def metre (c : Contact) : LengthConditions.Verse :=
  ⟨c.connected,c.rc,c.origin,c.markers,
    ⟨code (base c.i),Strong.slp (endPhone c.i),[],extended c.i⟩⟩

def Stretched (c : Contact) :=
  c.connected ∧ c.rc ∧
    StemLength.Lengthened (metre c).unit ∧
    ((c.origin = .word ∧
      (code c.i.left = w "tu" ∨ code c.i.left = w "nu" ∨ code c.i.left = w "Ga" ∨
       code c.i.left = w "makzu" ∨ code c.i.left = w "ku" ∨ code c.i.left = w "uruzya")) ∨
     (c.origin = .tral ∧ code c.i.left = w "tra") ∨
     (c.origin = .fromTha ∧ 'N' ∈ c.markers ∧ code c.i.left = w "ta"))

theorem metre_iff (c : Contact) (h : c.i.left ≠ []) :
    LengthConditions.verse (metre c) = true ↔ Stretched c := by
  have split : (metre c).unit.old = code c.i.left := (split_first c.i h).symm
  rw [LengthConditions.exactVerse.iff_spec, LengthConditions.VerseSpec]
  simp only [split]
  simp only [Stretched, metre, true_and]

def hosts (c : Contact) : List Text :=
  if inside c.i.site && valid c.i then selected c.i
  else if c.i.site == .outside && !c.i.left.isEmpty then
    if LengthConditions.verse (metre c) then [extended c.i] else [code c.i.left]
  else []

def Host (c : Contact) (s : Text) :=
  (Inside c.i.site ∧ Domain c.i ∧ Selected c.i s) ∨
    (c.i.site = .outside ∧ c.i.left ≠ [] ∧
      ((Stretched c ∧ s = extended c.i) ∨ (¬Stretched c ∧ s = code c.i.left)))

theorem hosts_iff (c : Contact) (s : Text) : s ∈ hosts c ↔ Host c s := by
  have a : (inside c.i.site && valid c.i) = true ↔ Inside c.i.site ∧ Domain c.i := by
    rw [Bool.and_eq_true, inside_iff, valid_iff]
  have b : (c.i.site == .outside && !c.i.left.isEmpty) = true ↔
      c.i.site = .outside ∧ c.i.left ≠ [] := by simp
  unfold hosts
  split
  · rename_i ok
    obtain ⟨m,d⟩ := a.mp ok
    simp [selected_iff c.i d.1, Host, m, d, d.2.2.1]
  · rename_i bad
    have out := mt a.mpr bad
    rw [Host, ← and_assoc, or_iff_right (fun t => out t.1)]
    split
    · rename_i ext
      obtain ⟨site,h⟩ := b.mp ext
      split
      · rename_i v
        simp [site,h,(metre_iff c h).mp v]
      · rename_i v
        simp [site,h,mt (metre_iff c h).mpr v]
    · rename_i no
      rw [← and_assoc, iff_false_intro (mt b.mpr no)]
      simp

def letter : Phone → Sandhi.Letter
  | .listed x => Sandhi.basic x
  | .aa => Sandhi.aa
  | .ii => Sandhi.ii
  | .uu => Sandhi.uu
  | .rr => Sandhi.rr

def audible (s : Text) : Sandhi.Letter :=
  ((s.getLast?.bind Phonemes.readChar?).map letter).getD .accessory

def onset (c : Contact) :=
  (c.i.right.head?.map letter).getD .accessory

def window (c : Contact) (s : Text) (insert : Bool) : Sandhi.Window :=
  ⟨audible s,onset c,c.connected,
    if insert then [audible s,Sandhi.basic .t,onset c] else [audible s,onset c]⟩

def alternatives (c : Contact) (s : Text) :=
  grant (Sandhi.tukShort (window c s true) || Sandhi.longT (window c s true))
    (s ++ 't' :: code c.i.right) ++
  grant (Sandhi.finalT ⟨window c s false,true,.other,.other⟩) (s ++ code c.i.right)

def Treatment (c : Contact) (s t : Text) :=
  c.connected ∧ c.i.right.head? = some (.listed .ch) ∧
    (((Sandhi.Short (audible s) ∨ Sandhi.Long (audible s)) ∧ t = s ++ 't' :: code c.i.right) ∨
     (Sandhi.Long (audible s) ∧ t = s ++ code c.i.right))

theorem onset_iff (c : Contact) :
    onset c = Sandhi.basic .ch ↔ c.i.right.head? = some (.listed .ch) := by
  unfold onset
  cases c.i.right.head? with
  | none => decide
  | some p => cases p <;> simp [letter, Sandhi.basic, Sandhi.aa, Sandhi.ii, Sandhi.uu, Sandhi.rr]

theorem alternatives_iff (c : Contact) (s t : Text) :
    t ∈ alternatives c s ↔ Treatment c s t := by
  simp only [alternatives, List.mem_append, grant_iff, Bool.or_eq_true,
    Sandhi.exactShort.iff_spec, Sandhi.exactLong.iff_spec, Sandhi.exactFinal.iff_spec,
    Sandhi.TukShort, Sandhi.LongT, Sandhi.FinalT, Sandhi.Special, window,
    ite_true, Bool.false_eq_true, ite_false, Treatment]
  by_cases e : onset c = Sandhi.basic .ch
  · simp [e, (onset_iff c).mp e, and_assoc, and_or_left, or_and_right]
  · simp [e, mt (onset_iff c).mpr e]

def contact (c : Contact) : List (Text × Text) :=
  (hosts c).flatMap fun s => (alternatives c s).map (Prod.mk s)

-- connects: Panini.Certified.LengthConditions | Panini.Certified.Sandhi | contact_iff | Only the realized long vowel can spare a word-final host the t before ch, including a vowel lengthened in connected ṛc.
theorem contact_iff (c : Contact) (s t : Text) :
    (s,t) ∈ contact c ↔ Host c s ∧ Treatment c s t := by
  simp only [contact, List.mem_flatMap, List.mem_map, Prod.mk.injEq, hosts_iff,
    alternatives_iff]
  constructor
  · rintro ⟨v,g,w,k,rfl,rfl⟩
    exact ⟨g,k⟩
  · rintro ⟨g,k⟩
    exact ⟨_,g,_,k,rfl,rfl⟩

/-- Constructed contacts. The kuṭī example tests the two quantities
under the supplied ordinary shortening analysis. The tu example
changes only the register, and the last contrast tests the source
of a final tra with identical pronunciation. -/
private def hut : Contact :=
  { i := { left := phones "kuwI", right := phones "CAyA" }, connected := true }

private def tu : Contact :=
  { i := { left := phones "tu", right := phones "Candas", site := .outside },
    connected := true, rc := true }

theorem length_consequences :
    contact hut = [(w "kuwi",w "kuwitCAyA"),(w "kuwI",w "kuwItCAyA"),
                   (w "kuwI",w "kuwICAyA")] ∧
    contact tu = [(w "tU",w "tUtCandas"),(w "tU",w "tUCandas")] ∧
    contact {tu with rc := false} = [(w "tu",w "tutCandas")] ∧
    contact {tu with connected := false} = [] ∧
    contact {tu with i.left := phones "tra", origin := .tral} =
      [(w "trA",w "trAtCandas"),(w "trA",w "trACandas")] ∧
    contact {tu with i.left := phones "tra"} = [(w "tra",w "tratCandas")] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.StemJoining
