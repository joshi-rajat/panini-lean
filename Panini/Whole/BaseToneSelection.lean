import Panini.Certified.PronounScope
import Panini.Certified.AccentBases
import Panini.Certified.Consonants

/-!
# Nominal accent proposals and the next low vowel

For one analyzed simple nominal, enumerate the independent accents
licensed by the specified 6.1 prescriptions and realize their dependent
svarita in saṃhitā. The word is left-isolated. The right context supplies
only the next independent tone, when present.

The analysis gives an ordinary suP identity (no śi substitution), gender,
actual SLP1 base and ending, and any lexical, semantic and derivational
information needed at this point. The spelling tested for 201–210 is the
uninflected stem, so those readings concern inflections retaining that
stem. For 168 the stem before locative plural su is a separate comparison
form. For numerals supply the original analysis and citation even when
the effective key has changed. An absent ending denotes elision with
its slot still known. We do not derive segments or validate the supplied
history against a lexicon.

Scope follows the readings documented at the corresponding exact theorems
in PronounScope, AccentBases and Consonants, in particular Kāśikā on
6.1.172, 179–181, 191, 199 and 205–210 (both items carried into 210).
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/

This is a language of *positive proposals*. We resolve the numeral
competition and the obligatory versus optional initial accent, retaining
coincident proposals only once. We do not settle further competition
between independent families or apply other rules such as the oblique
vetoes of 182–184. Realization describes each proposal assuming it wins.
When none applies we return the empty list. An inherited reading may
still be available elsewhere.
-/

namespace Panini.Whole.BaseToneSelection

open Batch Certified AccentBases
open B132 (Pattern Tone nuclei acute lows)
open Indeclinables (Slot Gender NominalCase)

structure Input where
  base : String
  ending : Option String
  slot : Slot
  gender : Gender := .masculine
  key : String := ""
  citation : String := ""
  source : Option Labels.Stem := none
  comparison : String := ""
  affix : Labels.Affix := .other
  meaning : Use := .other
  name : Bool := false
  akac : Bool := false
  register : Register := .ordinary
  school : B200.School := .common
  next : Option B200.Accent := none

def row : NominalCase → Nat
  | .nominative => 1 | .accusative => 2 | .instrumental => 3
  | .dative => 4 | .ablative => 5 | .genitive => 6 | .locative => 7

def endingId (s : Slot) : Suffix :=
  if s == ⟨.nominative,.plural⟩ then .jas
  else if s == ⟨.accusative,.plural⟩ then .shas else .other

def analysis (x : Input) : Form :=
  {base := x.base, ending := x.ending.getD "", key := x.key, citation := x.citation,
   suffix := endingId x.slot, caseNo := row x.slot.caseName, locativeStem := x.comparison,
   strong := PronounScope.endingRule .ordinary ⟨x.gender,.sup x.slot⟩,
   shat := x.source.any Labels.sat, elided := x.ending.isNone, akac := x.akac,
   register := x.register, name := x.name, meaning := x.meaning,
   nistha := PronounScope.tagged .nistha x.affix}

def Strong (x : Input) :=
  x.gender ≠ .neuter ∧ (x.slot.caseName = .nominative ∨
    (x.slot.caseName = .accusative ∧ x.slot.number ≠ .plural))

def Counted (x : Input) :=
  (∃ s, x.source = some s ∧ (PronounScope.finalSat s ∨ PronounScope.datiSat s)) ∨
  x.citation = "tri" ∨ x.citation = "catur"

theorem strong_iff (x : Input) : (analysis x).strong = true ↔ Strong x := by
  simp [analysis,PronounScope.exactSut.iff_spec,PronounScope.sutSpec,Strong]

theorem counted_iff (x : Input) : Numeral (analysis x) ↔ Counted x := by
  cases e : x.source <;> simp [Numeral,analysis,Counted,e,Labels.sat,
    PronounScope.exactFinalSat.iff_spec,PronounScope.exactDatiSat.iff_spec]

theorem slot_valid (x : Input) : Sup (analysis x) := by
  change 0 < row x.slot.caseName ∧ row x.slot.caseName < 8
  cases x.slot.caseName <;> decide

def width (x : Input) := nuclei x.base + nuclei (x.ending.getD "")

def candidate (x : Input) (i : Nat) : Ask :=
  ⟨analysis x,(B130.place .acute i (word (analysis x))).map readTone⟩

theorem primary (x : Input) (i : Nat) (h : i < width x) :
    (candidate x i).out = acute i (width x - i - 1) := by
  have b : i < (word (analysis x)).length := by rw [size_iff]; exact h
  unfold candidate
  rw [acutePattern _ _ b,size_iff]
  rfl

theorem peak_iff (x : Input) (i j : Nat) (h : i < width x) :
    Peak (candidate x i) j ↔ i = j := by
  change (j < width x ∧ (candidate x i).out = acute j (width x - j - 1)) ↔ _
  rw [primary x i h]
  constructor
  · rintro ⟨_,e⟩
    exact Classical.byContradiction fun ne => B132.different_sites ne e
  · rintro rfl
    exact ⟨h,rfl⟩

/-! ## The initial accent

Check obligatory readings at their own site before trying a noninitial
alternative. Checking only at the proposed noninitial site would miss a
mandatory competitor. The width of a named participle is measured on the
base even when there are several more vowels in the inflected word.
-/

def obligatory (q : Ask) :=
  allWord q || paths q || withUse "kzaya" .dwelling q || withUse "jaya" .instrument q ||
  standard q || namedParticiple q || exceptions q || withUse "ASita" .agent q || mantra q

def Obligatory (x : Input) :=
  (x.key = "sarva" ∧ x.akac = false) ∨
  ((x.key = "paTin" ∨ x.key = "maTin") ∧ Strong x ∧ x.ending ≠ none) ∨
  (x.base = "kzaya" ∧ x.meaning = .dwelling) ∨
  (x.base = "jaya" ∧ x.meaning = .instrument) ∨
  (x.name = true ∧ x.meaning = .comparisonStandard) ∨
  (x.name = true ∧ (x.affix = .kta ∨ x.affix = .ktavatu) ∧
    ∃ v w, B131.nuclei x.base = [v,w] ∧ v ≠ 'A') ∨
  (x.base = "Suzka" ∨ x.base = "Dfzwa") ∨
  (x.base = "ASita" ∧ x.meaning = .agent) ∨
  ((x.base = "juzwa" ∨ x.base = "arpita") ∧ x.register = .mantra)

theorem obligatory_iff (x : Input) (i : Nat) (h : i < width x) :
    obligatory (candidate x i) = true ↔ Obligatory x ∧ i = 0 := by
  have live : (analysis x).elided = false ↔ x.ending ≠ none := by
    unfold analysis; cases x.ending <;> simp
  have label : (analysis x).nistha = true ↔ x.affix = .kta ∨ x.affix = .ktavatu :=
    PronounScope.exactNistha.iff_spec _
  simp only [obligatory,Bool.or_eq_true,exactSarva.iff_spec,exactPaths.iff_spec,
    exactDwelling.iff_spec,exactInstrument.iff_spec,exactStandard.iff_spec,
    exactNamed.iff_spec,exactDryBold.iff_spec,exactEater.iff_spec,exactMantra.iff_spec,
    AllWord,Paths,Dwelling,Instrument,Standard,NamedParticiple,Exceptions,Eater,Mantra,
    Initial,peak_iff x i _ h,show (candidate x i).f = analysis x from rfl,
    slot_valid,strong_iff,live,label,true_and,and_assoc,Obligatory,or_and_right,or_assoc]
  rfl

def optionalSite (x : Input) (i : Nat) :=
  let q := candidate x i
  emptyParticiple q || vedicOptions q

def AtStemEnd (x : Input) (i : Nat) := nuclei x.base ≠ 0 ∧ i = nuclei x.base - 1

def Alternative (x : Input) (i : Nat) :=
  (x.base = "rikta" ∧ (i = 0 ∨ (x.name = false ∧ AtStemEnd x i))) ∨
  ((x.base = "juzwa" ∨ x.base = "arpita") ∧
    (x.register = .mantra ∨ x.register = .otherVedic) ∧ (i = 0 ∨ AtStemEnd x i))

theorem optional_iff (x : Input) (i : Nat) (h : i < width x) :
    optionalSite x i = true ↔ Alternative x i := by
  simp only [optionalSite,Bool.or_eq_true,exactEmpty.iff_spec,exactVedic.iff_spec,
    EmptyParticiple,VedicOptions,Initial,BeforeSuffix,peak_iff x i _ h]
  rfl

def lexical (x : Input) (i : Nat) :=
  if obligatory (candidate x 0) then i == 0 else optionalSite x i

/-- A mantra can contribute an initial reading, but only other Vedic
usage can support a stem-final reading of juṣṭa or arpita. -/
def LexicalSite (x : Input) (i : Nat) :=
  (i = 0 ∧ (Obligatory x ∨ x.base = "rikta" ∨
    ((x.base = "juzwa" ∨ x.base = "arpita") ∧ x.register = .otherVedic))) ∨
  (AtStemEnd x i ∧ ¬ Obligatory x ∧
    ((x.base = "rikta" ∧ x.name = false) ∨
      ((x.base = "juzwa" ∨ x.base = "arpita") ∧ x.register = .otherVedic)))

theorem lexical_iff (x : Input) (i : Nat) (h : i < width x) :
    lexical x i = true ↔ LexicalSite x i := by
  by_cases b : Obligatory x
  · simp [lexical,obligatory_iff x 0 (by omega),LexicalSite,b]
  have noMantra : (x.base = "juzwa" ∨ x.base = "arpita") → x.register ≠ .mantra :=
    fun pair r => b (by simp [Obligatory,pair,r])
  simp only [lexical,obligatory_iff x 0 (by omega),b,false_and,if_false,optional_iff x i h,
    LexicalSite,Alternative,not_false_eq_true,false_or,true_and]
  constructor
  · rintro (⟨e,rfl|⟨n,a⟩⟩|⟨e,r,k⟩)
    · exact .inl ⟨rfl,.inl e⟩
    · exact .inr ⟨a,.inl ⟨e,n⟩⟩
    · have v := r.resolve_left (noMantra e)
      exact k.elim (fun z => .inl ⟨z,.inr ⟨e,v⟩⟩) (fun a => .inr ⟨a,.inr ⟨e,v⟩⟩)
  · rintro (⟨z,e|⟨e,v⟩⟩|⟨a,⟨e,n⟩|⟨e,v⟩⟩)
    · exact .inl ⟨e,.inl z⟩
    · exact .inr ⟨e,.inr v,.inl z⟩
    · exact .inl ⟨e,.inr ⟨n,a⟩⟩
    · exact .inr ⟨e,.inr v,.inr a⟩

/-! ## Case and numeral accents

The slot, not the audible -as, distinguishes jas and śas. Only the
actual ending can supply a vowel for a proposed ending accent.
-/

def AtEnding (x : Input) (i : Nat) :=
  nuclei (x.ending.getD "") ≠ 0 ∧ i = width x - 1

def caseOffer (q : Ask) := threeJas q || fourShas q || oneVowel q

def CaseSite (x : Input) (i : Nat) :=
  (x.key = "tisf" ∧ x.slot = ⟨.nominative,.plural⟩ ∧ AtEnding x i) ∨
  (x.key = "catur" ∧ x.slot = ⟨.accusative,.plural⟩ ∧ AtStemEnd x i) ∨
  ((x.slot.caseName ≠ .nominative ∧ x.slot.caseName ≠ .accusative) ∧
    (∃ v, B131.nuclei x.comparison = [v]) ∧ AtEnding x i)

theorem case_iff (x : Input) (i : Nat) (h : i < width x) :
    caseOffer (candidate x i) = true ↔ CaseSite x i := by
  have j : (analysis x).suffix = .jas ↔ x.slot = ⟨.nominative,.plural⟩ := by
    change endingId x.slot = .jas ↔ _
    generalize x.slot = s
    rcases s with ⟨c,n⟩
    cases c <;> cases n <;> decide
  have s : (analysis x).suffix = .shas ↔ x.slot = ⟨.accusative,.plural⟩ := by
    change endingId x.slot = .shas ↔ _
    generalize x.slot = t
    rcases t with ⟨c,n⟩
    cases c <;> cases n <;> decide
  have o : Oblique (analysis x).caseNo ↔
      x.slot.caseName ≠ .nominative ∧ x.slot.caseName ≠ .accusative := by
    change Oblique (row x.slot.caseName) ↔ _
    cases x.slot.caseName <;> simp [row,Oblique]
  simp only [caseOffer,Bool.or_eq_true,exactTisr.iff_spec,exactCatur.iff_spec,
    exactOblique.iff_spec,ThreeJas,FourShas,OneVowel,EndingHigh,Ult,BeforeSuffix,
    peak_iff x i _ h,show (candidate x i).f = analysis x from rfl,j,s,o,or_assoc]
  rfl

def Eight (x : Input) :=
  x.key = "azwan" ∧ ∃ pre, x.base.toList = pre ++ ['A']

def Onset (x : Input) (set : String) :=
  ∃ c rest, (x.ending.getD "").toList = c :: rest ∧ c ∈ set.toList

def Shift (x : Input) :=
  Counted x ∧ Onset x "JBGQDjbgqdKPCWTcwtkpSzsh" ∧ 3 ≤ width x

def NumberSite (x : Input) (i : Nat) :=
  (Eight x ∧ ¬ Strong x ∧ AtEnding x i) ∨
  (¬ Eight x ∧ Shift x ∧ (i = width x - 2 ∨ (x.register = .ordinary ∧ i = width x - 1))) ∨
  (¬ Eight x ∧ ¬ Shift x ∧ Counted x ∧
    Onset x "JBGQDjbgqdKPCWTcwtkpSzshyvrlYmNRn" ∧ AtEnding x i)

theorem shift_iff (x : Input) : LongNumber (analysis x) ↔ Shift x := by
  simp only [LongNumber,slot_valid,true_and,counted_iff]
  rfl

theorem number_iff (x : Input) (i : Nat) (h : i < width x) :
    numberPriority (candidate x i) = true ↔ NumberSite x i := by
  have eight : LongEight (analysis x) ↔ Eight x := Iff.rfl
  have weak : (analysis x).strong = false ↔ ¬ Strong x := by
    rw [← strong_iff,Bool.not_eq_true]
  have proj : (candidate x i).f = analysis x := rfl
  have len : size (analysis x) = width x := rfl
  have reg : (analysis x).register = x.register := rfl
  by_cases a : Eight x
  · simp only [numberPriority,proj,eight_iff,eight,a,if_true,exactEight.iff_spec,
      Eighth,slot_valid,weak,EndingHigh,Ult,peak_iff x i _ h,len,NumberSite,
      not_true_eq_false,false_and,true_and,or_false]
    rfl
  by_cases b : Shift x
  · by_cases r : x.register = .ordinary <;>
      simp only [numberPriority,proj,eight_iff,eight,a,if_false,longNumber_iff,
        shift_iff,b,if_true,reg,beq_iff_eq,r,exactSpeech.iff_spec,exactPenult.iff_spec,
        OrdinaryNumber,Penult,Ult,peak_iff x i _ h,len,NumberSite,not_false_eq_true,
        not_true_eq_false,false_and,true_and,false_or,or_false]
  · simp only [numberPriority,proj,eight_iff,eight,a,if_false,longNumber_iff,
      shift_iff,b,exactNumbers.iff_spec,AfterNumber,slot_valid,counted_iff,
      EndingHigh,Ult,peak_iff x i _ h,len,NumberSite,not_false_eq_true,
      false_and,true_and,false_or]
    rfl

/-- Enumerate positions only once, even when several grants agree. -/
def positions (x : Input) :=
  (List.range (word (analysis x)).length).filter fun i =>
    let q := candidate x i
    lexical x i || caseOffer q || numberPriority q

def Site (x : Input) (i : Nat) :=
  i < width x ∧ (LexicalSite x i ∨ CaseSite x i ∨ NumberSite x i)

-- connects: Panini.Certified.PronounScope | Panini.Certified.AccentBases | positions_iff | Original numeral sounds, the marked affix and the case slot control the actual independent accent choices.
theorem positions_iff (x : Input) (i : Nat) : i ∈ positions x ↔ Site x i := by
  simp only [positions,List.mem_filter,List.mem_range,size_iff,
    show size (analysis x) = width x from rfl,Site]
  apply and_congr_right
  intro h
  simp only [Bool.or_eq_true,lexical_iff x i h,case_iff x i h,number_iff x i h,or_assoc]

/-! ## Dependent svarita

The only eligible low in a single-acute contour is immediately after
the high. Inspect the next vowel of the same contour before looking
outside the word. The pitch tests only inspect tones, so a short a
represents every nucleus for these queries. Try both the change and
the specific retention licensed by the prohibition.
-/

def note (t : B200.Accent) : B200.Nucleus := ⟨.a,.short,t,false⟩

def sound : Tone → B200.Accent
  | .low => .anudatta | .udatta => .udatta | .svarita => .svarita

def query (x : Input) (rest : Pattern) (proposal : B200.Accent) : Consonants.Pitch :=
  let next := (rest.head?.map sound).or x.next
  ⟨[note .udatta],note .anudatta,(next.map note).toList,x.school,note proposal⟩

def continuations (x : Input) : Pattern → List Pattern
  | [] => [[]]
  | .low :: rest =>
    (if Consonants.pitchRun (query x rest .svarita) then [.svarita :: rest] else []) ++
    (if Consonants.shieldRun (query x rest .anudatta) then [.low :: rest] else [])
  | _ => []

def realize (x : Input) (p : Pattern) : List Pattern :=
  let n := p.idxOf .udatta + 1
  (continuations x (p.drop n)).map fun r => p.take n ++ r

def run (x : Input) : List Pattern :=
  (positions x).flatMap fun i => realize x (candidate x i).out

/-- A shield is possible only with a *single* remaining low. -/
def Protected (x : Input) (n : Nat) :=
  n = 1 ∧ x.school = .common ∧ (x.next = some .udatta ∨ x.next = some .svarita)

instance (x : Input) (n : Nat) : Decidable (Protected x n) := by
  unfold Protected
  infer_instance

def following (x : Input) : Nat → Pattern
  | 0 => []
  | n+1 => (if Protected x (n+1) then .low else .svarita) :: lows n

def contour (x : Input) (i : Nat) : Pattern :=
  lows i ++ .udatta :: following x (width x - i - 1)

private theorem eligible (x : Input) (p : Pattern) (a : B200.Accent) :
    Consonants.Eligible (query x p a) :=
  ⟨⟨_,[],rfl,rfl⟩,rfl⟩

private theorem shield_iff (x : Input) (n : Nat) (a : B200.Accent) :
    Consonants.Shield (query x (lows n) a) ↔ Protected x (n+1) := by
  cases n with
  | zero =>
    cases e : x.next with
    | none => simp [Consonants.Shield,Consonants.NextIs,query,lows,e,Protected]
    | some t => simp [Consonants.Shield,Consonants.NextIs,query,lows,e,Protected,note]
  | succ n =>
    simp [Consonants.Shield,Consonants.NextIs,query,lows,List.replicate_succ,
      sound,Protected,note]

theorem continuation_unique (x : Input) (n : Nat) :
    continuations x (lows n) = [following x n] := by
  cases n with
  | zero => rfl
  | succ n =>
    change continuations x (.low :: lows n) = _
    have changeTone : Consonants.pitchRun (query x (lows n) .svarita) = true ↔
        ¬ Protected x (n+1) := by
      rw [Consonants.exactPitch.iff_spec,Consonants.PitchSpec,shield_iff]
      exact (and_iff_right (eligible ..)).trans (and_iff_left rfl)
    have keepTone : Consonants.shieldRun (query x (lows n) .anudatta) = true ↔
        Protected x (n+1) := by
      rw [Consonants.exactPitchVeto.iff_spec,Consonants.ShieldSpec,shield_iff]
      exact (and_iff_right (eligible ..)).trans (and_iff_left rfl)
    by_cases p : Protected x (n+1) <;>
      simp [continuations,following,changeTone,keepTone,p]

theorem realize_acute (x : Input) (i n : Nat) :
    realize x (acute i n) = [lows i ++ .udatta :: following x n] := by
  have len : (lows i ++ [Tone.udatta]).length = i + 1 := by simp [lows]
  have split : acute i n = (lows i ++ [.udatta]) ++ lows n := by simp [acute]
  unfold realize
  rw [(B132.one_peak i n).2.1]
  simp only [split,← len,List.drop_left,List.take_left,continuation_unique,
    List.map_cons,List.map_nil]
  simp

-- connects: Panini.Certified.AccentBases | Panini.Certified.Consonants | run_eq | Every licensed primary accent has one continuation, including when its last low is shielded across the word boundary.
theorem run_eq (x : Input) : run x = (positions x).map (contour x) := by
  have step : ∀ i ∈ positions x,
      realize x (candidate x i).out = [contour x i] := by
    intro i hi
    rw [primary x i ((positions_iff x i).mp hi).1,realize_acute]
    rfl
  unfold run
  generalize positions x = indices at *
  induction indices with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,step i (by simp),ih (fun j hj => step j (by simp [hj]))]
    rfl

theorem recover (x : Input) (i : Nat) : (contour x i).idxOf .udatta = i := by
  simp [contour,lows,List.idxOf_append,List.mem_replicate]

-- connects: Panini.Certified.PronounScope | Panini.Certified.Consonants | run_iff | Read the unique proposed accent position from the realized contour and check its licensing and the school-sensitive dependent tone.
theorem run_iff (x : Input) (p : Pattern) :
    p ∈ run x ↔ Site x (p.idxOf .udatta) ∧ p = contour x (p.idxOf .udatta) := by
  rw [run_eq,List.mem_map]
  constructor
  · rintro ⟨i,h,rfl⟩
    rw [recover]
    exact ⟨(positions_iff x i).mp h,rfl⟩
  · rintro ⟨h,e⟩
    exact ⟨_,(positions_iff x _).mpr h,e.symm⟩

theorem no_duplicates (x : Input) : (run x).Nodup := by
  rw [run_eq]
  apply List.Pairwise.map (R := (· ≠ ·))
  · intro i j ne e
    apply ne
    exact (recover x i).symm.trans ((congrArg (fun p : Pattern => p.idxOf .udatta) e).trans
      (recover x j))
  · exact List.Pairwise.filter _ List.nodup_range

theorem progress (x : Input) : run x ≠ [] ↔ ∃ i, Site x i := by
  simp only [← positions_iff,run_eq,List.map_eq_nil_iff]
  cases positions x <;> simp

/-- With at least two lows, even a following word beginning with a
high cannot suppress the fall. With exactly one, the school and the
next word matter. An ultimate accent has no following seat here. -/
theorem audible_iff (x : Input) (p : Pattern) (h : p ∈ run x) :
    Tone.svarita ∈ p ↔
      p.idxOf .udatta + 2 < width x ∨
      (p.idxOf .udatta + 2 = width x ∧
        ¬ (x.school = .common ∧ (x.next = some .udatta ∨ x.next = some .svarita))) := by
  rw [run_eq,List.mem_map] at h
  obtain ⟨i,_,rfl⟩ := h
  rw [recover]
  have fall : ∀ n, Tone.svarita ∈ following x n ↔ 0 < n ∧ ¬ Protected x n := by
    intro n
    cases n with
    | zero => simp [following]
    | succ n =>
      by_cases g : Protected x (n+1) <;>
        simp [following,g,lows,List.mem_replicate]
  simp only [contour,List.mem_append,List.mem_cons,fall,Protected,lows,List.mem_replicate]
  by_cases g : x.school = .common ∧ (x.next = some .udatta ∨ x.next = some .svarita)
  · simp [g,g.1,g.2]
    omega
  · simp only [g,and_false,not_false_eq_true,and_true]
    simp
    omega

/-! ## Checks on the readings illustrated in AccentBases and B132

Each inner list is a *realized* reading, so the low of an independent
two-seat initial pattern normally appears here as svarita.
-/

def direct (b : String) : Input :=
  {base := b, ending := some "s", slot := ⟨.nominative,.singular⟩}

def participle (b : String) : Input := {direct b with affix := .kta}

theorem names_and_senses :
    run {participle "datta" with name := true} = [[.udatta,.svarita]] ∧
    run {participle "trAta" with name := true} = [] ∧
    run {direct "datta" with name := true} = [] ∧
    run (direct "Suzka") = [[.udatta,.svarita]] ∧
    run {participle "ASita" with meaning := .agent} = [[.udatta,.svarita,.low]] ∧
    run {participle "ASita" with meaning := .object} = [] ∧
    run {direct "kzaya" with meaning := .dwelling} = [[.udatta,.svarita]] ∧
    run {direct "kzaya" with meaning := .act} = [] ∧
    run {direct "jaya" with meaning := .instrument} = [[.udatta,.svarita]] := by
  decide

theorem prior_obligation :
    run (participle "rikta") = [[.udatta,.svarita],[.low,.udatta]] ∧
    run {participle "rikta" with name := true} = [[.udatta,.svarita]] ∧
    run (participle "arpita") = [] ∧
    run {participle "arpita" with register := .otherVedic} =
      [[.udatta,.svarita,.low],[.low,.low,.udatta]] ∧
    run {participle "arpita" with register := .mantra} = [[.udatta,.svarita,.low]] ∧
    run {participle "juzwa" with register := .otherVedic, name := true} =
      [[.udatta,.svarita]] := by
  decide

theorem retention :
    run {direct "sarva" with key := "sarva", ending := none} = [[.udatta,.svarita]] ∧
    run {direct "sarvaka" with key := "sarva", akac := true} = [] ∧
    run {direct "panTA" with key := "paTin"} = [[.udatta,.svarita]] ∧
    run {direct "paTi" with key := "paTin", ending := none} = [] ∧
    run {direct "paTi" with
      key := "paTin", slot := ⟨.accusative,.plural⟩,
      ending := some "as"} = [] := by
  decide

def three : Input :=
  {base := "tisr", ending := some "as", gender := .feminine, key := "tisf",
   citation := "tri", slot := ⟨.nominative,.plural⟩}

def four : Input :=
  {base := "catur", ending := some "as", key := "catur",
   citation := "catur", slot := ⟨.accusative,.plural⟩}

theorem case_controls :
    run three = [[.low,.udatta]] ∧
    run {three with slot := ⟨.accusative,.plural⟩} = [] ∧
    run four = [[.low,.udatta,.svarita]] ∧
    run {four with slot := ⟨.nominative,.plural⟩} = [] ∧
    run {base := "vAc", ending := some "A", slot := ⟨.instrumental,.singular⟩,
         gender := .feminine, comparison := "vAk"} = [[.low,.udatta]] := by
  decide

def five : Input :=
  {base := "paYca", ending := some "Bis", slot := ⟨.instrumental,.plural⟩,
   key := "paYcan", source := some (.ordinaryNumeral .p [.a,.«ñ»,.c,.a,.n])}

def eightLong : Input :=
  {five with
    base := "azwA", key := "azwan",
    source := some (.ordinaryNumeral .a [.«ṣ»,.«ṭ»,.a,.n])}

theorem numeral_competition :
    run five = [[.low,.udatta,.svarita],[.low,.low,.udatta]] ∧
    run {five with register := .otherVedic} = [[.low,.udatta,.svarita]] ∧
    run {five with base := "paYcA", ending := some "nAm", slot := ⟨.genitive,.plural⟩} =
      [[.low,.low,.udatta]] ∧
    run eightLong = [[.low,.low,.udatta]] ∧
    run {eightLong with base := "azwa"} =
      [[.low,.udatta,.svarita],[.low,.low,.udatta]] ∧
    run {five with source := some (.other .p [.a,.«ñ»,.c,.a,.n])} = [] := by
  decide

theorem right_context :
    run {five with next := some .udatta} = [[.low,.udatta,.low],[.low,.low,.udatta]] ∧
    run {five with next := some .udatta, school := .galava} =
      [[.low,.udatta,.svarita],[.low,.low,.udatta]] ∧
    run {participle "arpita" with register := .mantra, next := some .udatta} =
      [[.udatta,.svarita,.low]] := by
  decide

end Panini.Whole.BaseToneSelection
