import Panini.Derivation.VedicInfinitives
import Panini.Certified.VerbScopes
import Panini.Whole.KinName

/-!
# Reading the inaudible marker of a Vedic infinitive

Kāśikā on 3.4.9, the ase / asen entry, gives *kratve dakṣāya jīvase*
and expressly distinguishes the accents. Nyāsa, s.v. jīvase, assigns
this example to both suffixes. Compare the taveṅ example *daśame māsi
sūtave* and the closing taven examples *kartave*, *hartave*. Nyāsa
s.v. sūtave explains the absence of guṇa by ṅ. The agreement checked
here is with these four segmental examples and the ambiguity in
VedicInfinitives.parse_iff. The cited text does not print two accented
versions of jīvase. The placements jīváse (ase) and jī́vase (asen),
kártave, hártave and sūtáve are predictions of the rules below.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.3.htm
  Kāśikā and Nyāsa on the first vowel of a polysyllabic suffix.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.197.htm
  Kāśikā under 6.1.197 explicitly makes initial accent for ñ-it and
  n-it an exception to affix accent. The sūtra header uses 6.1.191.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.158.htm
  Kāśikā on the one surviving independent accent.

The input identifies a simple root in its cited sense, intended denotation,
register and the entire unaccented IAST word. We restrict to these four
pairings in the 3.4.9 sample. This excludes the separate governed and
temporal formations of LinkedTime, the double accent of tavai, other
suffixes in the inventory, homonyms and arbitrary root-suffix products.
The analysis ends before dependent svarita, sentence accent or recitation.
The internal split uses SLP1. Only the markers needed here are transcribed.
The velar N that already blocks grade does not count as dental n.
-/

namespace Panini.Whole.VedaWitness

open Batch Certified Derivation
open VedicInfinitives (Affix Base grade iast)
open B132 (Pattern nuclei acute)
open KinName (Segments)

inductive Root where
  | live | make | carry | deliver
  deriving DecidableEq

def Root.entry : Root → Base
  | .live => .jiv
  | .make => .kr
  | .carry => .hr
  | .deliver => .su

def Root.slp : Root → String
  | .live => "jIv"
  | .make => "kf"
  | .carry => "hf"
  | .deliver => "sU"

def Root.attested : Root → String
  | .live => "jīvase"
  | .make => "kartave"
  | .carry => "hartave"
  | .deliver => "sūtave"

structure Request where
  root : Root
  word : String
  register : B058.Register := .vedic
  sense : Absolutives.Denoted := .action

def Domain (q : Request) :=
  q.register = .vedic ∧ q.sense = .action ∧ q.word = q.root.attested

def Pairing (r : Root) (a : Affix) : Prop :=
  match r with
  | .live => a = .ase ∨ a = .asen
  | .make | .carry => a = .taven
  | .deliver => a = .taveng

def terminal (p : B008.Phone) : Option Char :=
  if p = VedicInfinitives.n then some 'n'
  else if p = VedicInfinitives.ng then some 'N'
  else none

def splitWord (r : Root) (a : Affix) : Segments :=
  ⟨String.mk (grade a r.slp),String.mk a.code,a.marks.filterMap terminal⟩

/-- Recover the IAST citation from the audible part and the lost phones.
The same phones go to the accent stage, independently of the root. -/
def ending (a : Affix) : VerbScopes.Ending :=
  let lost := (a.marks.filterMap terminal).map fun c => if c = 'N' then 'ṅ' else c
  ⟨a.text ++ String.mk lost,a.text⟩

def trial (q : Request) (a : Affix) : VerbScopes.Infinitive :=
  let k := iast q.root.slp.toList
  ⟨if q.register = .vedic then .vedic else .common,q.sense,[],k,[.root k,.suffix (ending a)]⟩

def raw (q : Request) :=
  VedicInfinitives.parse q.register .tum q.root.entry q.word

def admissible (q : Request) := (raw q).filter fun a => VerbScopes.infinitive (trial q a)

theorem source_iff (q : Request) (a : Affix) :
    a ∈ raw q ↔ q.register = .vedic ∧ q.word = q.root.attested ∧ Pairing q.root a := by
  rw [raw,VedicInfinitives.parse_iff]
  cases q.root <;>
    simp [VedicInfinitives.expected,Root.entry,Root.attested,Pairing,and_or_left,
      and_comm]

private theorem inventory {r : Root} {a : Affix} (h : Pairing r a) :
    VerbScopes.Infinitival (ending a) := by
  rw [← VerbScopes.inventory_iff]
  cases r <;> simp only [Pairing] at h
  · rcases h with rfl | rfl <;> decide +kernel
  all_goals subst a; decide +kernel

-- connects: Panini.Derivation.VedicInfinitives | Panini.Certified.VerbScopes | licensed_iff | Both marked citations reconstructed from the one spelling have to pass the bhāva test.
theorem licensed_iff (q : Request) (a : Affix) :
    a ∈ admissible q ↔ Domain q ∧ Pairing q.root a := by
  rw [admissible,List.mem_filter,source_iff,VerbScopes.exactInfinitive.iff_spec]
  constructor
  · rintro ⟨⟨v,w,h⟩,_,d,_⟩
    exact ⟨⟨v,d,w⟩,h⟩
  · rintro ⟨⟨v,d,w⟩,h⟩
    exact ⟨⟨v,w,h⟩,by simp [trial,v],d,ending a,inventory h,rfl⟩

def prepare (q : Request) := (admissible q).map fun a => (a,splitWord q.root a)

def Origin (q : Request) (a : Affix) (s : Segments) :=
  Domain q ∧ Pairing q.root a ∧ s = splitWord q.root a

theorem prepare_iff (q : Request) (a : Affix) (s : Segments) :
    (a,s) ∈ prepare q ↔ Origin q a s := by
  simp only [prepare,List.mem_map,licensed_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨b,⟨d,k⟩,rfl,rfl⟩
    exact ⟨d,k,rfl⟩
  · rintro ⟨d,k,rfl⟩
    exact ⟨a,⟨d,k⟩,rfl,rfl⟩

def analysis : Pass Request Affix Segments where
  accepts := Domain
  allows := Origin
  run := prepare
  checked := prepare_iff
  progress := by
    intro q
    constructor
    · intro d
      have ex : ∃ a, Pairing q.root a := by
        cases q.root
        · exact ⟨.ase,.inl rfl⟩
        · exact ⟨.taven,rfl⟩
        · exact ⟨.taven,rfl⟩
        · exact ⟨.taveng,rfl⟩
      obtain ⟨a,p⟩ := ex
      exact ⟨a,_,d,p,rfl⟩
    · rintro ⟨_,_,d,_⟩
      exact d

/-! The following pass also works on longer bases. The only eligible
affix residues here are ase and tave. Both have two vowels. We use the
actual first-vowel scan of 3.1.3 even when a consonant starts the suffix. -/

def Ready (s : Segments) :=
  0 < nuclei s.base ∧ (s.ending = "ase" ∨ s.ending = "tave") ∧
    s.marks ∈ [[],['n'],['N']]

def ready (s : Segments) :=
  decide (0 < nuclei s.base) && (s.ending == "ase" || s.ending == "tave") &&
    [[],['n'],['N']].contains s.marks

theorem ready_iff (s : Segments) : ready s = true ↔ Ready s := by
  simp [Ready,ready,and_assoc]

def tier (s : Segments) : AccentBases.Form :=
  { base := s.base, ending := s.ending, markers := s.marks, register := .otherVedic }

def inherited (s : Segments) :=
  B132.lows (nuclei s.base) ++
    (B032.markFirst .udatta (KinName.suffixInput s).sounds).filterMap KinName.readMark

def initial (s : Segments) :=
  (B130.place .acute 0 (AccentBases.word (tier s))).map AccentBases.readTone

inductive Site where
  | suffix | whole
  deriving DecidableEq

def choose (s : Segments) : Site × Pattern :=
  if AccentBases.nasal ⟨tier s,initial s⟩ then (.whole,initial s)
  else (.suffix,inherited s)

def Placement (s : Segments) (g : Site) (p : Pattern) :=
  (g = .whole ∧ AccentBases.Nasal ⟨tier s,p⟩) ∨
  (g = .suffix ∧ 'n' ∉ s.marks ∧ KinName.Unchanged s p)

private theorem width (s : Segments) (h : Ready s) :
    AccentBases.size (tier s) = nuclei s.base + 2 := by
  change nuclei s.base + nuclei s.ending = _
  rcases h.2.1 with e|e <;> rw [e] <;> rfl

theorem initial_eq (s : Segments) (h : Ready s) :
    initial s = acute 0 (nuclei s.base + 1) := by
  have w := (AccentBases.size_iff (tier s)).trans (width s h)
  rw [initial,AccentBases.acutePattern _ _ (by omega),w]
  rfl

theorem inherited_eq (s : Segments) (h : Ready s) :
    inherited s = acute (nuclei s.base) 1 := by
  unfold inherited KinName.suffixInput
  rcases h.2.1 with e|e <;> rw [e] <;> rfl

private theorem nasal_iff (s : Segments) (h : Ready s) (p : Pattern) :
    AccentBases.Nasal ⟨tier s,p⟩ ↔ 'n' ∈ s.marks ∧ p = initial s := by
  have ny : 'Y' ∉ s.marks := by
    have k := h.2.2
    simp only [List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with k|k|k <;> rw [k] <;> decide
  simp [AccentBases.Nasal,AccentBases.Initial,AccentBases.Peak,width s h,initial_eq s h,
    show (tier s).elided = false from rfl,show (tier s).markers = s.marks from rfl,ny]

-- connects: Panini.Certified.RootFormation | Panini.Certified.AccentBases | priority | The ordinary first vowel of the suffix loses to the initial word accent precisely on the dental n branch.
theorem priority (s : Segments) (h : Ready s) (g : Site) (p : Pattern) :
    (g,p) = choose s ↔ Placement s g p := by
  have ordinary : KinName.Unchanged s p ↔ p = inherited s := by
    simp [KinName.Unchanged,← RootFormation.exactAcute.iff_spec,RootFormation.run_iff,
      RootFormation.marked,inherited]
  by_cases k : 'n' ∈ s.marks <;>
    simp [choose,Placement,AccentBases.exactNasals.iff_spec,nasal_iff s h,ordinary,k]

def accent : Pass Segments Site Pattern where
  accepts := Ready
  allows s g p := Ready s ∧ Placement s g p
  run s := if ready s then [choose s] else []
  checked := by
    intro s g p
    by_cases h : Ready s
    · simp [ready_iff,h,priority s h]
    · simp [ready_iff,h]
  progress := by
    intro s
    constructor
    · intro h
      exact ⟨(choose s).1,(choose s).2,h,(priority s h _ _).mp rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

def Dental (a : Affix) := a = .asen ∨ a = .taven

/-- The grade calculation and the marker analysis in the earlier module
must reproduce the whole word at this boundary. The width and dental
test are derived properties of the handoff. -/
theorem transfer {q : Request} {a : Affix} {s : Segments} (h : Origin q a s) :
    iast s.base.toList ++ s.ending = q.word ∧ Ready s ∧ nuclei s.base = 1 ∧
      ('n' ∈ s.marks ↔ Dental a) := by
  obtain ⟨⟨_,_,w⟩,p,rfl⟩ := h
  rw [w,← ready_iff]
  unfold Dental
  revert p
  generalize q.root = r
  intro p
  cases r <;> simp only [Pairing] at p
  · rcases p with rfl | rfl <;> decide +kernel
  all_goals subst a; decide +kernel

theorem feeds : analysis.Feeds accent := by
  intro q a s h
  exact (transfer (q := q) (a := a) (s := s) h).2.1

abbrev Trace := Affix × Segments × Site
def grammar : Pass Request Trace Pattern := analysis.chain accent feeds

-- connects: Panini.Derivation.VedicInfinitives | Panini.Certified.AccentBases | sound_complete | The actual grade and retained markers of a parsed citation reach independent accent competition on that very word.
theorem sound_complete (q : Request) (a : Affix) (s : Segments) (g : Site) (p : Pattern) :
    ((a,s,g),p) ∈ grammar.run q ↔ Origin q a s ∧ Placement s g p := by
  rw [grammar,Pass.checked]
  change Origin q a s ∧ Ready s ∧ Placement s g p ↔ _
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(transfer h.1).2.1,h.2⟩⟩

theorem progress (q : Request) : grammar.run q ≠ [] ↔ Domain q :=
  (grammar.productive q).symm

theorem continues {q : Request} {a : Affix} (h : a ∈ admissible q) :
    ∃ g p, ((a,splitWord q.root a,g),p) ∈ grammar.run q := by
  exact analysis.continues accent feeds (i := q) (t := a) (m := splitWord q.root a)
    ((prepare_iff ..).mpr ⟨((licensed_iff ..).mp h).1,((licensed_iff ..).mp h).2,rfl⟩)

/-! ## Inversion by observed pitch

The observation must match the entire tier. In particular jīvasé is a
near miss even though the spelling and the number of peaks are right. -/

def decode (q : Request) (p : Pattern) : List Affix :=
  ((grammar.run q).filter fun z => z.2 == p).map fun z => z.1.1

def Place (a : Affix) (p : Pattern) :=
  (Dental a ∧ p = acute 0 2) ∨ (¬ Dental a ∧ p = acute 1 1)

private theorem placement_iff {q : Request} {a : Affix} {s : Segments}
    (h : Origin q a s) (p : Pattern) : (∃ g, Placement s g p) ↔ Place a p := by
  obtain ⟨_,r,w,m⟩ := transfer h
  have flag : AccentBases.nasal ⟨tier s,initial s⟩ = true ↔ Dental a := by
    rw [AccentBases.exactNasals.iff_spec,nasal_iff s r,m,and_iff_left rfl]
  simp only [← priority s r,choose]
  by_cases d : Dental a
  · rw [if_pos (flag.mpr d)]
    simp [Place,d,initial_eq s r,w]
  · rw [if_neg (mt flag.mp d)]
    simp [Place,d,inherited_eq s r,w]

-- connects: Panini.Certified.VerbScopes | Panini.Certified.AccentBases | decode_iff | An unaccented reading in bhāva survives a complete accent observation exactly at its independently predicted site.
theorem decode_iff (q : Request) (p : Pattern) (a : Affix) :
    a ∈ decode q p ↔ Domain q ∧ Pairing q.root a ∧ Place a p := by
  simp only [decode,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨b,s,g⟩,u⟩,⟨h,rfl⟩,rfl⟩
    obtain ⟨o,v⟩ := (sound_complete ..).mp h
    exact ⟨o.1,o.2.1,(placement_iff o _).mp ⟨g,v⟩⟩
  · rintro ⟨d,k,v⟩
    have o : Origin q a (splitWord q.root a) := ⟨d,k,rfl⟩
    obtain ⟨g,h⟩ := (placement_iff o p).mpr v
    exact ⟨((a,_,g),p),⟨(sound_complete ..).mpr ⟨o,h⟩,rfl⟩,rfl⟩

theorem outputs_iff (q : Request) (p : Pattern) :
    p ∈ grammar.outputs q ↔ Domain q ∧ ∃ a, Pairing q.root a ∧ Place a p := by
  have eq : p ∈ grammar.outputs q ↔ ∃ a, a ∈ decode q p := by
    simp [Pass.outputs,decode]
  rw [eq]
  simp [decode_iff]

theorem unique {q : Request} {p : Pattern} {a b : Affix}
    (ha : a ∈ decode q p) (hb : b ∈ decode q p) : a = b := by
  obtain ⟨_,ka,pa⟩ := (decode_iff ..).mp ha
  obtain ⟨_,kb,pb⟩ := (decode_iff ..).mp hb
  have agree : Dental a ↔ Dental b := by
    have diff : acute 0 2 ≠ acute 1 1 := B132.different_sites (by decide)
    rcases pa with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases pb with ⟨k,e⟩|⟨k,e⟩
    · exact iff_of_true h k
    · exact (diff e).elim
    · exact (diff e.symm).elim
    · exact iff_of_false h k
  cases e : q.root <;> simp only [e,Pairing] at ka kb
  · rcases ka with rfl|rfl <;> rcases kb with rfl|rfl <;> simp [Dental] at agree ⊢
  all_goals exact ka.trans kb.symm

/-- No recursion beyond structural traversals of the source list, phone
tier, observed spelling and accents. The accent pass is single valued. -/
theorem bounded (q : Request) : (grammar.run q).length ≤ 2 := by
  have lim : (raw q).length ≤ 2 := by
    rw [raw,VedicInfinitives.parse,List.length_map]
    refine Nat.le_trans (List.length_filter_le ..) ?_
    rw [VedicInfinitives.general_eq]
    split
    · cases q.root <;> decide
    · decide
  have mid : (prepare q).length ≤ 2 := by
    rw [prepare,List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) lim
  have single (xs : List (Affix × Segments)) :
      (xs.flatMap fun z => (accent.run z.2).map fun b =>
        ((z.1,z.2,b.1),b.2)).length ≤ xs.length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons z zs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
      have one : (accent.run z.2).length ≤ 1 := by
        cases h : ready z.2 <;> simp [accent,h]
      omega
  exact Nat.le_trans (single (prepare q)) mid

theorem examples :
    admissible {root := .live,word := "jīvase"} = [.ase,.asen] ∧
    decode {root := .live,word := "jīvase"} [.low,.udatta,.low] = [.ase] ∧
    decode {root := .live,word := "jīvase"} [.udatta,.low,.low] = [.asen] ∧
    decode {root := .make,word := "kartave"} [.udatta,.low,.low] = [.taven] ∧
    decode {root := .carry,word := "hartave"} [.udatta,.low,.low] = [.taven] ∧
    decode {root := .deliver,word := "sūtave"} [.low,.udatta,.low] = [.taveng] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    decode {root := .live,word := "jīvase"} [.low,.low,.udatta] = [] ∧
    decode {root := .live,word := "jīvase"} [.udatta,.udatta,.low] = [] ∧
    decode {root := .deliver,word := "sūtave"} [.udatta,.low,.low] = [] ∧
    admissible {root := .deliver,word := "sotave"} = [] ∧
    admissible {root := .live,word := "jīvase",sense := .agent} = [] ∧
    admissible {root := .live,word := "jīvase",register := .ordinary} = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.VedaWitness
