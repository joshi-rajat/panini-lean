import Panini.Certified.Coordination
import Panini.Certified.WordJoins
import Panini.Whole.Ordinal

/-!
# From two numeral occurrences to the complete ordinal stem

Use the additive dvandva analysis in the Nyāsa on 6.3.47. The given
order is unit then decade, with two distinct nominative suP occurrences
in the paraphrase. We check the joined option of 2.2.29. The requested
rank is checked against the compound, never assigned to its last member.
We assume ordinary internal suP loss, first-member pada status and the
genitive completion reading of the whole. The supplied ca analysis is
tested separately. The output has no external inflection or pitch.

Scope is dvi and aṣṭan with the consonant-initial decades in Ordinal.
The upper bound excludes śata on this additive route. No multiplication,
tri with subsequent s treatment, aśīti, bahuvrīhi, subtractive expression,
alternative tatpuruṣa analysis or derivation of member order. The word
before the remaining numeral changes includes the citation n of aṣṭan.
The spelling handed to Ordinal normalizes this *internal* edge only.
The suffix argument below works for every first-member spelling with a
digit, so it does not depend on seeing this n loss in the earlier rules.

Kāśikā and Nyāsa on the numeral analysis and prāk śatāt restriction,
the relaxation applying also to the two non-adjacent stems, and n-lopa
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.47.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm
The scope of ca and the numeral-first exception to obligatory tamaṭ
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.58.htm
The remaining suffix and final-stem assumptions are those of Whole.Ordinal.
-/

namespace Panini.Whole.NumberJoin

open Certified
open Batch.B023 (Ca)
open Ordinal (Member Text)

inductive UnitWord where
  | two | eight
  deriving DecidableEq, Repr

inductive Form where
  | long | plain
  deriving DecidableEq, Repr

structure Input where
  unit : UnitWord
  last : Member
  rank : Nat
  ca : Option Ca := some .samahara

def amount : UnitWord → Nat
  | .two => 2
  | .eight => 8

def JointReading (x : Input) :=
  x.ca = some .itaretara ∨ x.ca = some .samahara

def Domain (x : Input) :=
  JointReading x ∧ x.last ≠ .hundred ∧ x.rank = Ordinal.value x.last + amount x.unit

def Available (x : Input) (k : Form) :=
  k = .long ∨ 40 ≤ Ordinal.value x.last

/-- Independent spelling and number of the first part visible in the stem. -/
def heard : UnitWord → Form → Ordinal.Prior
  | .two, .long => ⟨'d',['v','ā'],1⟩
  | .two, .plain => ⟨'d',['v','i'],1⟩
  | .eight, .long => ⟨'a',['ṣ','ṭ','ā'],7⟩
  | .eight, .plain => ⟨'a',['ṣ','ṭ','a'],7⟩

def front (p : Ordinal.Prior) : Text := p.first :: p.rest

/-- Right spans in the shorter ordinal. The hundred case is outside Domain. -/
def shortSpan : Member → Text
  | .ten => ['d','a','ś','a']
  | .twenty => ['v','i','ṃ','ś','a']
  | .thirty => ['t','r','i','ṃ','ś','a']
  | .sixty => ['ṣ','a','ṣ','ṭ','a']
  | .seventy => ['s','a','p','t','a','t','a']
  | .hundred => []

def Surface (m : Member) (p : Ordinal.Prior) (s : Text) :=
  s = front p ++ shortSpan m ∨
    (20 ≤ Ordinal.value m ∧ s = front p ++ Ordinal.letters m ++ ['t','a','m','a'])

def Stem (x : Input) (s : Text) :=
  Domain x ∧ ∃ k, Available x k ∧ Surface x.last (heard x.unit k) s

/-! The first-member operations work on the very occurrences checked for
coordination. In particular the frame has the value of the right word. -/

def initial : UnitWord → Char
  | .two => 'd'
  | .eight => 'a'

def tail : UnitWord → Form → Text
  | .two, .long => ['v','ā']
  | .two, .plain => ['v','i']
  | .eight, .long => ['ṣ','ṭ','ā']
  | .eight, .plain => ['ṣ','ṭ','a','n']

def raw (u : UnitWord) (k : Form) := initial u :: tail u k

def first (x : Input) : Coordination.Word :=
  ⟨1,String.mk (raw x.unit .plain),some .nom⟩

def second (x : Input) : Coordination.Word :=
  ⟨2,String.mk (Ordinal.letters x.last),some .nom⟩

def joint (x : Input) : Coordination.Query Coordination.Coordination :=
  ⟨⟨[first x,second x],x.ca⟩,.join .dvandva [(first x).id,(second x).id]⟩

def site : Coordination.Plan → WordJoins.Site
  | .join .dvandva _ => .member .dvandva
  | _ => .outside

def frame (x : Input) : WordJoins.Frame :=
  {left := (first x).key, right := (second x).key,
   site := site (joint x).result, cardinal := some (Ordinal.value x.last)}

def proposal (x : Input) (k : Form) : WordJoins.Query :=
  ⟨frame x,String.mk (raw x.unit k)⟩

/-- The long form has a single source in the enumeration. From forty
the relaxation can add the unchanged proposal on the very same frame. -/
def grants (x : Input) : Form → Bool
  | .long => WordJoins.dualEight (proposal x .long)
  | .plain => WordJoins.higher (proposal x .plain)

private theorem joint_iff (x : Input) :
    Coordination.coordinate (joint x) = true ↔ JointReading x := by
  rw [Coordination.exactCoordination.iff_spec]
  simp [Coordination.coordinateSpec,Coordination.Many,Coordination.Choice,joint,
    first,second,JointReading]

private theorem number_iff (x : Input) (m : Nat) :
    WordJoins.Number (frame x) m ↔
    m ≤ Ordinal.value x.last ∧ x.last ≠ .hundred := by
  have a : String.mk (Ordinal.letters x.last) ≠ "aśīti" := by
    cases x.last <;> decide
  have b : Ordinal.value x.last < 100 ↔ x.last ≠ .hundred := by
    cases x.last <;> decide
  simp [WordJoins.Number,frame,joint,site,second,a,b]

private theorem grants_iff (x : Input) (k : Form) :
    grants x k = true ↔ x.last ≠ .hundred ∧ Available x k := by
  cases k with
  | long =>
    rw [grants,WordJoins.exactDouble.iff_spec,WordJoins.DualEight]
    have pair : WordJoins.Takes (proposal x .long) "dvi" "dvā" ∨
        WordJoins.Takes (proposal x .long) "aṣṭan" "aṣṭā" := by
      rcases x with ⟨u,_,_,_⟩
      cases u
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,rfl⟩
    have pos : 1 ≤ Ordinal.value x.last := by cases x.last <;> decide
    rw [and_iff_right pair]
    change WordJoins.Number (frame x) 1 ↔ _
    simp [number_iff,pos,Available]
  | plain =>
    rw [grants,WordJoins.exactForty.iff_spec,WordJoins.Higher]
    have pair : WordJoins.Allows (proposal x .plain) "dvi" "dvā" ∨
        WordJoins.Allows (proposal x .plain) "aṣṭan" "aṣṭā" ∨
        WordJoins.Allows (proposal x .plain) "tri" "trayas" := by
      rcases x with ⟨u,_,_,_⟩
      cases u
      · exact .inl ⟨rfl,.inr rfl⟩
      · exact .inr (.inl ⟨rfl,.inr rfl⟩)
    rw [and_iff_right pair]
    change WordJoins.Number (frame x) 40 ↔ _
    simp [number_iff,Available,and_comm]

/-! The four raw outputs are the entire alphabet of this conversion. -/
def phone : Char → Batch.B126.Phone
  | 'd' => .p .d
  | 'v' => .p .v
  | 'i' => .p .i
  | 'ā' => .aa
  | 'ṣ' => .p .«ṣ»
  | 'ṭ' => .p .«ṭ»
  | 'n' => .p .n
  | _ => .p .a

def edge (u : UnitWord) (k : Form) : WordEndings.Nominal :=
  let s := raw u k
  {front := s.dropLast.map phone, last := phone (s.getLast?.getD 'a'),
   furtherMember := true, out := (initial u :: (tail u k).dropLast).map phone}

def assemble (u : UnitWord) (k : Form) : Ordinal.Prior :=
  ⟨initial u,
   if WordEndings.dropN (edge u k) then (tail u k).dropLast else tail u k,
   if u = .two then 1 else 7⟩

theorem loss_iff (u : UnitWord) (k : Form) :
    WordEndings.dropN (edge u k) = true ↔ u = .eight ∧ k = .plain := by
  rw [WordEndings.exactDropN.iff_spec]
  unfold WordEndings.DropNSpec WordEndings.FinalN
  cases u <;> cases k <;> decide

theorem assembled (u : UnitWord) (k : Form) : assemble u k = heard u k := by
  cases u <;> cases k <;> simp [assemble,loss_iff,initial,tail,heard]

def context (m : Member) (p : Ordinal.Prior) : Ordinal.Input :=
  {word := ⟨m,some p⟩}

def prepare (x : Input) (k : Form) := context x.last (assemble x.unit k)

def fits (x : Input) (k : Form) :=
  Coordination.coordinate (joint x) && grants x k &&
    Ordinal.count (prepare x k).word == x.rank

theorem count_preserved (x : Input) (k : Form) (h : x.last ≠ .hundred) :
    Ordinal.count (prepare x k).word = Ordinal.value x.last + amount x.unit := by
  simp only [prepare,context,Ordinal.count,if_neg h,assembled]
  cases x.unit <;> cases k <;> rfl

-- connects: Panini.Certified.Coordination | Panini.Certified.WordJoins | fits_iff | The joined ca reading supplies the numeral frame and the right value bounds the alternatives for the requested sum.
theorem fits_iff (x : Input) (k : Form) :
    fits x k = true ↔ Domain x ∧ Available x k := by
  rw [fits,Bool.and_eq_true,Bool.and_eq_true,joint_iff,grants_iff,beq_iff_eq]
  by_cases h : x.last = .hundred
  · simp [h,Domain]
  · rw [count_preserved x k h]
    simp [Domain,h,and_assoc,and_left_comm,and_comm,eq_comm]

def variants (x : Input) := [Form.long,.plain].filter (fits x)

theorem variants_iff (x : Input) (k : Form) :
    k ∈ variants x ↔ Domain x ∧ Available x k := by
  cases k <;> simp [variants,fits_iff]

def members : Pass Input Form Ordinal.Input where
  accepts := Domain
  allows x k z := Domain x ∧ Available x k ∧ z = context x.last (heard x.unit k)
  run x := (variants x).map fun k => (k,prepare x k)
  checked := by
    intro x k z
    simp only [List.mem_map,Prod.mk.injEq,variants_iff,prepare,assembled]
    constructor
    · rintro ⟨_,⟨hx,hk⟩,rfl,rfl⟩
      exact ⟨hx,hk,rfl⟩
    · rintro ⟨hx,hk,rfl⟩
      exact ⟨k,⟨hx,hk⟩,rfl,rfl⟩
  progress := by
    intro x
    exact ⟨fun hx => ⟨.long,_,hx,.inl rfl,rfl⟩,fun ⟨_,_,hx,_,_⟩ => hx⟩

theorem feeds : members.Feeds Ordinal.machine := by
  rintro _ _ _ ⟨_,_,rfl⟩
  exact ⟨rfl,rfl⟩

def machine := members.chain Ordinal.machine feeds

/-! Factor the complete ordinal results into the first member and the
right span. The following proof is uniform in the supplied first text. -/

private def clip : Member → Ordinal.Edit
  | .ten | .thirty => .technicalTi
  | .twenty => .syllableTi
  | _ => .finalI

private theorem short_iff (m : Member) (p : Ordinal.Prior) (h : m ≠ .hundred)
    (s : Text) :
    (∃ e, Ordinal.Result ⟨⟨m,some p⟩,.bare⟩ e s) ↔ s = front p ++ shortSpan m := by
  let j : Ordinal.Joint := ⟨⟨m,some p⟩,.bare⟩
  have he : Ordinal.selectEdit j = some (clip m) := by
    apply (Ordinal.edit_iff _ _).mpr
    cases m <;> simp_all [j,clip,Ordinal.Site]
  change (∃ e, Ordinal.endings.allows j e s) ↔ _
  rw [← Pass.realizes]
  simp only [Pass.outputs,Ordinal.endings,he]
  cases m <;> simp_all [j,clip,Ordinal.realize,Ordinal.shorten,Ordinal.loss,
    Ordinal.audible,Ordinal.spelling,Ordinal.left,Ordinal.letters,shortSpan,front]

private theorem tama_iff (m : Member) (p : Ordinal.Prior) (s : Text) :
    (∃ e, Ordinal.Result ⟨⟨m,some p⟩,.tama⟩ e s) ↔
      s = front p ++ Ordinal.letters m ++ ['t','a','m','a'] := by
  let j : Ordinal.Joint := ⟨⟨m,some p⟩,.tama⟩
  change (∃ e, Ordinal.endings.allows j e s) ↔ _
  rw [← Pass.realizes]
  simp [Pass.outputs,Ordinal.endings,j,Ordinal.selectEdit,Ordinal.realize,Ordinal.shorten,
    Ordinal.loss,Ordinal.audible,Ordinal.spelling,Ordinal.left,front]

theorem suffix_iff (m : Member) (p : Ordinal.Prior) (h : m ≠ .hundred) (s : Text) :
    s ∈ Ordinal.machine.outputs (context m p) ↔ Surface m p s := by
  let w : Ordinal.Word := ⟨m,some p⟩
  have small : Ordinal.count w < 100 := by
    have hd := p.digit.isLt
    cases m <;> simp [w,Ordinal.count,Ordinal.value] at * <;> omega
  have hb : Ordinal.Permitted w .bare :=
    ⟨⟨small,.inr (by simp [w])⟩,fun hm => by simp [Ordinal.SimpleN,w] at hm⟩
  have hn : ¬ Ordinal.Permitted w .ma := by
    simp [Ordinal.Permitted,Ordinal.SimpleN,w]
  have ht : Ordinal.Permitted w .tama ↔ 20 ≤ Ordinal.value m := by
    have hd := p.digit.isLt
    cases m <;> simp [w,Ordinal.Permitted,Ordinal.count,Ordinal.value] at * <;> omega
  rw [Ordinal.stems_iff]
  constructor
  · rintro ⟨_,g,e,hg,he⟩
    cases g with
    | bare => exact .inl ((short_iff m p h s).mp ⟨e,he⟩)
    | ma => exact (hn hg).elim
    | tama => exact .inr ⟨ht.mp hg,(tama_iff m p s).mp ⟨e,he⟩⟩
  · refine fun hs => ⟨⟨rfl,rfl⟩,?_⟩
    rcases hs with hs|⟨high,hs⟩
    · obtain ⟨e,he⟩ := (short_iff m p h s).mpr hs
      exact ⟨.bare,e,hb,he⟩
    · obtain ⟨e,he⟩ := (tama_iff m p s).mpr hs
      exact ⟨.tama,e,ht.mpr high,he⟩

-- connects: Panini.Certified.WordJoins | Panini.Certified.WordEndings | complete | Both numeral alternatives reach the full ordinal language, with the n cut confined to unreplaced aṣṭan and all permitted suffix choices preserved.
theorem complete (x : Input) (s : Text) :
    s ∈ machine.outputs x ↔ Stem x s := by
  rw [machine,Pass.outputs_chain,List.mem_flatMap]
  constructor
  · rintro ⟨z,hz,hs⟩
    obtain ⟨k,hx,hk,rfl⟩ := (members.realizes x z).mp hz
    exact ⟨hx,k,hk,(suffix_iff _ _ hx.2.1 s).mp hs⟩
  · rintro ⟨hx,k,hk,hs⟩
    exact ⟨_,(members.realizes x _).mpr ⟨k,hx,hk,rfl⟩,
      (suffix_iff _ _ hx.2.1 s).mpr hs⟩

theorem progress (x : Input) : machine.run x ≠ [] ↔ Domain x :=
  (machine.productive x).symm

theorem witness (x : Input) (hx : Domain x) (k : Form) (hk : Available x k) :
    front (heard x.unit k) ++ shortSpan x.last ∈ machine.outputs x :=
  (complete x _).mpr ⟨hx,k,hk,.inl rfl⟩

/-- A single two-element filter and one bounded ordinal run per survivor.
The chain never resubmits an output to either stage. -/
theorem bounded (x : Input) : (machine.run x).length ≤ 4 := by
  have b (z : Ordinal.Input) : (Ordinal.machine.outputs z).length ≤ 2 := by
    simpa [Pass.outputs] using Ordinal.bounded z
  have small : (machine.outputs x).length ≤ 4 := by
    rw [machine,Pass.outputs_chain]
    have b₁ := b (prepare x .long)
    have b₂ := b (prepare x .plain)
    cases a : fits x .long <;> cases c : fits x .plain <;>
      simp [Pass.outputs,members,variants,a,c] at b₁ b₂ ⊢ <;> omega
  simpa [Pass.outputs] using small

def read (x : Input) := (machine.outputs x).map String.mk

theorem lower :
    read {unit := .two,last := .ten,rank := 12} = ["dvādaśa"] ∧
    read {unit := .eight,last := .twenty,rank := 28} =
      ["aṣṭāviṃśa","aṣṭāviṃśatitama"] ∧
    "aṣṭaviṃśa" ∉ read {unit := .eight,last := .twenty,rank := 28} := by decide

theorem crossing :
    read {unit := .eight,last := .sixty,rank := 68} =
      ["aṣṭāṣaṣṭa","aṣṭāṣaṣṭitama","aṣṭaṣaṣṭa","aṣṭaṣaṣṭitama"] ∧
    "aṣṭanṣaṣṭa" ∉ read {unit := .eight,last := .sixty,rank := 68} := by decide

theorem near_misses :
    read {unit := .two,last := .sixty,rank := 62,ca := some .itaretara} =
      ["dvāṣaṣṭa","dvāṣaṣṭitama","dviṣaṣṭa","dviṣaṣṭitama"] ∧
    read {unit := .two,last := .sixty,rank := 62,ca := some .anvacaya} = [] ∧
    read {unit := .two,last := .sixty,rank := 68} = [] ∧
    read {unit := .two,last := .hundred,rank := 200} = [] := by decide

end Panini.Whole.NumberJoin
