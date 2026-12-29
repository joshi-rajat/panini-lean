import Panini.Grammar.Perfect
import Panini.Batch.B006
import Panini.Batch.B126
import Panini.Batch.B154
import Panini.Batch.B165

/-!
# Attribution of k and ṅ across grade requests

Kāśikā on 1.2.1–10, 18 and 26, especially the priority statements
in the comments on 7 and 8, and the contrast between the two gāṅ roots
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/02/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.26.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.5.htm

The input is an already licensed verbal affix. Its original markers,
including inherited p, are distinct from markers conferred at this
boundary. For ktvā, keep the result of the k decision after possible
loss, so no k remains in its original marker list. Our lists are paths,
which can differ even when the resulting stem is identical.

We use B004's three samples of 1.2.1 and B005's readings of named
roots. Symbols in strings are SLP1. The B005 onset and coda are
consonantal. There is no general iṭ licensing, homonym resolution,
vārttika extension or choice of voice here. Grade tests are local,
before the other processes involved in forming complete words.
-/

namespace Panini.Derivation.MarkerInheritance

open Panini.Batch Panini.Grammar

/-- Only a projection for the ordinary guṇa request. Keep the complete
affix and both effective flags upstream for finer distinctions. -/
def originalBlock (a : B004.Affix) : Bool :=
  a.marks.any fun m => m == .k || m == .g || m == .velarN

def blocked (a : B004.Affix) (t : B004.Transfer) : Bool :=
  t.kit || t.ngit || originalBlock a

def lower (a : B004.Affix) (t : B004.Transfer) : B175.Affix :=
  { kind := if a.kind = .sarvadhatuka then .sarvaOther else .ardha
    first := a.front.sound
    pit := a.marks.contains .p
    mark := if t.kit || a.marks.contains .k then .kit
            else if t.ngit || a.marks.contains .velarN then .ngit
            else if a.marks.contains .g then .git else .free }

private theorem original_eq (a : B004.Affix) :
    originalBlock a = (a.marks.contains .k || a.marks.contains .g ||
      a.marks.contains .velarN) := by
  apply Bool.eq_iff_iff.mpr
  simp [originalBlock, or_assoc, and_or_left, exists_or]

-- coverage: 1.2.4 | transfers_sarva | Every B004 path for a p-less sārvadhātuka supplies ṅ independent of the preceding material.
theorem transfers_sarva {left : List B004.Part} {a : B004.Affix} {t : B004.Transfer}
    (h : t ∈ B004.readings left a) (hsa : B004.fromSarva a = true) :
    t.ngit = true := by
  simp [B004.readings, B004.requiredNg, hsa] at h
  rw [h]

-- coverage: 1.1.5 | open_iff | Either transferred flag or an original k, g or ṅ blocks the ordinary grade request.
-- connects: Panini.Batch.B004 | Panini.Batch.B175 | open_iff | B175's gate on the projected affix agrees with the full marker record after sārvadhātuka transfer.
theorem open_iff (a : B004.Affix) (t : B004.Transfer)
    (h : B004.fromSarva a = true → t.ngit = true) :
    (lower a t).openGrade = !blocked a t := by
  rw [blocked, original_eq]
  simp only [B004.fromSarva] at h
  unfold lower B175.Affix.openGrade B175.Affix.verbal B175.Affix.ngit B175.Affix.sarva
  cases ha : a.kind <;> cases hk : t.kit <;> cases hn : t.ngit <;>
    simp [ha, hk, hn] at h ⊢
  all_goals by_cases x : B004.It.k ∈ a.marks <;>
    by_cases y : B004.It.velarN ∈ a.marks <;>
    by_cases z : B004.It.g ∈ a.marks <;> simp_all

/-- Guṇa on the final i/u or the light penultimate. The excluded jāgṛ
license is a different prescription in B175. -/
def stem (w : B004.Form) (a : B004.Affix) (t : B004.Transfer) : B004.Form :=
  B175.regular w .simple (lower a t)

private theorem unchanged (w : B004.Form) (a : B004.Affix) (t : B004.Transfer)
    (hw : w ≠ "jAgf".toList) (he : (lower a t).openGrade = false) :
    stem w a t = w := by
  have h : (w == "jAgf".toList) = false := by simpa using hw
  simp only [stem, B175.regular, he, B175.jagrLicense, h, Bool.false_and,
    Bool.false_or, Bool.false_eq_true, if_false]

private theorem grade_one (a : B004.Affix) (t : B004.Transfer) (v : Char)
    (hv : v = 'i' ∨ v = 'u') :
    [B004.grade a t v] = if blocked a t then [v] else B175.guna v := by
  rcases hv with rfl | rfl <;> unfold B004.grade blocked originalBlock <;> split <;> rfl

-- coverage: 7.3.84 | grade_site | The gate on a verbal ending predicts the ordinary guṇa outcome on final short i and u.
-- coverage: 7.3.86 | grade_site | The same gate applies to i or u before one consonant on the simple-stem reading.
-- connects: Panini.Batch.B004 | Panini.Batch.B175 | grade_site | Both the single-vowel diagnostic and the full stem computation agree on permitted final and penultimate sites.
theorem grade_site (pre : B004.Form) (v : Char) (tail : B004.Form)
    (hv : v = 'i' ∨ v = 'u')
    (ht : tail = [] ∨ ∃ c, tail = [c] ∧ B175.consonants.contains c = true)
    (a : B004.Affix) (t : B004.Transfer)
    (h : B004.fromSarva a = true → t.ngit = true) :
    stem (pre ++ [v] ++ tail) a t = pre ++ [B004.grade a t v] ++ tail := by
  rw [grade_one a t v hv]
  have hs : B175.shortIk.contains v = true := by rcases hv with rfl | rfl <;> decide
  have hn : B175.consonants.contains v = false := by rcases hv with rfl | rfl <;> decide
  have hw : pre ++ [v] ++ tail ≠ "jAgf".toList := by
    intro eq
    have hm : v ∈ "jAgf".toList := eq ▸ (by simp : v ∈ pre ++ [v] ++ tail)
    rcases hv with rfl | rfl <;> revert hm <;> decide
  have he := open_iff a t h
  cases hb : blocked a t <;> rw [hb] at he
  · rcases ht with rfl | ⟨c,rfl,hc⟩
    · simpa [stem] using B175.regularFinal pre v .simple _ he hn
    · simpa [stem] using (B175.lightAndPuk pre v c _ he hs hc).1
  · exact unchanged _ _ _ hw he


/-- Ordinary direct readings in the first window. For liṭ see the
refinement below. Grade is requested on the root in the adjacent part. -/
def direct (r : B004.Root) (a : B004.Affix) : List B004.Form :=
  (B004.readings [.root r] a).map (stem r.form a)

-- coverage: 1.2.1 | group_gate | In the gāṅ and two kuṭādi samples, original ñ or ṇ prevents precisely the local ṅ attribution.
-- connects: Panini.Batch.B004 | Panini.Batch.B175 | group_gate | Separate a grade blocker from the markers excluding its transfer to an otherwise unmarked ārdhadhātuka.
theorem group_gate (r : B004.Root) (hr : B004.rootGroup r = true)
    (f : B004.Front) (ms : List B004.It) :
    let a := B004.nonSarva f ms
    (B004.readings [.root r] a).map (fun t => (lower a t).openGrade) =
      [decide ((.palatalN ∈ ms ∨ .retroflexN ∈ ms) ∧ originalBlock a = false)] := by
  dsimp only
  have hu : r.form ≠ "UrRu".toList := by
    intro hw
    simp [B004.rootGroup, hw] at hr
  have hv : r.form ≠ "vij".toList := by
    intro hw
    simp [B004.rootGroup, hw] at hr
  have e (t : B004.Transfer) := open_iff (B004.nonSarva f ms) t (by simp [B004.nonSarva, B004.fromSarva])
  simp at hu hv
  simp only [B004.readings]
  simp [B004.requiredNg, B004.fromGroup, B004.withIt, B004.fromSarva,
    B004.asK, B004.preceding, B004.nonSarva, hr, hu, hv,
    show (B004.Kind.other == .lit) = false by decide]
  by_cases x : B004.It.palatalN ∈ ms <;> by_cases y : B004.It.retroflexN ∈ ms <;>
    simp_all [B004.nonSarva, blocked]

-- coverage: 1.2.2 | vij_gate | Only the actual iṭ, not a homophonous initial vowel, protects vij when no original blocker intervenes.
-- connects: Panini.Batch.B004 | Panini.Batch.B175 | vij_gate | The same audible front yields two different grades, except when an independent marker blocks both.
theorem vij_gate (ms : List B004.It) :
    let r : B004.Root := ⟨"vij".toList,false⟩
    let it := B004.nonSarva .itAugment ms
    let bare := B004.nonSarva (.ordinary 'i') ms
    it.front.sound = bare.front.sound ∧ direct r it = ["vij".toList] ∧
      direct r bare = [if originalBlock bare then "vij".toList else "vej".toList] := by
  dsimp only
  obtain ⟨_,hi,hb⟩ := B004.vij_requires_augment [] ms
  rw [List.nil_append] at hi hb
  unfold direct
  rw [hi,hb]
  refine ⟨rfl, ?_, ?_⟩
  all_goals
    simp only [List.map_cons, List.map_nil]
    rw [show "vij".toList = ['v'] ++ ['i'] ++ ['j'] by rfl,
        grade_site _ _ _ (Or.inl rfl) (.inr ⟨'j', rfl, by decide⟩) _ _
          (by simp [B004.fromSarva, B004.nonSarva])]
  · rfl
  · unfold B004.grade originalBlock B004.nonSarva
    dsimp only
    cases ms.any (fun m => m == .k || m == .g || m == .velarN) <;> rfl


/-!
## Refining the liṭ default

Use the three inherited p values and substitute citations of Perfect.
The direct indh case is a local Vedic test, without a claim that each
third-person slot occurs for it. Extra lexical exceptions are excluded.
-/

def perfect (r : B005.Root) (n : B063.Count) : List B004.Transfer :=
  (B004.readings [.root ⟨Perfect.slp r,false⟩] (Perfect.input n)).map fun t =>
    { t with kit := t.kit || decide (r = B005.indh ∨ r = B005.bhu) }

-- coverage: 1.2.5 | perfect_kit | The cluster test and inherited p give the default k value before the two lexical corrections.
-- coverage: 1.2.6 | perfect_kit | Direct indh and bhū override the missing default, retaining independent ṅ attribution.
-- connects: Panini.Batch.B004 | Panini.Batch.B005 | perfect_kit | The refined initial attribution equals the full local liṭ decision even in the presence of independent ṅ.
-- connects: Panini.Grammar.Perfect | Panini.Batch.B005 | perfect_kit | Transport the inherited p of each personal slot along the transcription of an arbitrary monosyllable.
theorem perfect_kit (r : B005.Root) (n : B063.Count)
    (hc : ∀ x ∈ r.coda, B004.vowel (B175.code x) = false) :
    (perfect r n).map B004.Transfer.kit =
      (B005.lit r (Perfect.original n).pit).paths ∧
    (perfect r n).map B004.Transfer.ngit =
      (B004.readings [.root ⟨Perfect.slp r,false⟩] (Perfect.input n)).map B004.Transfer.ngit := by
  have h := Perfect.kit_agreement r [] (Perfect.input n).front (Perfect.input n).marks hc
  rw [(Perfect.inherited_p n).1, List.nil_append] at h
  have hi : B004.Affix.mk .lit (Perfect.input n).front (Perfect.input n).marks = Perfect.input n := rfl
  rw [hi] at h
  have status (p : Bool) : (B005.lit r p).paths = [decide (B005.lit r p = .kit)] := by
    unfold B005.lit
    split <;> rfl
  have hn : B004.withIt [.root ⟨Perfect.slp r,false⟩] (Perfect.input n) "UrRu".toList = false := by
    cases n <;> simp [B004.withIt, Perfect.input]
  constructor
  · rw [status]
    simp only [perfect, B004.readings, hn, Bool.false_eq_true, if_false]
    split <;> simp [h, or_assoc]
  · simp [perfect, Function.comp_def]

-- coverage: 1.2.1 | kut_perfect | On kuṭ the ṇ of ṇal excludes group transfer, while dual and plural collect both markers.
-- connects: Panini.Grammar.Perfect | Panini.Batch.B175 | kut_perfect | The ordinary unreduplicated grade test sees the inherited p and the specific ṇal exclusion in the same slot.
theorem kut_perfect (n : B063.Count) :
    let r : B005.Root := ⟨[.k], .u, [.«ṭ»]⟩
    perfect r n = [⟨decide (n ≠ .sg), decide (n ≠ .sg)⟩] ∧
    (perfect r n).map (stem (Perfect.slp r) (Perfect.input n)) =
      [if n = .sg then "kow".toList else "kuw".toList] := by
  cases n <;> decide

theorem perfect_comparison (r : Perfect.Root) (n : B063.Count) :
    perfect r.analysis n = Perfect.markings r n := by cases r <;> cases n <;> decide


/-!
## Ktvā and san

Retain the vowel quantity and coda of B005, even though the B006
projection discards length. The optional seṭ rule here requires short
i or u in the penultimate position. In particular, a long vowel and
an aspirate written as two sounds would each give incorrect tests on
some inputs. For san the unaugmented initial in this fragment is s.
-/

inductive Suffix where
  | ktva | san
  deriving DecidableEq, Repr

def Suffix.tag : Suffix → B006.Following
  | .ktva => .ktva
  | .san => .san

def affix (f : Suffix) (i : Bool) : B004.Affix :=
  B004.nonSarva (if i then .itAugment else .ordinary (if f = .san then 's' else 't'))

def earlier (r : B005.Root) (f : Suffix) (i : Bool) : B005.Status :=
  match f with
  | .ktva => B005.ktva r i
  | .san => B005.san r (if i then .i else .s)

def projected (r : B005.Root) := r.onset ++ r.vowel.base :: r.coda

def option26 (r : B005.Root) (f : Suffix) (i : Bool) : List Bool :=
  if r.vowel ∈ [B005.Vowel.i,.u] ∧ r.coda.length = 1 then
    B006.kitChoices (projected r) f.tag i
  else []

/-- Leave a mandatory lexical k intact. An optional earlier decision
already offers both paths, so an overlap need not duplicate them. -/
def status (r : B005.Root) (f : Suffix) (i : Bool) : B005.Status :=
  if earlier r f i = .kit then .kit
  else if option26 r f i = [true,false] then .either else earlier r f i

-- coverage: 1.2.26 | option_shape | On a monosyllable with a single coda sound, short i or u is required even before the B006 projection.
-- connects: Panini.Batch.B005 | Panini.Batch.B006 | option_shape | Derive the optional locus without losing length in the sound projection.
theorem option_shape (first last : Sound) (cs : List Sound) (v : B005.Vowel)
    (f : Suffix) (i : Bool) :
    option26 ⟨first :: cs,v,[last]⟩ f i = [true,false] ↔
      first ∈ decode .h 14 ∧ last ∈ decode .r 14 ∧ (v = .i ∨ v = .u) ∧ i = true := by
  have hf : f.tag = .ktva ∨ f.tag = .san := by cases f <;> decide
  unfold option26 projected
  dsimp only
  by_cases hv : v ∈ [B005.Vowel.i,.u]
  · rw [if_pos ⟨hv,rfl⟩, B006.optionalKit]
    simp at hv
    rcases hv with rfl | rfl <;> simp [B005.Vowel.base, hf]
  · simp at hv
    simp [hv]

theorem status_iff (r : B005.Root) (f : Suffix) (i : Bool) :
    ((status r f i).paths = [true] ↔ earlier r f i = .kit) ∧
    ((status r f i).paths = [true,false] ↔
        earlier r f i = .either ∨
        (earlier r f i = .akit ∧ option26 r f i = [true,false])) := by
  unfold status
  cases earlier r f i <;> by_cases h : option26 r f i = [true,false] <;>
    simp [B005.Status.paths, h]

def compulsory : Suffix → List B005.Root
  | .ktva => B005.mrdGroup ++ B005.rudGroup
  | .san => B005.rudGroup

-- coverage: 1.2.7 | mandatory | The seven additional roots force k only for seṭ ktvā in this pair of prescriptions.
-- coverage: 1.2.8 | mandatory | The six roots from rud force k for either seṭ suffix regardless of the option at 1.2.26.
-- connects: Panini.Batch.B005 | Panini.Batch.B006 | mandatory | Characterize exactly the compulsory paths after resolving potential optionality.
theorem mandatory (r : B005.Root) (f : Suffix) :
    (status r f true).paths = [true] ↔ r ∈ compulsory f := by
  rw [(status_iff r f true).1]
  cases f
  · have h (k : B005.Status) : k = .kit ↔ k.paths = [true] := by cases k <;> decide
    rw [h, earlier, B005.fixedKtva, compulsory, List.mem_append]
  · have hn : Sound.i ∉ decode .jh 14 := by decide
    simp [earlier, B005.san, hn, compulsory]

/-- Enumerate just the intersection that would admit an extra path
if 1.2.26 overwrote the earlier compulsory decision. -/
def clashes (f : Suffix) :=
  (compulsory f).filter fun r => option26 r f true == [true,false]

def gudhThree : List B005.Root :=
  [⟨[.g],.u,[.dh]⟩, ⟨[.k],.u,[.«ṣ»]⟩, ⟨[.k,.l],.i,[.«ś»]⟩]

def rudThree : List B005.Root :=
  [⟨[.r],.u,[.d]⟩, ⟨[.v],.i,[.d]⟩, ⟨[.m],.u,[.«ṣ»]⟩]

-- coverage: 1.2.7 | priority_iff | Gudh, kuṣ and kliś join the rud trio among the ktvā overrides of 1.2.26.
-- coverage: 1.2.8 | priority_iff | Exactly rud, vid and muṣ override the option for san as well.
-- connects: Panini.Batch.B005 | Panini.Batch.B006 | priority_iff | Determine the complete overlap of the mandatory lists with the phonological option for each suffix.
theorem priority_iff (r : B005.Root) (f : Suffix) :
    ((status r f true).paths = [true] ∧ option26 r f true = [true,false]) ↔
      r ∈ (if f = .ktva then gudhThree ++ rudThree else rudThree) := by
  have he : clashes f = (if f = .ktva then gudhThree ++ rudThree else rudThree) := by
    cases f <;> decide
  rw [← he, mandatory]
  simp [clashes]

private theorem no_it (r : B005.Root) (f : Suffix) :
    option26 r f false = [] := by
  unfold option26
  split
  · unfold B006.kitChoices
    split <;> simp
  · rfl

-- coverage: 1.2.9 | direct_san | Without iṭ an open monosyllable takes kit san exactly on an ik vowel.
-- coverage: 1.2.10 | direct_san | The same test works before a consonantal coda of any size, retaining the 1.2.8 exception.
-- connects: Panini.Batch.B005 | Panini.Batch.B006 | direct_san | No 1.2.26 branch can weaken the jhal-initial san test.
theorem direct_san (r : B005.Root) :
    (status r .san false).paths =
      [decide (r ∈ B005.rudGroup ∨ r.vowel.base ∈ decode .i 2)] ∧
    (status r .ktva false).paths = [true] := by
  have hs : Sound.s ∈ decode .jh 14 := by decide
  simp only [status, earlier, no_it, B005.ktva, B005.san, hs, and_true,
    Bool.not_false, Bool.false_eq_true, if_true, if_false]
  split <;> simp_all [B005.Status.paths]


/-!
## Independent ṅ and the visibility of k

The common data needed by the two tests are the root spelling and the
augmented or unaugmented affix front. Keep both flags in the output.
On a monosyllable the ūrṇu option is absent. We exclude that string
explicitly in the structural result and handle it separately below.
-/

def adjacent (r : B005.Root) : List B004.Part := [.root ⟨Perfect.slp r,false⟩]

def inherited (r : B005.Root) (f : Suffix) (i : Bool) : List B004.Transfer :=
  (B004.readings (adjacent r) (affix f i)).flatMap fun t =>
    (status r f i).paths.map fun kit => {t with kit := kit}

def forced (r : B005.Root) (i : Bool) : Bool :=
  Perfect.slp r == "kuw".toList || Perfect.slp r == "puw".toList ||
    (Perfect.slp r == "vij".toList && i)

def stems (r : B005.Root) (f : Suffix) (i : Bool) :=
  (inherited r f i).map (stem (Perfect.slp r) (affix f i))

-- coverage: 1.2.1 | inheritance_eq | The two kuṭādi samples keep ṅ through all ktvā and san k decisions.
-- coverage: 1.2.2 | inheritance_eq | On vij it is the augmented suffix that confers the additional ṅ.
-- connects: Panini.Batch.B004 | Panini.Batch.B005 | inheritance_eq | Retain both marker histories, with one path per resolved k decision on this domain.
theorem inheritance_eq (r : B005.Root) (f : Suffix) (i : Bool)
    (h : Perfect.slp r ≠ "UrRu".toList) :
    inherited r f i = (status r f i).paths.map (fun k => ⟨k,forced r i⟩) := by
  have he : B004.requiredNg (adjacent r) (affix f i) = forced r i := by
    cases i <;> cases f <;>
      simp [B004.requiredNg, adjacent, affix, B004.nonSarva, B004.fromGroup, B004.rootGroup,
        B004.withIt, B004.preceding, B004.fromSarva, forced,
        show (B004.Kind.other == .sarvadhatuka) = false by decide,
        show (B004.Front.ordinary 't' == .itAugment) = false by decide,
        show (B004.Front.ordinary 's' == .itAugment) = false by decide]
  have hn : B004.withIt (adjacent r) (affix f i) "UrRu".toList = false := by
    simp at h
    simp [B004.withIt, B004.preceding, adjacent, h]
  unfold inherited
  cases hx : forced r i <;> simp only [B004.readings, he, hx, hn] <;> simp

def strong (r : B005.Root) : B004.Form :=
  r.onset.map B175.code ++ B175.guna (Perfect.vocal r.vowel) ++ r.coda.map B175.code

-- connects: Panini.Batch.B005 | Panini.Batch.B175 | stems_eq | Resolve the full list of stem alternatives for a short vowel with a one-sound coda.
theorem stems_eq (onset : List Sound) (v : B005.Vowel) (last : Sound)
    (hv : v = .i ∨ v = .u) (hc : B175.consonants.contains (B175.code last) = true)
    (f : Suffix) (i : Bool) :
    let r : B005.Root := ⟨onset,v,[last]⟩
    stems r f i = (status r f i).paths.map (fun k =>
      if k || forced r i then Perfect.slp r else strong r) := by
  intro r
  have hu : B175.code last ≠ 'u' := by intro h; rw [h] at hc; contradiction
  have hn : Perfect.slp r ≠ "UrRu".toList := by
    intro h
    have h' := congrArg List.getLast? h
    simp [r, Perfect.slp, hu] at h'
  have hv' : Perfect.vocal v = 'i' ∨ Perfect.vocal v = 'u' := by
    rcases hv with rfl | rfl <;> decide
  rw [stems, inheritance_eq r _ _ hn, List.map_map]
  apply List.map_congr_left
  intro k _
  let t : B004.Transfer := ⟨k,forced r i⟩
  have he := grade_site (onset.map B175.code) _ [B175.code last] hv'
    (.inr ⟨_,rfl,hc⟩) (affix f i) t (by simp [B004.fromSarva, affix, B004.nonSarva])
  rw [grade_one _ _ _ hv'] at he
  change stem (Perfect.slp r) (affix f i) t = _
  have hs : Perfect.slp r = onset.map B175.code ++ [Perfect.vocal v] ++ [B175.code last] := by
    simp [r, Perfect.slp]
  have hb : blocked (affix f i) t = (k || forced r i) := by
    simp [t, blocked, originalBlock, affix, B004.nonSarva]
  rw [hs, he, hb]
  split <;> rfl

/-- Optional k and optional guṇa are different assertions. -/
-- connects: Panini.Batch.B004 | Panini.Batch.B006 | visible_iff | In the optional k domain, independent ṅ is exactly what hides the grade contrast at short i or u.
-- connects: Panini.Batch.B005 | Panini.Batch.B175 | visible_iff | Characterize when the two marker paths yield two distinct full stems.
theorem visible_iff (onset : List Sound) (v : B005.Vowel) (last : Sound)
    (hv : v = .i ∨ v = .u) (hc : B175.consonants.contains (B175.code last) = true)
    (f : Suffix) (i : Bool) (ho : status ⟨onset,v,[last]⟩ f i = .either) :
    let r : B005.Root := ⟨onset,v,[last]⟩
    (stems r f i).length = 2 ∧ ((stems r f i).Nodup ↔ forced r i = false) := by
  dsimp only
  have hd : Perfect.slp ⟨onset,v,[last]⟩ ≠ strong ⟨onset,v,[last]⟩ := by
    rcases hv with rfl | rfl <;> simp [Perfect.slp, Perfect.vocal, strong, B175.guna]
  rw [stems_eq onset v last hv hc, ho]
  cases forced ⟨onset,v,[last]⟩ i <;> simp [B005.Status.paths, hd]

/-- B005's k-only spelling function assumes the absence of other
blockers. Exactly characterize when dropping that assumption changes
the output, including the case of a mandatory k masking a second mark. -/
-- connects: Panini.Batch.B004 | Panini.Batch.B005 | grade_difference | A discrepancy requires independent ṅ and an available non-k path, after the same resolution of k.
-- connects: Panini.Batch.B005 | Panini.Batch.B175 | grade_difference | Compare the full ordered outputs of the k-only grade diagnostic with the affix-driven stem computation.
theorem grade_difference (onset : List Sound) (v : B005.Vowel) (last : Sound)
    (hv : v = .i ∨ v = .u) (hc : B175.consonants.contains (B175.code last) = true)
    (f : Suffix) (i : Bool) :
    let r : B005.Root := ⟨onset,v,[last]⟩
    stems r f i ≠ (B005.gradeStems r (status r f i)).map (List.map B175.code) ↔
      forced r i = true ∧ false ∈ (status r f i).paths := by
  intro r
  have hd : Perfect.slp r ≠ strong r := by
    rcases hv with rfl | rfl <;> simp [r, Perfect.slp, Perfect.vocal, strong, B175.guna]
  have he (k : B005.Status) :
      (B005.gradeStems r k).map (List.map B175.code) =
        k.paths.map (fun b => if b then Perfect.slp r else strong r) := by
    rcases hv with rfl | rfl <;> cases k <;>
      simp [r, Perfect.slp, Perfect.vocal, strong, B175.guna,
        B005.Status.paths, B005.gradeStems, B005.Vowel.base] <;> decide
  rw [he]
  have hs : stems r f i = (status r f i).paths.map (fun k =>
      if k || forced r i then Perfect.slp r else strong r) :=
    stems_eq onset v last hv hc f i
  rw [hs]
  cases status r f i <;> cases forced r i <;> simp [B005.Status.paths, hd]

theorem visibility_controls :
    let vij : B005.Root := ⟨[.v],.i,[.j]⟩
    let likh : B005.Root := ⟨[.l],.i,[.kh]⟩
    let rud : B005.Root := ⟨[.r],.u,[.d]⟩
    inherited vij .ktva true = [⟨true,true⟩,⟨false,true⟩] ∧
    stems vij .ktva true = ["vij".toList,"vij".toList] ∧
    stems likh .ktva true = ["liK".toList,"leK".toList] ∧
    stems rud .ktva true = ["rud".toList] ∧
    stems rud .san true = ["rud".toList] := by decide


/-!
## Three continuations of ūrṇu before seṭ sic

Kāśikā explicitly restricts the choice in 7.2.6 to the path without
ṅit. The other path bars both grades, feeding uvaṅ. The output is
only the local junction with iṭ. No preverb, augment aṭ, later iṭ
lengthening or personal ending is computed.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.6.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.3.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.77.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
-/

def urnu : B165.Base := B165.simple "UrR" 'u' ""

def sicAffix (i : Bool) := B004.nonSarva (if i then .itAugment else .ordinary 's')

def urnuPaths (i : Bool) :=
  B004.readings [.root ⟨urnu.stem.toList,false⟩] (sicAffix i)

/-- Feed the stem that escaped vṛddhi into the ordinary grade rule.
The protected path never enters the strong grade choice. -/
def afterSic (i : Bool) (t : B004.Transfer) : List B004.Form :=
  let a := sicAffix i
  if (lower a t).openGrade then
    (B165.sic urnu i).map fun w =>
      if w = urnu.stem then stem w.toList a t else w.toList
  else [stem urnu.stem.toList a t]

def sicGrades (i : Bool) : List (Bool × B004.Form) :=
  (urnuPaths i).flatMap fun t => (afterSic i t).map (t.ngit, ·)

-- coverage: 1.2.3 | three_grades | Only with iṭ is there a protected ūrṇu branch, retained beside both outcomes of the unprotected branch.
-- coverage: 7.2.6 | three_grades | In the supplied parasmaipada sic environment only unprotected iṭ allows guṇa beside vṛddhi.
-- connects: Panini.Batch.B004 | Panini.Batch.B165 | three_grades | Only the non-ṅit path can fork at the sic vṛddhi choice.
-- connects: Panini.Batch.B165 | Panini.Batch.B175 | three_grades | An unprotected omission of vṛddhi feeds the final u to ordinary guṇa.
theorem three_grades (i : Bool) :
    sicGrades i = (if i then
      [(true,"UrRu".toList),(false,"UrRo".toList),(false,"UrRO".toList)]
      else [(false,"UrRO".toList)]) ∧
    (sicGrades i).length = (urnuPaths i).length + (if i then 1 else 0) := by
  cases i <;> decide

theorem protected_iff (i : Bool) (ng : Bool) (w : B004.Form) :
    (ng,w) ∈ sicGrades i ↔
      (ng = true ∧ i = true ∧ w = "UrRu".toList) ∨
      (ng = false ∧ ((i = true ∧ w = "UrRo".toList) ∨ w = "UrRO".toList)) := by
  rw [(three_grades i).1]
  cases ng <;> cases i <;> simp

def phoneCode : B126.Phone → Char
  | .p x => B175.code x
  | .aa => 'A' | .ii => 'I' | .uu => 'U' | .rr => 'F'

def beforeIt (w rest : B004.Form) : Option B004.Form :=
  let ec := fun x => some (w.dropLast ++
    (B126.beforeVowel (.p x)).map phoneCode ++ 'i' :: rest)
  match w.getLast? with
  | some 'u' => some (B154.glide .root w.dropLast 'u' 'i' rest)
  | some 'o' => ec .o
  | some 'O' => ec .au
  | _ => none

def joints (rest : B004.Form) : List B004.Form :=
  (sicGrades true).filterMap fun x => beforeIt x.2 rest

-- coverage: 6.4.77 | three_junctions | Only the branch preserving u of ūrṇu feeds uvaṅ at the iṭ boundary.
-- coverage: 6.1.78 | three_junctions | The o and au branches produce av and āv respectively before iṭ.
-- connects: Panini.Batch.B154 | Panini.Batch.B126 | three_junctions | Apply the two distinct vowel junction operations to the three graded inputs and preserve an arbitrary right tail.
-- connects: Panini.Batch.B165 | Panini.Batch.B154 | three_junctions | An omission of vṛddhi cannot alone predict whether the root will show uv.
theorem three_junctions (rest : B004.Form) :
    joints rest = ["UrRuvi".toList ++ rest, "UrRavi".toList ++ rest,
      "UrRAvi".toList ++ rest] ∧ (joints rest).Nodup := by
  have he : joints rest = ["UrRuvi".toList ++ rest, "UrRavi".toList ++ rest,
      "UrRAvi".toList ++ rest] := by
    unfold joints
    rw [(three_grades true).1]
    rfl
  rw [he]
  simp

end Panini.Derivation.MarkerInheritance
