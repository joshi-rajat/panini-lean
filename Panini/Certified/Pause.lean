import Panini.RuleExact
import Panini.Batch.B188
import Panini.Batch.B191

/-!
# From final s to visarga

Each query concerns one currently visible segment. The edge is a grammatical
pada edge, which need not be a space in the written text. The prefix of the
form is preserved verbatim. Use unaccented, segmented IAST for the inspected
s, ṣ and the terminal sequence sajuṣ. An r introduced by ru retains its
source tag after deletion of the marker u. It is not the two letters r and u.

The certificates describe local prescriptions before other rules displace or
further transform their outputs. In particular, the first does not decide
priority against subsequent substitutions for final s. Below we show separately
how the restriction of 8.3.16 affects the second prescription.
-/
namespace Panini.Certified.Pause

open Batch

structure RuQuery where
  body : List Char
  last : Char
  pada : Bool
  result : List Char × B191.Phone

def ruRun (q : RuQuery) : Bool :=
  decide (B188.ruAt q.pada q.body q.last = .ru) &&
    decide (q.result = (q.body, B191.Phone.ru))

/-- Bālamanoramā reads the two expressions as qualifying the pada by
its ending (tadanta), with only its last segment replaced (1.1.52).
Thus sajuṣ itself and a longer form in sajuṣ are both covered. -/
def Ru (q : RuQuery) : Prop :=
  q.pada = true ∧
    (q.last = 's' ∨ (q.last = 'ṣ' ∧ ∃ xs, q.body = xs ++ ['s', 'a', 'j', 'u'])) ∧
    q.result.1 = q.body ∧ q.result.2 = .ru

private theorem end_iff (xs : List Char) :
    xs.reverse.take 4 = ['u', 'j', 'a', 's'] ↔
      ∃ ys, xs = ys ++ ['s', 'a', 'j', 'u'] := by
  constructor
  · intro h
    have k := List.take_append_drop 4 xs.reverse
    rw [h] at k
    exact ⟨(xs.reverse.drop 4).reverse, by simpa using (congrArg List.reverse k).symm⟩
  · rintro ⟨before, rfl⟩
    simp

private theorem ru_iff (p : Bool) (xs : List Char) (c : Char) :
    B188.ruAt p xs c = .ru ↔ p = true ∧
      (c = 's' ∨ (c = 'ṣ' ∧ xs.reverse.take 4 = ['u', 'j', 'a', 's'])) := by
  unfold B188.ruAt
  split <;> simp_all

-- coverage: 8.2.66 | exactRu | Replace exactly the last s of a pada or the last ṣ of a pada ending in sajuṣ by tagged ru, preserving the entire preceding material
-- reading: 8.2.66 | exactRu | Kāśikā with Bālamanoramā on tadanta and final-segment substitution, before any competing operation on final s | Supplied visible ending in unaccented IAST and grammatical pada boundary, result after loss of the it marker | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.66.htm
theorem exactRu : RuleExact "8.2.66" ruRun Ru := by
  refine ⟨?_, ⟨⟨"saju".toList, 'ṣ', true, ("saju".toList, .ru)⟩, by decide⟩,
    ⟨⟨"ju".toList, 'ṣ', true, ("ju".toList, .ru)⟩, by decide⟩⟩
  intro q
  simp only [ruRun, Ru, Bool.and_eq_true, decide_eq_true_eq, ru_iff, end_iff,
    Prod.ext_iff, and_assoc]


/-- The last phone must be visible at this stage. In particular, the
externally conditioned vṛddhi cited in the Kāśikā on 8.3.15 does not
supply a visible r here. An across-site is a pada edge in saṃhitā.
A within-site has no pada boundary. Pause means avasāna. -/
structure VisargaQuery where
  body : List Char
  last : B191.Phone
  site : B191.Site
  result : List Char

/-- 8.3.15 alone sees the onset of locative plural su as an ordinary
s. B191 also implements the next restriction, so defer the special
status of this suffix to the separate refinement below. -/
private def phoneticSite : B191.Site → B191.Site
  | .locativeSu => .across .s
  | s => s

private def replaces (q : VisargaQuery) (atSite : B191.Site) : Bool :=
  q.last.isR && decide (B191.replaceLast q.last atSite = [.visarga]) &&
    decide (q.result = q.body ++ ['ḥ'])

def visargaRun (q : VisargaQuery) : Bool :=
  replaces q (phoneticSite q.site)

/-- The ten voiceless stops and the three sibilants. -/
def Hard (x : B191.Phone) : Prop :=
  (∃ place asp, x = .unvoiced place asp) ∨ x = .sh ∨ x = .ss ∨ x = .s

def Environment (s : B191.Site) : Prop :=
  s = .pause ∨ (∃ x, s = .across x ∧ Hard x) ∨ s = .locativeSu

def Visarga (q : VisargaQuery) : Prop :=
  (q.last = .r ∨ q.last = .ru) ∧ Environment q.site ∧ q.result = q.body ++ ['ḥ']

private theorem hard_iff (x : B191.Phone) : x.khar = true ↔ Hard x := by
  cases x <;> simp [Hard, B191.Phone.khar, B191.Phone.khay]

private theorem r_iff (x : B191.Phone) : x.isR = true ↔ x = .r ∨ x = .ru := by
  cases x <;> simp [B191.Phone.isR]

private theorem site_iff (x : B191.Phone) (s : B191.Site) (hl : x.isR = true) :
    B191.replaceLast x (phoneticSite s) = [.visarga] ↔ Environment s := by
  cases s with
  | pause => simp [Environment, phoneticSite, (B191.visargaAtBoundary x .s hl).1]
  | across t => simp [Environment, phoneticSite, (B191.visargaAtBoundary x t hl).2, hard_iff]
  | locativeSu => simp [Environment, phoneticSite, (B191.visargaAtBoundary x .s hl).2, hard_iff, Hard]
  | within t =>
    rcases (r_iff x).mp hl with rfl | rfl <;>
      simp [B191.replaceLast, B191.Phone.isR, B191.Site.permitsVisarga,
        phoneticSite, Environment, B191.ddha] <;> split <;> simp

-- coverage: 8.3.15 | exactVisarga | Replace the visible pada-final r of either origin by visarga at pause or before any khar in continuous speech
-- reading: 8.3.15 | exactVisarga | Kāśikā carrying r and pada, base prescription before the restriction of 8.3.16 and later visarga transformations | Current visible final phone, preceding text and boundary with following onset or pause, upstream visibility excludes asiddha r | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.15.htm
theorem exactVisarga : RuleExact "8.3.15" visargaRun Visarga := by
  refine ⟨?_, ⟨⟨['a'], .r, .across .sh, ['a','ḥ']⟩, by decide⟩,
    ⟨⟨['a'], .r, .within .sh, ['a','ḥ']⟩, by decide⟩⟩
  intro q
  simp only [visargaRun, replaces, Visarga, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc, ← r_iff]
  exact and_congr_right fun h => and_congr_left fun _ => site_iff _ _ h


/-- Restore the suffix information used by B191. The
[Kāśikā on 8.3.16](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.16.htm)
restricts 8.3.15 specifically before locative plural su. -/
def restrictedRun (q : VisargaQuery) : Bool := replaces q q.site

theorem restriction (q : VisargaQuery) :
    restrictedRun q = true ↔ visargaRun q = true ∧ (q.site = .locativeSu → q.last = .ru) := by
  cases h : q.site <;> simp [restrictedRun, visargaRun, h, phoneticSite]
  cases hl : q.last <;> simp [replaces, hl, B191.Phone.isR, B191.replaceLast,
    B191.Site.permitsVisarga, B191.Site.nextR, B191.Phone.khar, B191.ddha]

theorem ordinary (xs : List Char) :
    ruRun ⟨xs, 's', true, (xs, .ru)⟩ = true ∧
      visargaRun ⟨xs, .ru, .pause, xs ++ ['ḥ']⟩ = true := by
  rw [exactRu.iff_spec, exactVisarga.iff_spec]
  simp [Ru, Visarga, Environment]

/-- A successful two-step proof determines both the intermediate
form (including its origin) and the paused output. -/
theorem pausal_iff (xs : List Char) (mid : List Char × B191.Phone) (out : List Char) :
    (ruRun ⟨xs, 's', true, mid⟩ = true ∧
      visargaRun ⟨mid.1, mid.2, .pause, out⟩ = true) ↔
    mid = (xs, .ru) ∧ out = xs ++ ['ḥ'] := by
  constructor
  · rintro ⟨h, k⟩
    have ⟨_, _, he, hr⟩ := (exactRu.iff_spec _).mp h
    have hm : mid = (xs, .ru) := Prod.ext he hr
    subst mid
    exact ⟨rfl, ((exactVisarga.iff_spec _).mp k).2.2⟩
  · rintro ⟨rfl, rfl⟩
    exact ordinary xs

/-- The r guard rules out merely retaining a preexisting visarga.
A voiced onset likewise fails even for an authentic ru. -/
theorem controls (xs : List Char) :
    ruRun ⟨xs, 's', false, (xs, .ru)⟩ = false ∧
    visargaRun ⟨xs, .visarga, .pause, xs ++ ['ḥ']⟩ = false ∧
    visargaRun ⟨xs, .ru, .across (.voiced .velar false), xs ++ ['ḥ']⟩ = false := by
  exact ⟨rfl, rfl, rfl⟩

end Panini.Certified.Pause
