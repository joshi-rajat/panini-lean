import Panini.Whole.EchoPair
import Panini.Whole.Nominal
import Panini.Certified.RootChanges
import Panini.Certified.WordJoins
import Panini.Certified.AccentRemainders
import Panini.Certified.Declension
import Panini.Certified.Sandhi

/-!
# The two ways of giving without hardship, 8.1.13

Kāśikā on 8.1.13 gives the four instrumental forms before dadāti.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.13.htm
The transfer is of operations, with final stem accent overriding the
ordinary lowering on the second occurrence, as in Kāśikā and Nyāsa on 11.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.1.11.htm
For ṭā → ina, guṇa and the possible ṇ see the Kāśikā and Bālamanoramā
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.12.htm

The event and its giver, the alternative intended predications, the
lexical reading of the stem and the pre-copy pitch are inputs. A negative
predication about hardship is explicit. Silence about it never suffices.
We examine only the grant by 13 in the ordinary nonfeminine instrumental
singular of these examples, using the neuter short-a paradigm. The case
and number are fixed here. We neither infer them nor derive dadāti.
Output is the joined, unaccented IAST word. The transferred accent is
checked on the base and original external ṭā before its substitution.
No claim about sentence pitch, other grounds for doubling, or whether
an ordinary simplex is grammatical outside this grant.
-/

namespace Panini.Whole.EasyCopy

open Batch Certified
open Panini.Certified.Repetition

inductive Topic where
  | hardship | affection | comfort
  deriving DecidableEq

structure Reading where
  event : Nat
  person : Nat
  topic : Topic
  asserted : Bool
  deriving DecidableEq

structure Request where
  stem : String
  event : Nat
  giver : Nat
  readings : List Reading
  pitch : B183.Contour

inductive Route where
  | once | twice
  deriving DecidableEq

def Named (s : String) := s = "priya" ∨ s = "sukha"

def Intended (x : Request) :=
  ∃ r ∈ x.readings, r.event = x.event ∧ r.person = x.giver ∧
    r.topic = .hardship ∧ r.asserted = false

def Eligible (x : Request) := x.pitch.length = 3 ∧ Named x.stem ∧ Intended x

def expresses (x : Request) :=
  x.readings.contains ⟨x.event,x.giver,.hardship,false⟩

theorem meaning (x : Request) : expresses x = true ↔ Intended x := by
  rw [expresses,List.contains_iff_mem]
  constructor
  · exact fun h => ⟨_,h,rfl,rfl,rfl,rfl⟩
  · rintro ⟨⟨e,p,t,b⟩,m,h,k,u,v⟩
    change e = _ at h
    change p = _ at k
    change t = _ at u
    change b = _ at v
    subst e p t b
    exact m

def request (x : Request) : Nominal.Request := ⟨x.stem,.neuter,.instr,1⟩

def form (x : Request) (a : Nominal.Affixed) : Form :=
  {key := x.stem, ending := [a.suffix], tones := x.pitch}

def site (x : Request) (a : Nominal.Affixed) : Context :=
  {form := form x a, category := .sup, withoutDistress := expresses x}

def grant (x : Request) (a : Nominal.Affixed) (r : Result) := ease ⟨site x a,r⟩

theorem single_iff (x : Request) (a : Nominal.Affixed) :
    grant x a (single (form x a)) = true ↔ Named x.stem ∧ Intended x := by
  rw [grant,exactEase.iff_spec]
  exact ⟨fun h => ⟨h.1,(meaning x).mp h.2.1⟩,
    fun h => ⟨h.1,(meaning x).mpr h.2,.inl rfl⟩⟩

/-- The unadjusted pair, designation, default lowering and transferred
instructions can be challenged separately, before any material is lost. -/
def copyTest (x : Request) (a : Nominal.Affixed) (p : Echo.Pair) (w : List Work) :=
  let f := form x a
  Echo.valid ⟨13,f,[]⟩ f p &&
    later ⟨⟨8,1,13⟩,.whole,f,f,w⟩ &&
    grant x a {p.copies with work := w}

theorem copy_iff (x : Request) (a : Nominal.Affixed) (p : Echo.Pair) (w : List Work) :
    copyTest x a p w = true ↔
      (p = Echo.pair (form x a) ∧ w = asKarmadharaya) ∧ Named x.stem ∧ Intended x := by
  let f := form x a
  have echo : Echo.valid ⟨13,f,[]⟩ f p = true ↔ p = Echo.pair f := by
    rw [Echo.accepted,Echo.presentation]
    exact and_iff_right (show Echo.scope ⟨13,f,[]⟩ by change 2 ≤ 13 ∧ 13 ≤ 15; decide) |>.trans
      (and_iff_right List.mem_cons_self)
  have tasks : later ⟨⟨8,1,13⟩,.whole,f,f,w⟩ = true ↔ w = asKarmadharaya := by
    rw [exactLater.iff_spec]
    exact ⟨fun h => h.2.2.2.2,fun e =>
      ⟨⟨rfl,f,rfl,rfl⟩,rfl,rfl,.inr (.inl rfl),e⟩⟩
  dsimp only [f] at echo tasks
  simp only [copyTest,Bool.and_eq_true,echo,tasks,grant,exactEase.iff_spec]
  constructor
  · exact fun h => ⟨h.1,h.2.1,(meaning x).mp h.2.2.1⟩
  · rintro ⟨⟨rfl,rfl⟩,n,h⟩
    exact ⟨⟨rfl,rfl⟩,n,(meaning x).mpr h,.inr ((repeat_iff ..).mp rfl)⟩

def propose (x : Request) (a : Nominal.Affixed) : Route → Bool
  | .once => grant x a (single (form x a))
  | .twice => copyTest x a (Echo.pair (form x a)) asKarmadharaya

theorem proposal (x : Request) (a : Nominal.Affixed) (r : Route) :
    propose x a r = true ↔ Named x.stem ∧ Intended x := by
  cases r
  · exact single_iff x a
  · exact (copy_iff ..).trans (and_iff_right ⟨rfl,rfl⟩)

/-! The following are the donor operations at the transferred site.
The second ending stays external. The first member is nonfeminine,
so there is no feminine stem to replace under 6.3.42. -/

def internal : RootChanges.Internal := ⟨.sup .third .sg,.pratipadika,.luk⟩

def masculineQuery (s : String) : WordJoins.FQuery :=
  ⟨{form := s, feminine := false, masculine := [(0,s)], site := .member .karmadharaya},s⟩

theorem first_member (s : String) :
    RootChanges.internalSpec internal ∧
    ¬ RootChanges.internalSpec {internal with within := .external} ∧
    ¬ WordJoins.Reaffirm (masculineQuery s) := by
  rw [← RootChanges.exactInternal.iff_spec,← RootChanges.exactInternal.iff_spec,
    ← WordJoins.exactReaffirm.iff_spec]
  exact ⟨rfl,Bool.false_ne_true,Bool.false_ne_true⟩

/-- SLP1 for this two-entry domain. The two vowels of each stem
precede one vowel of the outer ending, represented here by A. -/
def slp (s : String) := if s = "sukha" then "suKa" else s

def model (s : String) (p : B132.Pattern) : AccentRemainders.Samasa :=
  ⟨⟨{base := slp s ++ slp s, ending := "A", caseNo := 3},p⟩,.elsewhere,slp s,[]⟩

def pitch (s : String) := B132.acute (B132.nuclei (slp s ++ slp s) - 1) 1

theorem peak {s : String} (n : Named s) (p : B132.Pattern) :
    AccentRemainders.compound (model s p) = true ↔ p = B132.acute 3 1 := by
  rw [AccentRemainders.exactCompound.iff_spec]
  have k : B132.nuclei (slp s ++ slp s) = 4 := by rcases n with rfl|rfl <;> rfl
  simp only [AccentRemainders.Compound,model,AccentBases.BeforeSuffix,AccentBases.Peak,
    AccentBases.size,k]
  change (_ ∧ 4 ≠ 0 ∧ 3 < 5 ∧ p = B132.acute 3 1) ↔ _
  exact (and_iff_right (.inr trivial)).trans
    ((and_iff_right (by decide)).trans (and_iff_right (by decide)))

def transfer (s : String) :=
  RootChanges.internalLuk internal &&
    !WordJoins.masculine WordJoins.reaffirm (masculineQuery s) &&
    AccentRemainders.compound (model s (pitch s))

theorem transferred {s : String} (n : Named s) : transfer s = true := by
  rw [transfer,Bool.and_eq_true,Bool.and_eq_true,peak n]
  refine ⟨⟨rfl,rfl⟩,?_⟩
  rcases n with rfl|rfl <;> rfl

/-- Only one affix is carried to resolution. The 8.1.11 route has
lost the first ṭā, so only the first full stem precedes the right
member. The base field omits the final short a of that member. -/
def feed (x : Request) (a : Nominal.Affixed) : Route → Nominal.Affixed
  | .once => a
  | .twice => {a with base := (form x a).key ++ a.base}

def oblique (b : String) : Declension.ShortA.Query :=
  ⟨(b ++ "a").data,none,.ins,.sg,.replace "ina"⟩

def contact : Sandhi.Window :=
  ⟨Sandhi.basic .a,Sandhi.basic .i,true,[Sandhi.basic .e]⟩

def boundary (b : String) :=
  Declension.ShortA.run .triple (oblique b) && Sandhi.basicGuna contact

theorem junction (b : String) : boundary b = true := by
  rw [boundary,Bool.and_eq_true,Declension.orderedObliques.iff_spec]
  exact ⟨⟨⟨b.data,rfl⟩,rfl,.inl ⟨rfl,rfl⟩⟩,rfl⟩

def permit (x : Request) (a : Nominal.Affixed) (r : Route) :=
  decide (x.pitch.length = 3) && propose x a r &&
    (r == .once || transfer x.stem) && boundary (feed x a r).base

theorem permit_iff (x : Request) (a : Nominal.Affixed) (r : Route) :
    permit x a r = true ↔ Eligible x := by
  simp only [permit,Bool.and_eq_true,decide_eq_true_eq,proposal,junction,and_true]
  exact ⟨And.left,fun h => ⟨h,by simp [transferred h.2.1]⟩⟩

def branches (x : Request) (a : Nominal.Affixed) : List (Route × String) :=
  ([Route.once,.twice].filter (permit x a)).flatMap fun r =>
    ((Nominal.suffixes false).outputs (feed x a r)).map (fun w => (r,w))

def run (x : Request) :=
  (Nominal.attachment.run (request x)).flatMap fun j => branches x j.2

def body (s : String) := String.mk s.data.dropLast

def live (b : String) : Nominal.Affixed := ⟨b,.neuter,.instr,.sg,"ṭā"⟩

theorem parse {s : String} (h : Named s) :
    Integration.Retroflex.base? s = some (body s) := by
  rcases h with rfl|rfl <;> rfl

theorem affix (x : Request) (h : Named x.stem) :
    Nominal.attachment.run (request x) =
      [(Nominal.cellIndex .instr .sg,live (body x.stem))] := by
  change (Nominal.produce (request x)).toList = _
  rw [Nominal.selected,show Integration.Retroflex.base? (request x).stem =
    some (body x.stem) from parse h]
  rfl

def nasal (b : String) := b ++ (if Nominal.scan b then "eṇa" else "ena")

theorem continuation (b : String) :
    (Nominal.suffixes false).outputs (live b) = [nasal b] := by
  rw [Nominal.suffixes,Pass.outputs_chain,Nominal.resolve_outputs _ _ rfl]
  change (Nominal.spellings ⟨b,"ena"⟩).map Prod.snd ++ [] = _
  simp only [List.append_nil,Nominal.spellings,nasal]
  cases Nominal.scan b <;> rfl

def readings (s : String) :=
  [(Route.once,nasal (body s)),(.twice,nasal (s ++ body s))]

theorem both (x : Request) (h : Eligible x) : run x = readings x.stem := by
  have ok (a : Nominal.Affixed) (r : Route) := (permit_iff x a r).mpr h
  rw [run,affix x h.2.1]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,branches,List.filter_cons,
    ok,if_true,List.filter_nil]
  change ((Nominal.suffixes false).outputs (live (body x.stem))).map _ ++
    ((Nominal.suffixes false).outputs (live (x.stem ++ body x.stem))).map _ = _
  rw [continuation,continuation]
  rfl

theorem blocked (x : Request) (h : ¬ Eligible x) : run x = [] := by
  have off (a : Nominal.Affixed) (r : Route) : permit x a r = false :=
    Bool.eq_false_iff.mpr (fun e => h ((permit_iff ..).mp e))
  simp [run,branches,off]

/-! Independent surface evidence uses the existence of a same-word
trigger followed by transparent material. No enumerator, copied word
table or implementation scan occurs in the statement of the evidence. -/

def Ending (b w : String) :=
  (Integration.Retroflex.Live b ∧ w = b ++ "eṇa") ∨
  (¬ Integration.Retroflex.Live b ∧ w = b ++ "ena")

def Evidence (x : Request) (r : Route) (w : String) :=
  Eligible x ∧ ∃ b, Nominal.BaseOf x.stem b ∧
    ((r = .once ∧ Ending b w) ∨ (r = .twice ∧ Ending (x.stem ++ b) w))

theorem ending_iff (b w : String) : Ending b w ↔ w = nasal b := by
  rw [Ending,← Nominal.scan_iff,nasal]
  cases Nominal.scan b <;> simp

theorem sound_complete (x : Request) (r : Route) (w : String) :
    (r,w) ∈ run x ↔ Evidence x r w := by
  by_cases h : Eligible x
  · have b (z : String) : Nominal.BaseOf x.stem z ↔ z = body x.stem := by
      rw [← Nominal.parse_iff,parse h.2.1,Option.some.injEq,eq_comm]
    rw [both x h]
    cases r <;> simp [Evidence,h,b,ending_iff,readings]
  · simp [blocked x h,Evidence,h]

/-- Termination uses one finite membership test on the readings, one
attachment pass, two possible branch positions and one nonrecursive
nominal continuation per survivor. Even repeated semantic witnesses
do not multiply derivations. -/
theorem bound (x : Request) :
    (run x).length ≤ 2 ∧ ((run x).length = 2 ↔ Eligible x) ∧
    ((run x).map Prod.snd).Nodup := by
  by_cases h : Eligible x
  · rw [both x h]
    have ne : nasal (body x.stem) ≠ nasal (x.stem ++ body x.stem) := by
      rcases h.2.1 with e|e <;> rw [e] <;> decide
    simp [readings,h,ne]
  · simp [blocked x h,h]

def grammar : Pass Request Route String where
  accepts := Eligible
  allows := Evidence
  run := run
  checked := sound_complete
  progress x := by
    constructor
    · intro h
      exact ⟨.once,_,(sound_complete ..).mp (by rw [both x h]; exact List.mem_cons_self)⟩
    · exact fun ⟨_,_,h,_⟩ => h

def giving (s : String) : Request :=
  ⟨s,12,7,[⟨12,7,.hardship,false⟩],[.udatta,.anudatta,.anudatta]⟩

theorem examples :
    grammar.outputs (giving "priya") = ["priyeṇa","priyapriyeṇa"] ∧
    grammar.outputs (giving "sukha") = ["sukhena","sukhasukhena"] := by
  change (run _).map Prod.snd = _ ∧ (run _).map Prod.snd = _
  rw [both _ ⟨rfl,.inl rfl, (meaning _).mp rfl⟩,
      both _ ⟨rfl,.inr rfl, (meaning _).mp rfl⟩]
  exact ⟨rfl,rfl⟩

theorem controls :
    let x := giving "priya"
    let y := giving "sukha"
    run {x with readings := []} = [] ∧
    run {x with readings := [⟨12,7,.affection,true⟩]} = [] ∧
    run {y with readings := [⟨12,7,.comfort,true⟩]} = [] ∧
    run {y with readings := [⟨12,7,.hardship,true⟩]} = [] ∧
    run {x with giver := 2} = [] ∧ run {y with event := 3} = [] ∧
    run {x with pitch := [.udatta]} = [] ∧ run (giving "rāma") = [] := by
  dsimp only
  refine ⟨blocked _ ?_,blocked _ ?_,blocked _ ?_,blocked _ ?_,
    blocked _ ?_,blocked _ ?_,blocked _ ?_,blocked _ ?_⟩
  all_goals rw [Eligible,← meaning]; unfold Named; decide

theorem inadmissible :
    let x := giving "priya"
    let a := live "priy"
    let p := Echo.pair (form x a)
    copyTest x a p asBahuvrihi = false ∧
    copyTest x a {p with lower := x.pitch} asKarmadharaya = false ∧
    (Route.twice,"priyeṇapriyeṇa") ∉ run x ∧
    (Route.twice,"priyapriyena") ∉ run x ∧
    (Route.twice,"priyasukhena") ∉ run x := by
  dsimp only
  rw [both _ ⟨rfl,.inl rfl,(meaning _).mp rfl⟩]
  decide

end Panini.Whole.EasyCopy
