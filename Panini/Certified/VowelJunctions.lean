import Panini.RuleExact
import Panini.Catalog
import Panini.Certified.Sandhi
import Panini.Certified.Hiatus
import Panini.Batch.B127

/-!
# Single replacements and their exceptions at a Sanskrit junction

The numbers here are those of the pinned sūtras. The source is the
Kāśikā, Puṣpā edition, https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/ .
With the other linked commentaries we identify sūtras by wording
because some editions count differently.

The result is local to one instruction. A grant can be examined before
a subsequent prohibition, and withholding a particular change leaves
the input accessible to other rules. Alternatives to making a change
refer to this same stage. The connected field gives saṃhitā of the
relevant neighbours. Results suppress unaffected context, accent and
nasality unless specifically represented. Phonological inputs and
morphological provenance are those independently visible to the rule.
-/

namespace Panini.Certified.VowelJunctions

section Cases
open Sandhi (Letter Window basic aa ii uu rr ac Ac long Long longKey Ak Family)

/-- Sup identity survives substitution. In particular śī for dual au
continues to count in the appropriate case, with its actual ī onset. -/
inductive CaseForm where
  | su | au | jas | am | aut | shas | other
  deriving DecidableEq

structure CaseSite where
  ending : CaseForm
  w : Window
  vedic : Bool := false

def firstTwo (e : CaseForm) := e != .other
def FirstTwo (e : CaseForm) :=
  (e = .su ∨ e = .au ∨ e = .jas) ∨ (e = .am ∨ e = .aut ∨ e = .shas)

def ic (x : Letter) := x.base.any (decode .i 4).contains
def Ic (x : Letter) := ∃ vowel, x.base = some vowel ∧
  vowel ∈ [Sound.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au]

private theorem icIff (x : Letter) : ic x = true ↔ Ic x := by
  have e : decode .i 4 = [.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au] := by decide
  unfold ic Ic
  cases x.base <;> simp [e]

private theorem acIff (x : Letter) : ac x = true ↔ Ac x := by
  cases x with
  | ordinary p =>
    cases p with
    | p sym => cases sym <;> simp [Ac] <;> decide
    | _ => simp [Ac] <;> decide
  | pluta sym => cases sym <;> simp [Ac] <;> decide
  | accessory => simp [Ac] <;> decide

private theorem longIff (x : Letter) : long x = true ↔ Long x := by
  cases x with
  | ordinary p =>
    cases p with
    | p sym => cases sym <;> decide
    | _ => decide
  | pluta sym => cases sym <;> decide
  | accessory => decide

private theorem akIff (x : Letter) : (longKey x).isSome = true ↔ Ak x := by
  unfold longKey Ak
  cases x.base with
  | none => decide
  | some sym => cases sym <;> decide

private theorem familyIff (x z : Letter) : longKey x = some z ↔ Family x z := by
  unfold longKey Family
  cases x.base with
  | none => simp
  | some sym => cases sym <;> simp <;> exact eq_comm

def site (q : CaseSite) :=
  q.w.connected && firstTwo q.ending && (longKey q.w.x).isSome && ac q.w.y

def Site (q : CaseSite) :=
  q.w.connected = true ∧ FirstTwo q.ending ∧ Ak q.w.x ∧ Ac q.w.y

private theorem siteIff (q : CaseSite) : site q = true ↔ Site q := by
  have h (e : CaseForm) : firstTwo e = true ↔ FirstTwo e := by cases e <;> simp [firstTwo,FirstTwo]
  simp [site,Site,h,akIff,acIff,and_assoc]

def merge (w : Window) := ((longKey w.x).toList.map fun z => [z]).contains w.out
def Merged (w : Window) := ∃ z, Family w.x z ∧ w.out = [z]

private theorem mergeIff (w : Window) : merge w = true ↔ Merged w := by
  simp [merge,Merged,← familyIff,eq_comm (b := w.out)]

def contraction (q : CaseSite) := site q && merge q.w

-- coverage: 6.1.102 | exactDirect | Give one long substitute of the left ak class when a nominative or accusative ending begins in a vowel.
-- reading: 6.1.102 | exactDirect | Kāśikā general proposal before 104–107, preserving the liquid class under the reading of 101 | Sup identity, saṃhitā, currently exposed sounds and proposed pair replacement | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactDirect : RuleExact "6.1.102" contraction (fun q => Site q ∧ Merged q.w) := by
  constructor
  · intro q
    simp only [contraction,Bool.and_eq_true,siteIff,mergeIff]
  · exact ⟨⟨.au,⟨basic .i,basic .au,true,[ii]⟩,false⟩,by decide⟩
  · exact ⟨⟨.au,⟨basic .i,basic .au,true,[basic .au]⟩,false⟩,by decide⟩

/-- The prior edit records the source pair and its result. An unrelated
long vowel, even one from savarṇadīrgha, does not have this provenance.
Masculinity is grammatical gender, including agreement after lup. -/
inductive History where
  | purva | homogeneous | other
  deriving DecidableEq
inductive Gender where
  | masculine | feminine | neuter
  deriving DecidableEq

structure FinalS where
  prior : CaseSite
  history : History
  gender : Gender
  endingTail : List Letter
  result : List Letter

def changeS (q : FinalS) :=
  q.history == .purva && contraction q.prior && q.prior.ending == .shas &&
  q.gender == .masculine && q.endingTail == [basic .s] &&
  q.result == q.prior.w.out ++ [basic .n]

def FinalN (q : FinalS) :=
  q.history = .purva ∧ Site q.prior ∧ q.prior.ending = .shas ∧
  q.gender = .masculine ∧ q.endingTail = [basic .s] ∧
  ∃ z, Family q.prior.w.x z ∧ q.prior.w.out = [z] ∧ q.result = [z,basic .n]

def vrksan : FinalS :=
  ⟨⟨.shas,⟨basic .a,basic .a,true,[aa]⟩,false⟩,.purva,.masculine,[basic .s],[aa,basic .n]⟩

-- coverage: 6.1.103 | exactFinalN | Change s of śas to n immediately after the previous long coalescence only in grammatical masculine.
-- reading: 6.1.103 | exactFinalN | Kāśikā takes tasmāt as the particular pūrvasavarṇa result, distinguishing the grammatical feminine even for a male referent | Prior proposed merger with its provenance, effective gender and residual ending | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactFinalN : RuleExact "6.1.103" changeS FinalN := by
  constructor
  · intro q
    simp only [changeS,FinalN,Bool.and_eq_true,beq_iff_eq,exactDirect.iff_spec,Merged,and_assoc]
    constructor
    · rintro ⟨a,b,⟨z,h,e⟩,c,d,f,g⟩
      exact ⟨a,b,c,d,f,z,h,e,by rw [g,e]; rfl⟩
    · rintro ⟨a,b,c,d,f,z,h,e,g⟩
      exact ⟨a,b,⟨z,h,e⟩,c,d,f,by rw [g,e]; rfl⟩
  · exact ⟨vrksan,by decide⟩
  · exact ⟨{vrksan with history := .homogeneous},by decide⟩

def preserve (w : Window) := w.out == w.same
def intact (w : Window) := w.out = [w.x,w.y]

def noA (q : CaseSite) :=
  site q && q.w.x.base == some .a && ic q.w.y && preserve q.w

def NoA (q : CaseSite) :=
  Site q ∧ q.w.x.base = some .a ∧ Ic q.w.y ∧ intact q.w

-- coverage: 6.1.104 | exactNoA | Bar the 102 contraction after a or ā before an ic onset, leaving both positions for other rules.
-- reading: 6.1.104 | exactNoA | Kāśikā includes the ī of substituted dual śī and the au endings | Actual onset, case history and contact under 102 before subsequent grade | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactNoA : RuleExact "6.1.104" noA NoA := by
  constructor
  · intro q
    simp [noA,NoA,siteIff,icIff,preserve,Window.same,intact,and_assoc]
  · exact ⟨⟨.au,⟨aa,ii,true,[aa,ii]⟩,false⟩,by decide⟩
  · exact ⟨⟨.au,⟨basic .i,basic .au,true,[basic .i,basic .au]⟩,false⟩,by decide⟩

def afterLong (q : CaseSite) :=
  site q && long q.w.x && (q.ending == .jas || ic q.w.y)
def AfterLong (q : CaseSite) :=
  Site q ∧ Long q.w.x ∧ (q.ending = .jas ∨ Ic q.w.y)

private theorem afterLongIff (q : CaseSite) : afterLong q = true ↔ AfterLong q := by
  simp [afterLong,AfterLong,siteIff,icIff,longIff,and_assoc]

def noLong (q : CaseSite) := afterLong q && preserve q.w

-- coverage: 6.1.105 | exactNoLong | Withhold the first-two-case merger after a long vowel before jas or ic.
-- reading: 6.1.105 | exactNoLong | Kāśikā retains ic, adds jas and replaces the a condition by length, prior to 106 | Contact, actual quantity and case-affix identity | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactNoLong : RuleExact "6.1.105" noLong (fun q => AfterLong q ∧ intact q.w) := by
  constructor
  · intro q
    simp [noLong,afterLongIff,preserve,Window.same,intact]
  · exact ⟨⟨.jas,⟨ii,basic .a,true,[ii,basic .a]⟩,false⟩,by decide⟩
  · exact ⟨⟨.shas,⟨ii,basic .a,true,[ii,basic .a]⟩,false⟩,by decide⟩

def verseLong (q : CaseSite) := q.vedic && afterLong q && (preserve q.w || merge q.w)
def VerseLong (q : CaseSite) := q.vedic = true ∧ AfterLong q ∧ (intact q.w ∨ Merged q.w)

-- coverage: 6.1.106 | exactVerseLong | In Vedic usage make the long-vowel prohibition of 105 optional for jas or ic.
-- reading: 6.1.106 | exactVerseLong | Kāśikā local alternation of applying 105 and restoring 102, before an independent bar such as 104 | Register and complete contact under 105, prior to later substitutions on the unmerged branch | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactVerseLong : RuleExact "6.1.106" verseLong VerseLong := by
  constructor
  · intro q
    simp only [verseLong,VerseLong,afterLongIff,preserve,Window.same,intact,mergeIff,
      Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,and_assoc]
  · exact ⟨⟨.aut,⟨ii,basic .au,true,[ii]⟩,true⟩,by decide⟩
  · exact ⟨⟨.aut,⟨ii,basic .au,true,[ii]⟩,false⟩,by decide⟩

def oblique (q : Sandhi.Nominal) :=
  Sandhi.test q.w ([Sandhi.Sup.ngasi,.ngas].contains q.ending &&
    q.w.x == basic .«ṛ» && q.w.y == basic .a) [[basic .u,basic .r]]

def Oblique (q : Sandhi.Nominal) :=
  q.w.connected = true ∧ (q.ending = .ngasi ∨ q.ending = .ngas) ∧
  q.w.x = basic .«ṛ» ∧ q.w.y = basic .a ∧ q.w.out = [basic .u,basic .r]

-- coverage: 6.1.111 | exactOblique | Merge final short ṛ and the short a of ṅasi or ṅas into short u accompanied by r.
-- reading: 6.1.111 | exactOblique | Kāśikā carries both endings and at, with 1.1.51 applied before later s loss. Nyāsa excludes long ṝ | Exposed nominal vowel and ending onset in saṃhitā, s outside the pair | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactOblique : RuleExact "6.1.111" oblique Oblique := by
  constructor
  · intro q
    simp [oblique,Oblique,Sandhi.test,and_assoc]
  · exact ⟨⟨⟨basic .«ṛ»,basic .a,true,[basic .u,basic .r]⟩,.ngasi,false⟩,by decide⟩
  · exact ⟨⟨⟨rr,basic .a,true,[basic .u,basic .r]⟩,.ngas,false⟩,by decide⟩
end Cases


section WordJunctions
open Hiatus (Verse go Go ava Edit Intervening Sut beforeK insertion transparent lit)
open Batch.B126 (Phone Form)

/-! For 123 we follow the Kāśikā in treating Sphoṭāyana's name as
honorific. Lexical gavākṣa is singled out by its compound analysis.
The accent of the substitute is recorded at nomination time, before
any other recasting of compound accent. Indra has an independent
obligatory instruction in 124. -/
inductive Construction where
  | lexicalGavaksa | otherCompound | separate
  deriving DecidableEq

structure Cow where
  site : Verse
  use : Construction

def forced (q : Cow) :=
  (q.use == .lexicalGavaksa && q.site.right == "akṣa") || q.site.right == "indra"

def avang (q : Cow) :=
  let v := q.site
  Hiatus.test v.c (v.padaEnd && go v && Hiatus.ac v.c.y)
    (.replace (ava ++ [v.c.y]) :: if forced q then [] else [.release v.c.x v.c.y])

def CowRule (q : Cow) :=
  q.site.c.connected = true ∧ q.site.padaEnd = true ∧ Go q.site ∧ Hiatus.Vowel q.site.c.y ∧
  (q.site.c.out = .replace [{value := some (.p .a),tone := .high},lit .v,
    {value := some (.p .a),tone := .low},q.site.c.y] ∨
   ((¬(q.use = .lexicalGavaksa ∧ q.site.right = "akṣa") ∧ q.site.right ≠ "indra") ∧
    Hiatus.release q.site.c))

def goAgra : Cow := ⟨{left := "go",right := "agra", c := {x := lit .o,y := lit .a,out := .release (lit .o) (lit .a)}},.otherCompound⟩

private theorem vowelIff (x : Hiatus.Letter) : Hiatus.ac x = true ↔ Hiatus.Vowel x := by
  have h : decode .a 4 = [.a,.i,.u,.«ṛ»,.«ḷ»,.e,.o,.ai,.au] := by decide
  cases v : x.value <;> simp [Hiatus.ac,Hiatus.base,Hiatus.Vowel,v,h]

-- coverage: 6.1.123 | exactCow | Give initial-accented ava for o of go before any vowel, optionally outside gavākṣa and the Indra exception of 124.
-- reading: 6.1.123 | exactCow | Kāśikā vyavasthitavibhāṣā composed with mandatory 124. Release permits the ordinary sandhi decision | Pada edge, lexical identity on both sides, compound reading and contact with accent | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactCow : RuleExact "6.1.123" avang CowRule := by
  constructor
  · intro q
    have h : forced q = false ↔ ¬(q.use = .lexicalGavaksa ∧ q.site.right = "akṣa") ∧
        q.site.right ≠ "indra" := by simp [forced,← Bool.not_eq_true]
    simp only [CowRule,← h]
    cases he : forced q <;>
      simp [avang,Hiatus.test_iff,vowelIff,go,Go,ava,lit,Hiatus.release,
        and_assoc,he]
  · exact ⟨goAgra,by decide⟩
  · exact ⟨⟨{goAgra.site with right := "akṣa"},.lexicalGavaksa⟩,by decide⟩

/-- The metrical analysis gives the target and two complete scansion
traces, including subsequent sandhi with and without the loss. A unit
is one syllable with its weight. This reading of pādapūraṇa is syllabic
completion, and extends to a śloka quarter. Neither treatment of the
remaining vowel pair nor construction of a metrical template belongs to
the s-deletion itself. -/
inductive Weight where | light | heavy
  deriving DecidableEq

structure Meter where
  pronoun : Hiatus.Pronoun
  target : Nat
  retained : List Weight
  deleted : List Weight

def fill (q : Meter) :=
  let p := q.pronoun
  Hiatus.test p.c (p.source == "tad" && p.host == [.p .s,.p .a] &&
    p.owner == p.numberOf && p.ending == .su && p.c.x.value == some (.p .s) &&
    Hiatus.ac p.c.y && q.deleted.length == q.target && q.retained.length != q.target)
    [.replace [p.c.y]]

def Fills (q : Meter) :=
  let p := q.pronoun
  p.c.connected = true ∧ p.source = "tad" ∧ p.host = [.p .s,.p .a] ∧
  p.owner = p.numberOf ∧ p.ending = .su ∧ p.c.x.value = some (.p .s) ∧
  Hiatus.Vowel p.c.y ∧ q.target = q.deleted.length ∧ q.target ≠ q.retained.length ∧
  p.c.out = .replace [p.c.y]

def line : Meter :=
  ⟨⟨{x := lit .s,y := lit .e,out := .replace [lit .e]},"tad",[.p .s,.p .a],1,1,.su,false⟩,
    8,[.light,.heavy,.light,.heavy,.light,.light,.heavy,.heavy,.light],
      [.heavy,.light,.heavy,.light,.light,.heavy,.heavy,.light]⟩

-- coverage: 6.1.134 | exactMeter | Delete su of sas before a vowel provided that deletion alone achieves the target syllable count.
-- reading: 6.1.134 | exactMeter | Kāśikā broader pāda reading includes śloka, Laghu Kaumudī requires completion specifically by deletion | Current demonstrative and ending, sounds in saṃhitā, target and two independent complete syllabifications | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactMeter : RuleExact "6.1.134" fill Fills := by
  constructor
  · intro q
    simp [fill,Fills,Hiatus.test_iff,vowelIff,and_assoc,eq_comm (b := q.target)]
  · exact ⟨line,by decide⟩
  · exact ⟨{line with retained := line.deleted},by decide⟩

/-!
## Placement of suṭ
A downstream prescription supplies its own lexical and semantic
conditions and designates the k locus. This heading places the
independent augment immediately before it. The index is independent
of the neighbours, and the new s retains its marker history here.
A special nipātana can modify the default. Rule 136 extends the
preverb-root construction across aṭ or the copy, not an arbitrary
intervening constituent.
-/
inductive Owner where
  | detached | left | right
  deriving DecidableEq

structure Placement where
  source : Catalog.Ref
  site : Sut
  marker : Sound
  belongs : Owner

def inScope (r : Catalog.Ref) :=
  r.a == 6 && r.p == 1 && decide (135 < r.n) && decide (r.n ≤ 157)

def place (q : Placement) :=
  inScope q.source && q.site.connected && q.marker == .«ṭ» && q.belongs == .detached &&
  q.site.root.head? == some (.p .k) && insertion q.site

def Placed (q : Placement) :=
  q.source.a = 6 ∧ q.source.p = 1 ∧ 136 ≤ q.source.n ∧ q.source.n < 158 ∧
  q.site.connected = true ∧ q.marker = .«ṭ» ∧ q.belongs = .detached ∧
  ∃ tail, q.site.root = .p .k :: tail ∧
    q.site.pos = q.site.pre.length + (q.site.gap.flatMap Intervening.sounds).length ∧
    q.site.out = q.site.pre ++ q.site.gap.flatMap Intervening.sounds ++ [.p .s,.p .k] ++ tail

def prepared : Placement :=
  ⟨⟨6,1,137⟩,{preverb := some "sam",pre := [.p .s,.p .a,.p .m],verb := .karoti, root := [.p .k,.p .«ṛ»],senses := [.ornament],pos := 3, out := [.p .s,.p .a,.p .m,.p .s,.p .k,.p .«ṛ»]},.«ṭ»,.detached⟩

-- coverage: 6.1.135 | exactPlacement | Scope default suṭ across the rest of the section through 157, inserting independent s directly before the designated k.
-- reading: 6.1.135 | exactPlacement | Kāśikā adhikāra with abhaktatva, default placement before any special nipātana | Source and k locus of a downstream proposal, pre-existing material, marker, ownership, position and sounds | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactPlacement : RuleExact "6.1.135" place Placed := by
  constructor
  · intro q
    have lo : 135 < q.source.n ↔ 136 ≤ q.source.n := by omega
    have hi : q.source.n ≤ 157 ↔ q.source.n < 158 := by omega
    cases e : q.site.root with
    | nil => simp [place,Placed,e]
    | cons first rest =>
      by_cases h : first = .p .k
      · subst first
        simp [place,Placed,inScope,lo,hi,e,insertion,beforeK,and_assoc,eq_comm (b := q.site.out),eq_comm (b := q.site.pos)]
      · simp [place,Placed,e,h]
  · exact ⟨prepared,by decide⟩
  · exact ⟨{prepared with belongs := .right},by decide⟩

def intervene (q : Placement) :=
  place q && q.site.preverb.isSome && !q.site.gap.isEmpty && q.site.gap.all transparent

def InterveningAllowed (q : Placement) :=
  Placed q ∧ (∃ p, q.site.preverb = some p) ∧ q.site.gap ≠ [] ∧
    ∀ g ∈ q.site.gap, g = .augA ∨ ∃ ys, g = .redup ys

def past : Placement :=
  {prepared with site := {prepared.site with gap := [.augA],pos := 4, out := [.p .s,.p .a,.p .m,.p .a,.p .s,.p .k,.p .«ṛ»]}}

-- coverage: 6.1.136 | exactGap | Extend suṭ placement past intervening aṭ or abhyāsa, preserving their sounds before the augment.
-- reading: 6.1.136 | exactGap | Kāśikā evaluates the intervening case after augmentation or copying. The adjacent case already has 135 | Independent preverb construction, typed gap history and proposed placement with all sounds | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactGap : RuleExact "6.1.136" intervene InterveningAllowed := by
  constructor
  · intro q
    have tr (g : Intervening) : transparent g = true ↔ g = .augA ∨ ∃ ys, g = .redup ys := by
      cases g <;> simp [transparent]
    simp [intervene,InterveningAllowed,exactPlacement.iff_spec,Option.isSome_iff_exists,tr,and_assoc]
  · exact ⟨past,by decide⟩
  · exact ⟨{past with site := {past.site with gap := [.other [.p .a]]}},by decide⟩
end WordJunctions


section Sounds
open Sandhi (Letter basic ac Ac)

/-! Take the anekāc qualification of 98 in the Kāśikā. For 99 the
grammatically repeated unit is the imitation, while a direct imitation
of the whole repeated noise counts as one word under 98. For 100 we
operate on the two identical copies made before ṭi deletion, in the
domain of ḍāc under 5.4.57. Results retain the particle or the second
copy but leave the marker-bearing ḍāc outside the contact. In particular
paṭatpaṭa + iti is shown before further guṇa or t voicing.
-/
inductive Noise where
  | articulate | singleImitation | repeatedImitation
  deriving DecidableEq
inductive After where
  | iti | dac | other
  deriving DecidableEq

structure Echo where
  kind : Noise
  head : List Letter
  penult : Letter
  final : Letter
  following : After
  connected : Bool
  out : List Letter

def Echo.word (q : Echo) := q.head ++ [q.penult,q.final]
def iti := [basic .i,basic .t,basic .i]

def atEnd (q : Echo) :=
  q.connected && q.penult == basic .a && q.final == basic .t && q.head.any ac

def Multivocal (q : Echo) :=
  q.connected = true ∧ q.penult = basic .a ∧ q.final = basic .t ∧
    ∃ x ∈ q.head, Ac x

private theorem atEndIff (q : Echo) : atEnd q = true ↔ Multivocal q := by
  simp [atEnd,Multivocal,List.any_eq_true,acIff,and_assoc]

def imitate (q : Echo) :=
  q.kind == .singleImitation && q.following == .iti && atEnd q &&
    q.out == q.word.dropLast.dropLast ++ iti

def SimpleEcho (q : Echo) :=
  q.kind = .singleImitation ∧ q.following = .iti ∧ Multivocal q ∧ q.out = q.head ++ iti

def patat : Echo :=
  ⟨.singleImitation,[basic .p,basic .a,basic .«ṭ»],basic .a,basic .t,.iti,true,
    [basic .p,basic .a,basic .«ṭ»] ++ iti⟩

private theorem loseAt (q : Echo) : q.word.dropLast.dropLast = q.head := by
  rw [Echo.word,show [q.penult,q.final] = [q.penult] ++ [q.final] from rfl,← List.append_assoc]
  simp

-- coverage: 6.1.98 | exactEcho | Fuse the whole final at of a multivocalic imitation of an indistinct noise with i of iti, yielding the latter.
-- reading: 6.1.98 | exactEcho | Kāśikā with the anekāc qualification and grammatical amreḍita reserved to 99 | Segmented sound imitation, derivation by repetition or direct mimicry, particle and contact | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactEcho : RuleExact "6.1.98" imitate SimpleEcho := by
  constructor
  · intro q
    simp [imitate,SimpleEcho,atEndIff,loseAt,and_assoc]
  · exact ⟨patat,by decide⟩
  · exact ⟨{patat with head := [basic .«ś»,basic .r],out := [basic .«ś»,basic .r] ++ iti},by decide⟩

def repeatIti (q : Echo) :=
  q.kind == .repeatedImitation && q.following == .iti && atEnd q &&
    ([q.word,q.word.dropLast].map (fun last => q.word ++ last ++ iti)).contains q.out

def RepeatedIti (q : Echo) :=
  q.kind = .repeatedImitation ∧ q.following = .iti ∧ Multivocal q ∧
   (q.out = q.word ++ q.word ++ iti ∨ q.out = q.word ++ q.head ++ [basic .a] ++ iti)

private theorem loseT (q : Echo) : q.word.dropLast = q.head ++ [q.penult] := by
  rw [Echo.word,show [q.penult,q.final] = [q.penult] ++ [q.final] from rfl,← List.append_assoc]
  simp

-- coverage: 6.1.99 | exactRepeatIti | Bar absorption of the whole at in a repeated imitation, allowing only final t to merge optionally with i.
-- reading: 6.1.99 | exactRepeatIti | Kāśikā distinguishes the 8.1.4 repetition from an imitation of the entire sequence | Grammatical doubling, imitation unit, particle and contact before subsequent guṇa or final voicing | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactRepeatIti : RuleExact "6.1.99" repeatIti RepeatedIti := by
  constructor
  · intro q
    simp [repeatIti,RepeatedIti,atEndIff,Multivocal,loseT,and_assoc]
    intro _ _ _ h
    simp [h]
  · exact ⟨{patat with kind := .repeatedImitation, out := patat.word ++ patat.head ++ [basic .a] ++ iti},by decide⟩
  · exact ⟨{patat with kind := .repeatedImitation, out := patat.word ++ patat.head ++ iti},by decide⟩

def repeatDac (q : Echo) :=
  q.kind == .repeatedImitation && q.following == .dac && atEnd q &&
    q.out == q.word.dropLast ++ q.word

def RepeatedDac (q : Echo) :=
  q.kind = .repeatedImitation ∧ q.following = .dac ∧ Multivocal q ∧
    q.out = q.head ++ [basic .a] ++ q.head ++ [basic .a,basic .t]

-- coverage: 6.1.100 | exactRepeatDac | Merge only the first copy's final t with the onset of the second, obligatorily, before ḍāc.
-- reading: 6.1.100 | exactRepeatDac | Kāśikā duplication before ṭi loss with the two-vowel minimum of 5.4.57 | Repeated imitation of an indistinct sound in the ḍāc domain and contact at the inner boundary | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactRepeatDac : RuleExact "6.1.100" repeatDac RepeatedDac := by
  constructor
  · intro q
    simp [repeatDac,RepeatedDac,atEndIff,Multivocal,loseT,and_assoc]
    intro _ _ _ h t
    simp [Echo.word,h,t]
  · exact ⟨{patat with kind := .repeatedImitation, following := .dac, out := patat.head ++ [basic .a] ++ patat.word},by decide⟩
  · exact ⟨{patat with kind := .repeatedImitation, following := .dac, out := patat.word ++ patat.word},by decide⟩
end Sounds


section Span
open Batch.B127 (Junction Reader)

/-! The heading 84 puts *one* substitute in place of both designated
source spans. The next prescriptions supply its phonological content.
A single span need not consist of just one phoneme, as in 98 or 111.
These are prospective fusion instructions in the given rule context,
not a claim that every rule number there independently orders fusion.

A query under 85 asks for constituent membership, not for the sound
of a lost source. We follow the Kāśikā rejection of varṇāśraya uses.
The two views are available independently. We exclude a rule depending
simultaneously on both original members, as explained under 7.1.80 in the Kāśikā.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/01/

In 86 we supply the material to be inspected by a ṣatva or tuk rule.
This changes the reading of the sources without undoing the actual
merger in the derivation. The supplementary prohibition preserves
visibility for a saṃprasāraṇa coalescence, locative ṅi or verbal iṭ.
The last is the ending in apace, not the connecting vowel of seṭ roots.
-/

structure Fusion where
  source : Catalog.Ref
  joint : Junction
  substitute : String
  connected : Bool

def appliesToSpan (q : Fusion) :=
  (q.source.a,q.source.p) == (6,1) && decide (84 < q.source.n) &&
    decide (q.source.n < 112) && q.connected

def Scoped (q : Fusion) :=
  q.source.a = 6 ∧ q.source.p = 1 ∧ 85 ≤ q.source.n ∧ q.source.n ≤ 111 ∧
    q.connected = true

private theorem appliesToSpanIff (q : Fusion) : appliesToSpan q = true ↔ Scoped q := by
  have lo : 84 < q.source.n ↔ 85 ≤ q.source.n := by omega
  have hi : q.source.n < 112 ↔ q.source.n ≤ 111 := by omega
  simp [appliesToSpan,Scoped,lo,hi,and_assoc]

structure Both where
  proposed : Fusion
  out : List String

def mergeBoth (q : Both) :=
  appliesToSpan q.proposed && q.out == q.proposed.joint.surface q.proposed.substitute

def Single (q : Both) :=
  let j := q.proposed.joint
  Scoped q.proposed ∧ q.out.take j.before.length = j.before ∧
    q.out.drop j.before.length = q.proposed.substitute :: j.after ∧
    q.out.length + 1 = j.source.length

private def gunaPair : Fusion :=
  ⟨⟨6,1,87⟩,⟨["khaṭv"],"ā","i",["ndra"]⟩,"e",true⟩

-- coverage: 6.1.84 | exactJoint | Apply a single specified replacement to both source spans at once and preserve both outer contexts.
-- reading: 6.1.84 | exactJoint | Kāśikā heading for joint replacement up to but excluding khyatyāt parasya at 112 | Independently proposed substitute, source of instruction, target junction in saṃhitā and result | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactJoint : RuleExact "6.1.84" mergeBoth Single := by
  constructor
  · rintro ⟨f,o⟩
    simp only [mergeBoth,Single,Bool.and_eq_true,beq_iff_eq,appliesToSpanIff]
    apply and_congr_right
    intro _
    constructor
    · rintro rfl
      obtain ⟨l,d,t⟩ := Batch.B127.jointReplacement f.joint f.substitute
      exact ⟨t,d,l⟩
    · rintro ⟨t,d,_⟩
      have e := List.take_append_drop f.joint.before.length o
      rw [t,d] at e
      exact e.symm
  · exact ⟨⟨gunaPair,["khaṭv","e","ndra"]⟩,by decide⟩
  · exact ⟨⟨gunaPair,["khaṭv","e","e","ndra"]⟩,by decide⟩

inductive Request where
  | constituent | phoneme | bothAsConditions
  deriving DecidableEq

structure Sharing where
  fusion : Fusion
  reading : Request
  left : List String
  right : List String
  pronounced : List String

def share (q : Sharing) :=
  let f := q.fusion
  let sides := f.joint.members f.substitute
  appliesToSpan f && q.reading == .constituent && (q.left,q.right) == sides &&
    q.pronounced == sides.1 ++ sides.2.tail

def Shared (q : Sharing) :=
  let f := q.fusion
  Scoped f ∧ q.reading = .constituent ∧
  q.left = f.joint.before ++ [f.substitute] ∧ q.right = f.substitute :: f.joint.after ∧
  q.pronounced = f.joint.surface f.substitute

private def shared : Sharing :=
  ⟨gunaPair,.constituent,["khaṭv","e"],["e","ndra"],["khaṭv","e","ndra"]⟩

-- coverage: 6.1.85 | exactShare | Give the single joint replacement final membership on the left and initial membership on the right without repeating it.
-- reading: 6.1.85 | exactShare | Kāśikā structural transfer excludes properties of the individual phonemes in the sources | Fusion event under 84, structural versus phonological reading, proposed constituent views and surface | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactShare : RuleExact "6.1.85" share Shared := by
  constructor
  · intro q
    have h := (Batch.B127.sharedBoundary q.fusion.joint q.fusion.substitute).2.2
    simp only [share,h]
    simp [Shared,appliesToSpanIff,Junction.members,and_assoc]
  · exact ⟨shared,by decide⟩
  · exact ⟨{shared with reading := .phoneme},by decide⟩

inductive Cause where
  | vocalization | locativeNi | verbalIt | ordinary
  deriving DecidableEq

structure View where
  fusion : Fusion
  cause : Cause
  reader : Reader
  observable : List String

def inspect (q : View) :=
  let f := q.fusion
  let prior := f.joint.visible f.substitute q.reader
  appliesToSpan f && (match q.reader with | .membership => false | _ => true) &&
    q.observable == (if [.vocalization,.locativeNi,Cause.verbalIt].contains q.cause
      then f.joint.surface f.substitute
      else f.joint.before ++ [prior.1,prior.2] ++ f.joint.after)

def Asiddha (q : View) :=
  Scoped q.fusion ∧ (q.reader = .satva ∨ q.reader = .tuk) ∧
  ((q.cause = .ordinary ∧ q.observable = q.fusion.joint.source) ∨
   (q.cause ≠ .ordinary ∧ q.observable = q.fusion.joint.surface q.fusion.substitute))

private def locative : Fusion := ⟨⟨6,1,87⟩,⟨["vṛkṣ"],"a","i",["chatram"]⟩,"e",true⟩

-- coverage: 6.1.86 | exactInvisible | Restore the pre-merger view for ṣatva and tuk but keep the actual joint result visible at the three exceptions.
-- reading: 6.1.86 | exactInvisible | Kāśikā asiddhatva with the supplement for saṃprasāraṇa, locative ṅi and verbal iṭ | Joint event, provenance and requesting operation with its proposed view | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactInvisible : RuleExact "6.1.86" inspect Asiddha := by
  constructor
  · intro q
    cases r : q.reader <;> cases c : q.cause <;>
      simp [inspect,Asiddha,appliesToSpanIff,r,c,Junction.visible,Junction.source]
  · exact ⟨⟨locative,.locativeNi,.tuk,["vṛkṣ","e","chatram"]⟩,by decide⟩
  · exact ⟨⟨locative,.locativeNi,.tuk,["vṛkṣ","a","i","chatram"]⟩,by decide⟩
end Span


/-- In ko 'sya the ṣatva reader still sees the a between o and s.
In adhi + i the tuk reader sees the second short i. The original
positions remain recoverable even though their surface is shared. -/
theorem ordinaryViews :
    inspect ⟨⟨⟨6,1,109⟩,⟨["k"],"o","a",["sya"]⟩,"o",true⟩,.ordinary,.satva,
      ["k","o","a","sya"]⟩ = true ∧
    inspect ⟨⟨⟨6,1,101⟩,⟨["adh"],"i","i",["ya"]⟩,"ī",true⟩,.ordinary,.tuk,
      ["adh","i","i","ya"]⟩ = true ∧
    share {shared with reading := .bothAsConditions} = false := by decide

/-- Both branches are testable for the same long stem and jas, while
the ordinary speech bar still supplies just the unmerged reading. -/
theorem maruti :
    verseLong ⟨.jas,⟨Sandhi.ii,Sandhi.basic .a,true,[Sandhi.ii]⟩,true⟩ ∧
    verseLong ⟨.jas,⟨Sandhi.ii,Sandhi.basic .a,true,[Sandhi.ii,Sandhi.basic .a]⟩,true⟩ ∧
    noLong ⟨.jas,⟨Sandhi.ii,Sandhi.basic .a,true,[Sandhi.ii]⟩,false⟩ = false := by decide

end Panini.Certified.VowelJunctions

