import Panini.RuleExact
import Panini.Batch.B199
import Panini.Batch.B200

/-!
# Local decisions in the final pāda

Use the pinned sūtra numbers, checked against the *headings* of the
Kāśikā (some indexes use different numbers). Each query is at the step
in question, with earlier changes already visible. A successful query
licenses a particular replacement at the selected locus. Untouched
context is implicit. In an optional domain identity is licensed too.
An inapplicable operation has no local output. A prohibition has an
explicit identity output on precisely the sites it blocks. Each rule
is evaluated on its own, independently of whether a competing rule can
also license the same spelling.

For tests on consonant classes, Sound codes the Śivasūtra representative.
Lengths and accents of adjacent vowels are immaterial unless requested.
Connected queries have adjacent sounds in saṃhitā, even across a pada
boundary. Disconnected speech is a negative control. No claim about
whether a given window arises in a whole-word derivation is required.
-/

namespace Panini.Certified.Consonants

open Batch

/-! ## Palatal and retroflex contact

The inspected target can be on either side. In the two positive rules
we include the vetoes of 42–44. For 42 the sūtra-only reading exempts
nām. We also support the explicit expansion to navati and nagarī recorded
in the Kāśikā. The pada boundary precedes the indicated expression.
Only its n can benefit from an exception.
-/

inductive Series where | palatal | retroflex
  deriving DecidableEq

inductive Onset where | nam | navati | nagari | other
  deriving DecidableEq

inductive Join where | gap | internal | pada (onset : Onset)
  deriving DecidableEq

structure Contact where
  target : Sound
  neighbor : Sound
  afterNeighbor : Bool
  joint : Join
  expanded : Bool
  result : Sound

def member : Sound → Option B199.Member
  | .s => some .sib
  | .t => some (.stop .first)
  | .th => some (.stop .second)
  | .d => some (.stop .third)
  | .dh => some (.stop .fourth)
  | .n => some (.stop .nasal)
  | _ => none

def change (k : Series) (x : Sound) :=
  (member x).map (B199.emit (if k = .palatal then .palatal else .retroflex))

def matchesRow (k : Series) (x other : Sound) : Prop :=
  let src : List Sound := [.s,.t,.th,.d,.dh,.n]
  let dst : List Sound := match k with
    | .palatal => [.«ś»,.c,.ch,.j,.jh,.«ñ»]
    | .retroflex => [.«ṣ»,.«ṭ»,.«ṭh»,.«ḍ»,.«ḍh»,.«ṇ»]
  (x,other) ∈ src.zip dst

private theorem row_eq (k : Series) (x other : Sound) :
    change k x = some other ↔ matchesRow k x other := by
  cases k <;> cases x <;>
    simp [change,member,matchesRow,List.zip,B199.emit,B199.stopAt,eq_comm]

def isRow (p : B200.Place) (x : Sound) := B200.varga x == some p

private theorem dental_eq (x : Sound) :
    isRow .dental x = true ↔ x ∈ [Sound.t,.th,.d,.dh,.n] := by cases x <;> decide
private theorem retro_eq (x : Sound) :
    isRow .retroflex x = true ↔ x ∈ [Sound.«ṭ»,.«ṭh»,.«ḍ»,.«ḍh»,.«ṇ»] := by cases x <;> decide
private theorem pal_eq (x : Sound) :
    isRow .palatal x = true ↔ x ∈ [Sound.c,.ch,.j,.jh,.«ñ»] := by cases x <;> decide
private theorem stoh_eq (x : Sound) :
    (member x).isSome = true ↔ x ∈ [Sound.s,.t,.th,.d,.dh,.n] := by cases x <;> decide

def blocks42 (q : Contact) : Bool :=
  match q.joint with
  | .pada onset =>
    q.afterNeighbor && isRow .retroflex q.neighbor && (member q.target).isSome &&
    !(q.target == .n && (onset == .nam || (q.expanded && onset != .other)))
  | _ => false

def blocks43 (q : Contact) :=
  q.joint != .gap && !q.afterNeighbor && isRow .dental q.target && q.neighbor == .«ṣ»

def blocks44 (q : Contact) :=
  q.joint != .gap && q.afterNeighbor && isRow .dental q.target && q.neighbor == .«ś»

def veto42 (q : Contact) : Prop :=
  ∃ o, q.joint = .pada o ∧ q.afterNeighbor = true ∧
    q.neighbor ∈ [Sound.«ṭ»,.«ṭh»,.«ḍ»,.«ḍh»,.«ṇ»] ∧
    q.target ∈ [Sound.s,.t,.th,.d,.dh,.n] ∧
    ¬ (q.target = .n ∧ (o = .nam ∨ (q.expanded = true ∧ (o = .navati ∨ o = .nagari))))

def veto43 (q : Contact) : Prop :=
  q.joint ≠ .gap ∧ q.afterNeighbor = false ∧ q.neighbor = .«ṣ» ∧
    q.target ∈ [Sound.t,.th,.d,.dh,.n]

def veto44 (q : Contact) : Prop :=
  q.joint ≠ .gap ∧ q.afterNeighbor = true ∧ q.neighbor = .«ś» ∧
    q.target ∈ [Sound.t,.th,.d,.dh,.n]

private theorem b42 (q : Contact) : blocks42 q = true ↔ veto42 q := by
  rcases q with ⟨x,other,b,j,v,z⟩
  cases j with
  | pada o =>
    cases o <;> cases v <;> simp [blocks42,veto42,retro_eq,stoh_eq,and_assoc]
  | _ => simp [blocks42,veto42]

private theorem b43 (q : Contact) : blocks43 q = true ↔ veto43 q := by
  simp [blocks43,veto43,dental_eq,and_assoc,and_left_comm,and_comm]
private theorem b44 (q : Contact) : blocks44 q = true ↔ veto44 q := by
  simp [blocks44,veto44,dental_eq,and_assoc,and_left_comm,and_comm]

def runPal (q : Contact) :=
  q.joint != .gap && (q.neighbor == .«ś» || isRow .palatal q.neighbor) &&
    !blocks44 q && change .palatal q.target == some q.result

def runRetro (q : Contact) :=
  q.joint != .gap && (q.neighbor == .«ṣ» || isRow .retroflex q.neighbor) &&
    !(blocks42 q || blocks43 q) && change .retroflex q.target == some q.result

def palSpec (q : Contact) : Prop :=
  q.joint ≠ .gap ∧ q.neighbor ∈ [Sound.«ś»,.c,.ch,.j,.jh,.«ñ»] ∧
    ¬ veto44 q ∧ matchesRow .palatal q.target q.result

def retroSpec (q : Contact) : Prop :=
  q.joint ≠ .gap ∧ q.neighbor ∈ [Sound.«ṣ»,.«ṭ»,.«ṭh»,.«ḍ»,.«ḍh»,.«ṇ»] ∧
    ¬ (veto42 q ∨ veto43 q) ∧ matchesRow .retroflex q.target q.result

-- coverage: 8.4.40 | exactPalatal | All six dental members have their rank-preserving palatal replacements in either orientation, subject to 44.
-- reading: 8.4.40 | exactPalatal | Kāśikā, unrestricted cross-pairing of the two trigger classes, with the directional veto of śāt. | Target and adjacent sound, direction and connected juncture. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactPalatal : RuleExact "8.4.40" runPal palSpec := by
  refine ⟨?_,⟨⟨.th,.«ś»,false,.internal,false,.ch⟩,rfl⟩,
    ⟨⟨.th,.«ś»,true,.internal,false,.ch⟩,rfl⟩⟩
  intro q
  simp [runPal,palSpec,pal_eq,row_eq,← b44,and_assoc]

-- coverage: 8.4.41 | exactRetroflex | Retroflex contact on s and the whole dental row with the two distinct directional prohibitions.
-- reading: 8.4.41 | exactRetroflex | Kāśikā on 41–43, including both the literal nām exemption and its reported extension. | Target and neighbor, direction, pada seam, onset identity and choice of commentary extension. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactRetroflex : RuleExact "8.4.41" runRetro retroSpec := by
  refine ⟨?_,⟨⟨.n,.«ṭ»,true,.pada .nam,false,.«ṇ»⟩,rfl⟩,
    ⟨⟨.n,.«ṭ»,true,.pada .other,false,.«ṇ»⟩,rfl⟩⟩
  intro q
  simp [runRetro,retroSpec,retro_eq,row_eq,← b42,← b43,and_assoc]

def keepContact (test : Contact → Bool) (q : Contact) :=
  test q && q.result == q.target

def retained (p : Contact → Prop) (q : Contact) := p q ∧ q.result = q.target

-- coverage: 8.4.42 | exactFinalTu | Retain a following dental after pada-final ṭu except for nām, with the expanded tradition parameterized.
-- reading: 8.4.42 | exactFinalTu | Kāśikā basic reading and supplementary navati and nagarī exemption. | Pada seam, lexical identity after the seam, tradition, both sounds and proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactFinalTu : RuleExact "8.4.42" (keepContact blocks42) (retained veto42) := by
  refine ⟨?_,⟨⟨.t,.«ṭ»,true,.pada .other,false,.t⟩,rfl⟩,
    ⟨⟨.n,.«ṇ»,true,.pada .navati,true,.n⟩,rfl⟩⟩
  intro q
  simp [keepContact,retained,b42]

-- coverage: 8.4.43 | exactBeforeSsa | Retain tu before ṣ in saṃhitā, excluding s from the veto.
-- reading: 8.4.43 | exactBeforeSsa | Kāśikā, forward environment of toḥ ṣi. | Two adjacent sounds, orientation and juncture. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactBeforeSsa : RuleExact "8.4.43" (keepContact blocks43) (retained veto43) := by
  refine ⟨?_,⟨⟨.t,.«ṣ»,false,.pada .other,false,.t⟩,rfl⟩,
    ⟨⟨.s,.«ṣ»,false,.internal,false,.s⟩,rfl⟩⟩
  intro q
  simp [keepContact,retained,b43]

-- coverage: 8.4.44 | exactAfterSha | Retain the dental stop row including n after ś, with no veto on s.
-- reading: 8.4.44 | exactAfterSha | Kāśikā, carry tu but restore the palatalization being barred. | Two adjacent sounds, orientation and juncture. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactAfterSha : RuleExact "8.4.44" (keepContact blocks44) (retained veto44) := by
  refine ⟨?_,⟨⟨.n,.«ś»,true,.internal,false,.n⟩,rfl⟩,
    ⟨⟨.n,.«ś»,false,.internal,false,.n⟩,rfl⟩⟩
  intro q
  simp [keepContact,retained,b44]


/-!
## Two optional doubling sites and five prohibitions

Use the vā carried from 45 as in the Siddhānta Kaumudī. Following
Bālamanoramā ad 46, r and h are triggers, excluded as targets. The
Kāśikā under 47 reports *additional* proposals about yaṇ, śar and
pause. Those are separate vārttikas. Here anac requires an actual
following non-vowel. The local copy is exact before any deaspiration.

For 50 follow the Kāśikā's negative polarity and the first postvocalic
site discussed ad 50. For 51 follow the Nyāsa's explicit inclusion of
both sites. The named views are parameters as in the Kāśikā. In 52
the target must immediately follow a long vowel. We separate the
literal 48 from the added provisions for putraputrādinī etc.

Context lists extend only as far as connected speech. Both are nearest
first. A present non-table accessory is represented by none at its
position. Such a sound is not a vowel or a member of the hal table.
The empty list, in contrast, means no neighbor. The target is a sound
class with the nasal glide distinction retained by the copy operation.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.46.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.50.htm
-/

abbrev Flank := List (Option Sound)

def vocal (v : Option Sound) := v.any (decode .a 4).contains
def consonantal (v : Option Sound) := v.any (decode .h 14).contains
abbrev Vowel (v : Option Sound) : Prop :=
  v ∈ [some Sound.a,some .i,some .u,some .«ṛ»,some .«ḷ»,some .e,some .o,some .ai,some .au]
abbrev Consonant (v : Option Sound) : Prop := v ≠ none ∧ ¬ Vowel v

private theorem vocal_ok (v : Option Sound) : vocal v = true ↔ Vowel v := by
  cases v with
  | none => decide
  | some x => cases x <;> decide
private theorem cons_ok (v : Option Sound) : consonantal v = true ↔ Consonant v := by
  cases v with
  | none => decide
  | some x => cases x <;> decide

inductive Lexeme where | putra | adini | other
  deriving DecidableEq

inductive Speech where | abuse | description
  deriving DecidableEq

structure CopySite where
  left : Flank
  sound : Sound
  right : Flank
  quantity : B200.Quantity := .short
  teacher : B200.Doubling := .unrestricted
  lemma : Lexeme := .other
  following : Lexeme := .other
  use : Speech := .description
  nasal : Bool := false
  replacement : List (Sound × Bool)

def CopySite.token (q : CopySite) := (q.sound,q.nasal)

def canCopy (x : Sound) := (decode .y 13).contains x && x != .r
abbrev Copyable (x : Sound) : Prop := ¬ Vowel (some x) ∧ x ≠ .h ∧ x ≠ .r

private theorem copy_ok (x : Sound) : canCopy x = true ↔ Copyable x := by
  cases x <;> decide

def rhSite (q : CopySite) :=
  canCopy q.sound && match q.left with
    | some .r :: v :: _ | some .h :: v :: _ => vocal v
    | _ => false

def directSite (q : CopySite) :=
  canCopy q.sound && q.left.head?.any vocal && q.right.head?.any (fun x => !vocal x)

def RH (q : CopySite) : Prop :=
  Copyable q.sound ∧
    ∃ z v tail, q.left = some z :: v :: tail ∧ (z = .r ∨ z = .h) ∧ Vowel v

def Direct (q : CopySite) : Prop :=
  Copyable q.sound ∧
    (∃ v xs, q.left = v :: xs ∧ Vowel v) ∧ (∃ z ys, q.right = z :: ys ∧ ¬ Vowel z)

private theorem rh_ok (q : CopySite) : rhSite q = true ↔ RH q := by
  unfold rhSite RH
  rw [Bool.and_eq_true,copy_ok]
  apply and_congr_right
  intro _
  cases q.left with
  | nil => simp
  | cons o rest =>
    cases rest with
    | nil => cases o with
      | none => simp
      | some x => cases x <;> simp
    | cons v vs =>
      cases o with
      | none => simp
      | some x => cases x <;> simp [vocal_ok,and_assoc]

private theorem direct_ok (q : CopySite) : directSite q = true ↔ Direct q := by
  unfold directSite Direct
  cases q.left <;> cases q.right <;>
    simp [copy_ok,vocal_ok,← Bool.not_eq_true,and_assoc]

inductive Ban where | putra | sar | triple | all | long
  deriving DecidableEq

def blocked : Ban → CopySite → Bool
  | .putra, q => directSite q && q.sound == .t &&
      q.lemma == .putra && q.following == .adini && q.use == .abuse
  | .sar, q => rhSite q && (decode .«ś» 13).contains q.sound && q.right.head?.any vocal
  | .triple, q => directSite q && q.teacher == .sakatayana &&
      q.right.head?.any consonantal && q.right.tail.head?.any consonantal
  | .all, q => q.teacher == .sakalya && (rhSite q || directSite q)
  | .long, q => directSite q && q.teacher == .teachers && q.quantity == .long

def Block : Ban → CopySite → Prop
  | .putra, q => Direct q ∧ q.sound = .t ∧ q.lemma = .putra ∧
      q.following = .adini ∧ q.use = .abuse
  | .sar, q => RH q ∧ q.sound ∈ [Sound.«ś»,.«ṣ»,.s] ∧
      ∃ v xs, q.right = v :: xs ∧ Vowel v
  | .triple, q => Direct q ∧ q.teacher = .sakatayana ∧
      ∃ z w xs, q.right = z :: w :: xs ∧ Consonant z ∧ Consonant w
  | .all, q => q.teacher = .sakalya ∧ (RH q ∨ Direct q)
  | .long, q => Direct q ∧ q.teacher = .teachers ∧ q.quantity = .long

private theorem ban_ok (b : Ban) (q : CopySite) : blocked b q = true ↔ Block b q := by
  have hs : decode .«ś» 13 = [Sound.«ś»,.«ṣ»,.s] := by decide
  cases b with
  | sar =>
    simp only [blocked,Block]
    cases q.right <;> simp [hs,rh_ok,vocal_ok,and_assoc]
  | triple =>
    simp only [blocked,Block]
    cases q.right with
    | nil => simp
    | cons _ rest => cases rest <;> simp [direct_ok,cons_ok,and_assoc]
  | _ => simp [blocked,Block,direct_ok,rh_ok,and_assoc]

def bans : List Ban := [.putra,.sar,.triple,.all,.long]

def offer (site : CopySite → Bool) (q : CopySite) :=
  site q && !(bans.any fun b => blocked b q) &&
    [[q.token],[q.token,q.token]].contains q.replacement

def Double (site : CopySite → Prop) (q : CopySite) :=
  site q ∧ (∀ b, ¬ Block b q) ∧
    (q.replacement = [q.token] ∨ q.replacement = [q.token,q.token])

private theorem offer_ok {site : CopySite → Bool} {S : CopySite → Prop}
    (hs : ∀ q, site q = true ↔ S q) (q : CopySite) :
    offer site q = true ↔ Double S q := by
  have h : ∀ b : Ban, b ∈ bans := by intro b; cases b <;> decide
  simp only [offer,Double,Bool.and_eq_true,hs,List.contains_iff_mem,
    List.mem_cons,List.not_mem_nil,or_false,and_assoc]
  simp [← Bool.not_eq_true,List.any_eq_true,h,ban_ok]

def keepOne (b : Ban) (q : CopySite) :=
  blocked b q && q.replacement == [q.token]
def Single (b : Ban) (q : CopySite) := Block b q ∧ q.replacement = [q.token]

private theorem single_ok (b : Ban) (q : CopySite) :
    keepOne b q = true ↔ Single b q := by
  simp [keepOne, Single,ban_ok]

def arka : CopySite :=
  {left := [some .r,some .a],sound := .k,right := [some .a], replacement := [(.k,false),(.k,false)]}
def dadhy : CopySite :=
  {left := [some .a],sound := .dh,right := [some .y],replacement := [(.dh,false),(.dh,false)]}

-- coverage: 8.4.46 | exactAfterRH | Optional exact duplication of yar after an immediately postvocalic r or h, with the local vetoes.
-- reading: 8.4.46 | exactAfterRH | Kaumudī vā, Bālamanoramā exclusion of trigger r as target, Kāśikā prohibitions. | Adjacent saṃhitā window, quantity, lexical analysis and teaching tradition. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.46.htm
theorem exactAfterRH : RuleExact "8.4.46" (offer rhSite) (Double RH) := by
  exact ⟨offer_ok rh_ok,⟨arka,rfl⟩,⟨{arka with left := [some .r,some .n]},rfl⟩⟩

-- coverage: 8.4.47 | exactBeforeNonvowel | The postvocalic yar has optional doubling only before a present nonvowel and outside all applicable vetoes.
-- reading: 8.4.47 | exactBeforeNonvowel | Kaumudī vā and Nyāsa on anac, excluding the distinct vārttika extensions including pause. | Adjacent saṃhitā window, quantity, lexical analysis and teaching tradition. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.47.htm
theorem exactBeforeNonvowel : RuleExact "8.4.47" (offer directSite) (Double Direct) := by
  exact ⟨offer_ok direct_ok,⟨dadhy,rfl⟩,⟨{dadhy with right := []},rfl⟩⟩

def putra : CopySite :=
  {left := [some .u,some .p],sound := .t,right := [some .r,some .a],
   lemma := .putra,following := .adini,use := .abuse,replacement := [(.t,false)]}

-- coverage: 8.4.48 | exactPutra | The t of putra remains single before ādinī specifically in abuse.
-- reading: 8.4.48 | exactPutra | Literal Kāśikā reading of the sūtra, before supplementary proposals about compounds. | Constituent identity and next lexical constituent before fusion, speech act and local sounds. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.48.htm
theorem exactPutra : RuleExact "8.4.48" (keepOne .putra) (Single .putra) := by
  exact ⟨single_ok _,⟨putra,rfl⟩,⟨{putra with use := .description},rfl⟩⟩

def karsa : CopySite := {arka with sound := .«ṣ»,replacement := [(.«ṣ»,false)]}

-- coverage: 8.4.49 | exactSar | Keep each of ś ṣ s single before a vowel at an otherwise eligible r or h doubling site.
-- reading: 8.4.49 | exactSar | Kāśikā bars the doubling of 46 and retains the requirement of a following vowel. | Connected flanks and the proposed replacement of the central sound. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.49.htm
theorem exactSar : RuleExact "8.4.49" (keepOne .sar) (Single .sar) := by
  exact ⟨single_ok _,⟨karsa,rfl⟩,⟨{karsa with right := [some .y]},rfl⟩⟩

def indra : CopySite :=
  {left := [some .i],sound := .n,right := [some .d,some .r,some .a],
   teacher := .sakatayana,replacement := [(.n,false)]}

-- coverage: 8.4.50 | exactThree | Śākaṭāyana retains a single first postvocalic consonant in clusters of at least three.
-- reading: 8.4.50 | exactThree | Kāśikā negative polarity on anaci ca, with the first-member analysis discussed in Bālamanoramā. | Teacher and both connected flanks including arbitrarily long cluster tails. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.50.htm
theorem exactThree : RuleExact "8.4.50" (keepOne .triple) (Single .triple) := by
  exact ⟨single_ok _,⟨indra,rfl⟩,⟨{indra with right := [some .d,some .a]},rfl⟩⟩

-- coverage: 8.4.51 | exactSakalya | Śākalya requires the singleton in both doubling environments of 46 and 47.
-- reading: 8.4.51 | exactSakalya | Kāśikā with Nyāsa on sarvatra restoring the reach of 46. | Teacher and both connected flanks. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.51.htm
theorem exactSakalya : RuleExact "8.4.51" (keepOne .all) (Single .all) := by
  exact ⟨single_ok _,⟨{arka with teacher := .sakalya,replacement := [(.k,false)]},rfl⟩,
    ⟨indra,rfl⟩⟩

def datra : CopySite :=
  {left := [some .a,some .d],sound := .t,right := [some .r,some .a],
   quantity := .long,teacher := .teachers,replacement := [(.t,false)]}

-- coverage: 8.4.52 | exactLong | The ācāryas bar doubling of the immediately postvocalic consonant after a long vowel.
-- reading: 8.4.52 | exactLong | Kāśikā on dīrghād, taking dīrgha literally as the long quantity. | Teacher, quantity of immediately preceding vowel and connected flanks. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.52.htm
theorem exactLong : RuleExact "8.4.52" (keepOne .long) (Single .long) := by
  exact ⟨single_ok _,⟨datra,rfl⟩,⟨{datra with quantity := .short},rfl⟩⟩


/-!
## Nasal substitutes and dental laterals

Sound on the right denotes the underlying class, so that for instance
a nasalized y on the right counts as y. The replacement includes the
nasalization distinction. There is no nasal counterpart of r in the
reading used here. A site lacking a corresponding sound has no application.
We evaluate 58 together with its modification in 59, then isolate the
specific pada-final option in 59. The Laghusiddhāntakaumudī on 60
requires nasal l as the replacement for dental n.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.60.htm
-/

open B200 (Segment)

structure NasalSite where
  source : Segment
  next : Sound
  joined : Bool
  atEnd : Bool
  result : Segment

def NasalPartner (x : Sound) (out : Segment) : Prop :=
  (x ∈ [Sound.k,.kh,.g,.gh,.«ṅ»] ∧ out = .bare .«ṅ») ∨
  (x ∈ [Sound.c,.ch,.j,.jh,.«ñ»] ∧ out = .bare .«ñ») ∨
  (x ∈ [Sound.«ṭ»,.«ṭh»,.«ḍ»,.«ḍh»,.«ṇ»] ∧ out = .bare .«ṇ») ∨
  (x ∈ [Sound.t,.th,.d,.dh,.n] ∧ out = .bare .n) ∨
  (x ∈ [Sound.p,.ph,.b,.bh,.m] ∧ out = .bare .m) ∨
  (x ∈ [Sound.y,.v,.l] ∧ out = .nasalGlide x)

private theorem partner_eq (x : Sound) (out : Segment) :
    B200.followingNasal x = some out ↔ NasalPartner x out := by
  cases x <;> simp [B200.followingNasal,B200.varga,B200.nasal,NasalPartner,eq_comm]

def nasalPaths (q : NasalSite) : List Segment :=
  if q.joined && q.source == .anusvara then
    (B200.followingNasal q.next).toList.flatMap fun alt =>
      if q.atEnd then [.anusvara,alt] else [alt]
  else []

def nasalRun (q : NasalSite) := (nasalPaths q).contains q.result
def nasalSpec (q : NasalSite) : Prop :=
  q.joined = true ∧ q.source = .anusvara ∧
  ∃ alt, NasalPartner q.next alt ∧
    (q.result = alt ∨ (q.atEnd = true ∧ q.result = .anusvara))

private theorem nasal_ok (q : NasalSite) :
    nasalRun q = true ↔ nasalSpec q := by
  simp only [nasalRun,nasalPaths,nasalSpec,List.contains_iff_mem,← partner_eq]
  cases h : B200.followingNasal q.next <;> cases q.atEnd <;> cases q.joined <;>
    by_cases hx : q.source = .anusvara <;> simp [hx,or_comm]

-- coverage: 8.4.58 | exactAnusvara | Homorganic substitution before each eligible yay with the final option of 59 and no nasal r.
-- reading: 8.4.58 | exactAnusvara | Kāśikā and Bālamanoramā, correspondence by place and manner including nasal y v l. | Actual segment, following sound class, pada status and adjacency. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.58.htm
theorem exactAnusvara : RuleExact "8.4.58" nasalRun nasalSpec := by
  exact ⟨nasal_ok,⟨⟨.anusvara,.gh,true,false,.bare .«ṅ»⟩,rfl⟩,
    ⟨⟨.anusvara,.r,true,true,.bare .«ṇ»⟩,rfl⟩⟩

def wordNasal (q : NasalSite) := q.atEnd && nasalRun q
def wordNasalSpec (q : NasalSite) :=
  q.atEnd = true ∧ q.joined = true ∧ q.source = .anusvara ∧
  ∃ alt, NasalPartner q.next alt ∧ q.result ∈ [Segment.anusvara,alt]

-- coverage: 8.4.59 | exactFinalAnusvara | Pada-final anusvāra can remain or take the following nasal correspondent exactly when one exists.
-- reading: 8.4.59 | exactFinalAnusvara | Kāśikā with the three nasalized glide substitutes of Bālamanoramā. | Same sound-class analysis as 58, including word boundary. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm
theorem exactFinalAnusvara : RuleExact "8.4.59" wordNasal wordNasalSpec := by
  refine ⟨?_,⟨⟨.anusvara,.v,true,true,.anusvara⟩,rfl⟩,
    ⟨⟨.anusvara,.v,true,false,.anusvara⟩,rfl⟩⟩
  intro q
  cases h : q.atEnd <;> simp [wordNasal,wordNasalSpec,h,nasal_ok,nasalSpec,or_comm]

def lateral (q : NasalSite) :=
  match q.source with
  | .bare x => q.joined && isRow .dental x && q.next == Sound.l &&
      (B200.parasavarna q.source q.next q.atEnd).contains q.result
  | _ => false

def lateralSpec (q : NasalSite) : Prop :=
  q.joined = true ∧ q.next = .l ∧
    ((q.source = .bare .n ∧ q.result = .nasalGlide .l) ∨
      (q.source ∈ [Segment.bare .t,.bare .th,.bare .d,.bare .dh] ∧ q.result = .bare .l))

-- coverage: 8.4.60 | exactLateral | All tu members become l before l, with nasal l exactly from n. No boundary condition.
-- reading: 8.4.60 | exactLateral | Laghusiddhāntakaumudī on tor li. | Input and output include nasal glide identity. Right neighbor is a sound class. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.60.htm
theorem exactLateral : RuleExact "8.4.60" lateral lateralSpec := by
  refine ⟨?_,⟨⟨.bare .n,.l,true,false,.nasalGlide .l⟩,rfl⟩,
    ⟨⟨.bare .n,.l,true,true,.bare .l⟩,rfl⟩⟩
  rintro ⟨src,next,j,e,out⟩
  cases src with
  | bare x =>
    by_cases h : next = .l
    · subst next
      cases x <;> simp [lateral,lateralSpec,isRow,B200.parasavarna,B200.varga]
    · simp [lateral,lateralSpec,h]
  | _ => simp [lateral,lateralSpec]

/-!
## Following h and ś

For 62 use the fourth stop of the preceding row, preserving the voiced
aspirated character of h. For 63 use pada-final jhay as explained by
the Nyāsa and explicitly model both the literal aṭ and the supplementary
am condition. The latter includes l and all five nasal stops. The two
next-sound tests are deliberately different.
-/

structure Aspiration where
  prior : Sound
  center : Sound
  connected : Bool
  priorFinal : Bool
  next : Option Sound
  extended : Bool
  result : Sound

def fourth (x : Sound) : Option Sound :=
  if x ∈ decode .jh 12 then (B200.varga x).map fun p => B200.stop p true true
  else none

def Fourth (src out : Sound) : Prop :=
  (src ∈ [Sound.k,.kh,.g,.gh] ∧ out = .gh) ∨
  (src ∈ [Sound.c,.ch,.j,.jh] ∧ out = .jh) ∨
  (src ∈ [Sound.«ṭ»,.«ṭh»,.«ḍ»,.«ḍh»] ∧ out = .«ḍh») ∨
  (src ∈ [Sound.t,.th,.d,.dh] ∧ out = .dh) ∨
  (src ∈ [Sound.p,.ph,.b,.bh] ∧ out = .bh)

private theorem fourth_ok (src out : Sound) :
    fourth src = some out ↔ Fourth src out := by
  have h : decode .jh 12 =
      [Sound.jh,.bh,.gh,.«ḍh»,.dh,.j,.b,.g,.«ḍ»,.d,
       .kh,.ph,.ch,.«ṭh»,.th,.c,.«ṭ»,.t,.k,.p] := by decide
  cases src <;> simp [fourth,h,B200.varga,B200.stop,Fourth,eq_comm]

def hRun (q : Aspiration) :=
  q.connected && q.center == .h &&
    (fourth q.prior).any (fun alt => q.result == alt || q.result == .h)

def hSpec (q : Aspiration) :=
  q.connected = true ∧ q.center = .h ∧
    ∃ alt, Fourth q.prior alt ∧ q.result ∈ [alt,Sound.h]

-- coverage: 8.4.62 | exactAfterJhay | After any jhay, h is retained or becomes the corresponding voiced aspirate.
-- reading: 8.4.62 | exactAfterJhay | Kaumudī fourth-stop interpretation, unconditional on a following sound. | Connected left neighbor and target, proposed outcome. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.62.htm
theorem exactAfterJhay : RuleExact "8.4.62" hRun hSpec := by
  refine ⟨?_,⟨⟨.g,.h,true,true,none,false,.gh⟩,rfl⟩,
    ⟨⟨.«ṅ»,.h,true,true,none,false,.gh⟩,rfl⟩⟩
  intro q
  simp only [hRun,hSpec,← fourth_ok]
  cases fourth q.prior <;> simp [and_assoc]

def afterSha (q : Aspiration) :=
  q.next.any (decode .a (if q.extended then 7 else 5)).contains

def ShaEnvironment (q : Aspiration) : Prop :=
  Vowel q.next ∨ q.next ∈ [some Sound.h,some .y,some .v,some .r] ∨
    (q.extended = true ∧
      q.next ∈ [some Sound.l,some .«ñ»,some .m,some .«ṅ»,some .«ṇ»,some .n])

private theorem sha_window (nxt : Option Sound) (ext : Bool) :
    nxt.any (decode .a (if ext then 7 else 5)).contains = true ↔
    Vowel nxt ∨ nxt ∈ [some Sound.h,some .y,some .v,some .r] ∨
    (ext = true ∧ nxt ∈ [some Sound.l,some .«ñ»,some .m,some .«ṅ»,some .«ṇ»,some .n]) := by
  cases ext <;> cases nxt with
  | none => decide
  | some x => cases x <;> decide

private theorem sha_env (q : Aspiration) : afterSha q = true ↔ ShaEnvironment q :=
  sha_window q.next q.extended

def chRun (q : Aspiration) :=
  q.connected && q.priorFinal && (fourth q.prior).isSome &&
    q.center == .«ś» && afterSha q && (q.result == .«ś» || q.result == .ch)

def chSpec (q : Aspiration) :=
  q.connected = true ∧ q.priorFinal = true ∧ (∃ z, Fourth q.prior z) ∧
    q.center = .«ś» ∧ ShaEnvironment q ∧ q.result ∈ [Sound.«ś»,.ch]

-- coverage: 8.4.63 | exactCha | Ś after word-final jhay has the ch option before aṭ or, in the extended reading, am.
-- reading: 8.4.63 | exactCha | Nyāsa carryover of padānta, with a separate switch for the am vārttika. | Both neighbors, left boundary, degree of extension and proposed replacement. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.63.htm
theorem exactCha : RuleExact "8.4.63" chRun chSpec := by
  refine ⟨?_,⟨⟨.k,.«ś»,true,true,some .l,true,.ch⟩,rfl⟩,
    ⟨⟨.k,.«ś»,true,true,some .l,false,.ch⟩,rfl⟩⟩
  intro q
  simp only [chRun,chSpec,← fourth_ok]
  cases fourth q.prior <;> simp [sha_env,and_assoc]




/-!
## Optional deletion

The two yams are paired in order (yathāsaṅkhya), whereas 65 explicitly
allows savarṇa. Thus the m of māhātmya is safe, while aspiration or
voicing need not match for oral stops. See the discussion under
[1.1.9](https://www.sanskritam.world/vyakaranam/sutraani/1/1/9?tab=vyakhya).
We compare segment representatives, abstracting from recitation details.
All three input positions are preserved in one outcome and only the
middle position disappears in the other. A longer cluster may have
more than one such site.
-/

structure Loss where
  left : Sound
  center : Sound
  right : Sound
  connected : Bool
  result : List Sound

def loss (test : Sound → Sound → Bool) (q : Loss) :=
  q.connected && consonantal (some q.left) && test q.center q.right &&
    [[q.left,q.right],[q.left,q.center,q.right]].contains q.result

def LossSpec (pair : Sound → Sound → Prop) (q : Loss) :=
  q.connected = true ∧ Consonant (some q.left) ∧ pair q.center q.right ∧
    (q.result = [q.left,q.center,q.right] ∨ q.result = [q.left,q.right])

private theorem loss_ok {test : Sound → Sound → Bool} {pair : Sound → Sound → Prop}
    (ht : ∀ x z, test x z = true ↔ pair x z) (q : Loss) :
    loss test q = true ↔ LossSpec pair q := by
  simp [loss,LossSpec,cons_ok,ht,and_assoc,or_comm]

def yamPair (x z : Sound) := (decode .y 7).contains x && x == z

def YamPair (x z : Sound) :=
  x = z ∧ x ∈ [Sound.y,.v,.r,.l,.«ñ»,.m,.«ṅ»,.«ṇ»,.n]

-- coverage: 8.4.64 | exactYam | Optional loss of the first of two corresponding yams after a consonant.
-- reading: 8.4.64 | exactYam | Kaumudī yathāsaṅkhya pairing in the optional domain of the Kāśikā. | Three successive sounds, connectedness, proposed whole window. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactYam : RuleExact "8.4.64" (loss yamPair) (LossSpec YamPair) := by
  refine ⟨loss_ok ?_,⟨⟨.t,.y,.y,true,[.t,.y]⟩,rfl⟩,
    ⟨⟨.t,.m,.y,true,[.t,.y]⟩,rfl⟩⟩
  intro x z
  have h : decode .y 7 = [Sound.y,.v,.r,.l,.«ñ»,.m,.«ṅ»,.«ṇ»,.n] := by decide
  simp [yamPair,YamPair,h,and_comm]

/-- Use the fourth stop as the key for its entire oral row. Sibilants
are their own keys. Absence of a key never counts as a match. -/
def jharKey (x : Sound) : Option Sound :=
  if (decode .«ś» 13).contains x then some x else fourth x

def Jhar (x out : Sound) : Prop :=
  (x ∈ [Sound.«ś»,.«ṣ»,.s] ∧ x = out) ∨ Fourth x out

private theorem key_ok (x out : Sound) : jharKey x = some out ↔ Jhar x out := by
  have h : decode .«ś» 13 = [Sound.«ś»,.«ṣ»,.s] := by decide
  by_cases hx : x ∈ [Sound.«ś»,.«ṣ»,.s]
  · simp at hx
    rcases hx with rfl | rfl | rfl <;> simp [jharKey,h,Jhar,Fourth]
  · simp only [jharKey,h,List.contains_iff_mem,hx,if_false,Jhar,false_and,false_or,fourth_ok]

def jharPair (x z : Sound) := (jharKey x).any fun key => jharKey z == some key

def JharPair (x z : Sound) := ∃ key, Jhar x key ∧ Jhar z key

-- coverage: 8.4.65 | exactJhar | A consonant followed by two oral stops of the same row or by matching sibilants allows loss of the middle sound.
-- reading: 8.4.65 | exactJhar | Kāśikā optional loss before a savarṇa jhar, including matches across voice or aspiration. | Three successive sounds, connectedness, proposed whole window. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactJhar : RuleExact "8.4.65" (loss jharPair) (LossSpec JharPair) := by
  refine ⟨loss_ok ?_,⟨⟨.«ṇ»,.«ḍ»,.«ḍh»,true,[.«ṇ»,.«ḍh»]⟩,rfl⟩,
    ⟨⟨.r,.p,.t,true,[.r,.t]⟩,rfl⟩⟩
  intro x z
  simp only [jharPair,JharPair,← key_ok]
  cases jharKey x <;> simp


/-!
## Dependent pitch and final aperture

The two lists are successive nuclei outward from the selected nucleus
inside a single connected stretch. Their heads are the closest vowels,
skipping any intervening consonants. Each input tone precedes this pass.
The three named schools agree in letting 66 apply even where the others
prohibit it. Test 67 by comparing the actual computation against one of
these unblocked readings. This distinguishes an actual prohibition from
an unchanged tone that was never eligible.
-/

open B200 (School Accent Nucleus Aperture)

structure Pitch where
  left : List Nucleus
  target : Nucleus
  right : List Nucleus
  school : School
  result : Nucleus

def pitchAt (q : Pitch) (sch : School) :=
  B200.step sch (B200.nextTone q.left) q.target.tone (B200.nextTone q.right)

def pitchRun (q : Pitch) :=
  let changed := pitchAt q q.school
  changed != q.target.tone && q.result == {q.target with tone := changed}

def shieldRun (q : Pitch) :=
  pitchAt q q.school != pitchAt q .gargya && q.result == q.target

def NextIs (xs : List Nucleus) (tone : Accent) :=
  ∃ head tail, xs = head :: tail ∧ head.tone = tone

private theorem next_iff (xs : List Nucleus) (tone : Accent) :
    B200.nextTone xs = some tone ↔ NextIs xs tone := by
  cases xs <;> simp [B200.nextTone,NextIs]

def Eligible (q : Pitch) :=
  NextIs q.left .udatta ∧ q.target.tone = .anudatta

def Shield (q : Pitch) :=
  q.school = .common ∧ (NextIs q.right .udatta ∨ NextIs q.right .svarita)

def PitchSpec (q : Pitch) :=
  Eligible q ∧ ¬ Shield q ∧ q.result = {q.target with tone := .svarita}

def ShieldSpec (q : Pitch) :=
  Eligible q ∧ Shield q ∧ q.result = q.target

private def note (tone : Accent) : Nucleus := ⟨.a,.short,tone,false⟩

-- coverage: 8.4.66 | exactPitch | An anudātta after udātta becomes svarita exactly outside the prohibition of 8.4.67.
-- reading: 8.4.66 | exactPitch | Kāśikā dependent svarita, with the named schools distinguished. | Successive vowel nuclei within saṃhitā before this pass, school and proposed output nucleus. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactPitch : RuleExact "8.4.66" pitchRun PitchSpec := by
  refine ⟨?_,⟨⟨[note .udatta],note .anudatta,[],.common,note .svarita⟩,rfl⟩,
    ⟨⟨[note .udatta],note .anudatta,[note .svarita],.common,note .svarita⟩,rfl⟩⟩
  intro q
  simp only [pitchRun,pitchAt,B200.step,PitchSpec,Eligible,Shield,← next_iff]
  by_cases h : B200.nextTone q.left = some .udatta ∧ q.target.tone = .anudatta
  · rw [if_pos h]
    split <;> rename_i h' <;> simp [h,h',h.1,h.2]
  · simp [h]

-- coverage: 8.4.67 | exactPitchVeto | Only outside the three named schools, a following udātta or svarita keeps an eligible nucleus anudātta.
-- reading: 8.4.67 | exactPitchVeto | Kāśikā prohibition of dependent svarita where 66 would otherwise change the tone. | Successive vowel nuclei within saṃhitā, school and proposed output nucleus. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactPitchVeto : RuleExact "8.4.67" shieldRun ShieldSpec := by
  refine ⟨?_,⟨⟨[note .udatta],note .anudatta,[note .udatta],.common,note .anudatta⟩,rfl⟩,
    ⟨⟨[note .udatta],note .anudatta,[note .udatta],.galava,note .anudatta⟩,rfl⟩⟩
  intro q
  simp only [shieldRun,pitchAt,B200.step,ShieldSpec,Eligible,Shield,← next_iff]
  by_cases h : B200.nextTone q.left = some .udatta ∧ q.target.tone = .anudatta
  · rw [if_pos h,if_pos h]
    split <;> rename_i h' <;> simp [h,h']
  · simp [h]

/-- Aperture is compared only at the final transition from the grammatical
representation to pronunciation. The base identifies the vowel family,
so short, long and protracted a can all be proposed. -/
structure Finish where
  input : Nucleus
  original : Aperture
  observed : Nucleus × Option Aperture

def finish (q : Finish) :=
  let realized := B200.realize q.input
  q.original == .vivrta && realized.2 == some .samvrta && realized == q.observed

def FinishSpec (q : Finish) :=
  q.original = .vivrta ∧ q.input.base = .a ∧ q.input.quantity = .short ∧
    q.observed = (q.input,some Aperture.samvrta)

-- coverage: 8.4.68 | exactAperture | Restoration to saṃvṛta from vivṛta is confined to short a and preserves all other features.
-- reading: 8.4.68 | exactAperture | Kāśikā final pronunciation, all one-mora variants, excluding long and protracted a. | Vowel nucleus including quantity, grammatical openness and proposed final realization. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
theorem exactAperture : RuleExact "8.4.68" finish FinishSpec := by
  refine ⟨?_,⟨⟨note .udatta,.vivrta,(note .udatta,some .samvrta)⟩,rfl⟩,
    ⟨⟨⟨.a,.long,.udatta,false⟩,.vivrta,(⟨.a,.long,.udatta,false⟩,some .samvrta)⟩,rfl⟩⟩
  intro q
  simp only [finish,FinishSpec,Bool.and_eq_true,beq_iff_eq,(B200.onlyShortA q.input).2.1]
  constructor
  · rintro ⟨⟨ho,ha,hs⟩,hout⟩
    exact ⟨ho,ha,hs,by rw [← hout]; simp [B200.realize,ha,hs]⟩
  · rintro ⟨ho,ha,hs,hout⟩
    exact ⟨⟨ho,ha,hs⟩,by rw [hout]; simp [B200.realize,ha,hs]⟩


end Panini.Certified.Consonants
