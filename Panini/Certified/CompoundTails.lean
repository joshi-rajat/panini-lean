import Panini.RuleExact
import Panini.Certified.CompoundsFinal

/-!
# Endings of compounds, the end of 5.4

The numbered readings follow the Puṣpā Kāśikā,
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
Specific comments identify supplements or variant readings. A query concerns
*one* prescription on a compound that already exists. As in CompoundsFinal,
a normal instruction states its own proposal before separate exceptions.
An optional rule offers both outcomes. An inapplicable rule offers none.

The frame of 5.4.68 supplies the kind, every earlier member, the immediately
preceding member and the final one. Keys are unaccented SLP1 at the input to
the operation, with lexical citations for members that have not yet undergone
sandhi or shortening. For example dus denotes the particle even before h,
and naY the negative particle. Use ud for the prādi item before final
devoicing. Complex members have a single key at the compound node in question.
Lexical tests below refer to the cited lexeme, including its gender variants
where applicable. Technical features, register, referents, membership of
grammatical classes and semantic relations are independent analyses. They
are not recovered by guessing from the surface string.

An affix is attached inside the same compound and still bears its markers.
In a substitution, we record both the nominated substitute and the new
letters in the affected member after its markers are removed. This matters
for datṛ and for the ṅ-marked final replacements. The two intermediate
operations do not presuppose vowel sandhi, later elisions, inflection,
accent or any of the independently specified changes of the first member.
-/

namespace Panini.Certified.CompoundTails

open CompoundsFinal (Frame Kind Suffix Piece Result attach bare)

inductive Substitute where
  | nas | gra | jnu | anang | ning | i | datr | hrd | lopa
  deriving DecidableEq, Repr

/-- The locus of 5.4.129 is the whole jānu. The ṅ-markers of
anaṅ and niṅ select just the final sound. In the SLP1 encoding
one phoneme occupies one character. -/
def replace (r : String) : Substitute → String
  | .nas => "nas"
  | .gra => "gra"
  | .jnu => "jYu"
  | .anang => r.dropRight 1 ++ "an"
  | .ning => r.dropRight 1 ++ "ni"
  | .i => r.dropRight 1 ++ "i"
  | .datr => "dat"
  | .hrd => "hfd"
  | .lopa => r.dropRight 1

inductive Step where
  | affix (s : Suffix)
  | change (m : Substitute)
  | changeAndAdd (m : Substitute) (s : Suffix)
  deriving DecidableEq

abbrev Output := Result × Option Substitute

def retain (f : Frame) : Output := (bare f, none)

def applyStep (f : Frame) : Step → Output
  | .affix s => (attach f s, none)
  | .change m => (bare {f with right := replace f.right m}, some m)
  | .changeAndAdd m s => (attach {f with right := replace f.right m} s, some m)

inductive Link where
  | reciprocalLocation | reciprocalInstrument | other
  deriving DecidableEq

inductive Smell where
  | intrinsic | extrinsic | smallAmount | other
  deriving DecidableEq

inductive Relative where
  | friend | enemy | other
  deriving DecidableEq

inductive Jambha where
  | food | tooth | other
  deriving DecidableEq

inductive Number where
  | sg | du | pl
  deriving DecidableEq

structure Facts where
  /-- External referent of the whole bahuvrīhi. -/
  feminine : Bool := false
  /-- Technical status of the final member in the intended sense. -/
  svanga : Bool := false
  timber : Bool := false
  fingerLikeParts : Bool := false
  /-- The last member's derivation and reference, as distinct from
  the gender of the external referent. -/
  ordinalAffix : Bool := false
  finalFeminine : Bool := false
  ordinalInReferent : Bool := false
  star : Bool := false
  pradi : Bool := false
  goodActivity : Bool := false
  corners : Bool := false
  ox : Bool := false
  jambha : Jambha := .other
  wound : Bool := false
  hunter : Bool := false
  link : Link := .other
  smell : Smell := .other
  /-- Optional internal segmentation of the preceding member.
  An empty list denotes an unanalyzed simple word. -/
  leftParts : List String := []
  indicatesAge : Bool := false
  condition : Bool := false
  mountain : Bool := false
  palate : Bool := false
  relation : Relative := .other
  finalNumber : Number := .sg
  nadi : Bool := false
  iyas : Bool := false
  praise : Bool := false
  weavingRodRemoved : Bool := false

structure Query where
  f : Frame
  out : Output
  a : Facts := {}

def proposals (f : Frame) (edit : Step) (choice licensed : Bool) : List Output :=
  if licensed then
    applyStep f edit :: (if choice then [retain f] else [])
  else []

abbrev Test := Frame → Facts → Bool

def run (k : Kind) (e : Step) (opt : Bool) (test : Test) (q : Query) :=
  (proposals q.f e opt (q.f.kind == k && test q.f q.a)).contains q.out

/-- Declarative check from the right edge of the proposed constituent.
In particular its *whole* earlier content must survive. -/
def Realizes (q : Query) (stem : String) (m : Option Substitute) (s : Option Suffix) : Prop :=
  q.out.2 = m ∧ q.out.1.kind = q.f.kind ∧
    q.out.1.items.reverse =
      (s.toList.map Piece.suffix) ++
        (.member stem :: .member q.f.left :: q.f.earlier.reverse.map Piece.member)

def Unchanged (q : Query) := Realizes q q.f.right none none
def Added (q : Query) (s : Suffix) := Realizes q q.f.right none (some s)
def Replaced (q : Query) (r : String) (m : Substitute) := Realizes q r (some m) none

private theorem same_iff (q : Query) : q.out = retain q.f ↔ Unchanged q := by
  rcases q with ⟨f,⟨r,m⟩,a⟩
  simp only [retain, Prod.mk.injEq, Unchanged, Realizes, Result.ext_iff]
  rw [← List.reverse_inj]
  simp [bare, CompoundsFinal.members, List.map_reverse, and_assoc, and_comm, and_left_comm]

private theorem done_iff (q : Query) (e : Step) :
    q.out = applyStep q.f e ↔
      match e with
      | .affix s => Added q s
      | .change m => Replaced q (replace q.f.right m) m
      | .changeAndAdd m s => Realizes q (replace q.f.right m) (some m) (some s) := by
  rcases q with ⟨f,⟨r,m⟩,a⟩
  cases e <;>
    simp only [applyStep, Prod.mk.injEq, Added, Replaced, Realizes, Result.ext_iff]
  all_goals
    rw [← List.reverse_inj]
    simp [attach, bare, CompoundsFinal.members, List.map_reverse, and_assoc, and_comm,
      and_left_comm]

private theorem required (k : Kind) (e : Step) (t : Test) (q : Query) :
    run k e false t q = true ↔
      q.f.kind = k ∧ t q.f q.a = true ∧ q.out = applyStep q.f e := by
  simp [run, proposals, and_assoc]

private theorem optional (k : Kind) (e : Step) (t : Test) (q : Query) :
    run k e true t q = true ↔
      q.f.kind = k ∧ t q.f q.a = true ∧ (q.out = applyStep q.f e ∨ Unchanged q) := by
  simp [run, proposals, same_iff, and_assoc]

private def bahu (l r : String) : Frame := {kind := .bahu, left := l, right := r}
private def adverb (l r : String) : Frame := {kind := .avyayi, left := l, right := r}
private def withStep (f : Frame) (e : Step) (a : Facts := {}) : Query :=
  ⟨f,applyStep f e,a⟩
private def without (f : Frame) (a : Facts := {}) : Query := ⟨f,retain f,a⟩

/-! ## The last two avyayībhāva instructions

The Kāśikā continues anyatarasyām, not a requirement of neuter gender.
The stop test concerns the lexical end before the tripādī. Śaradādi
at 5.4.107 supplies a more specific mandatory instruction for its own
members, which is independent of this general option.
-/

def stop (f : Frame) (_ : Facts) :=
  f.right.toList.getLast?.any ("JBGQDjbgqdKPCWTcwtkp" : String).toList.contains

def Jhay (s : String) :=
  ∃ front z, s.toList = front ++ [z] ∧
    (z ∈ "kKgG".toList ∨ z ∈ "cCjJ".toList ∨ z ∈ "wWqQ".toList ∨
      z ∈ "tTdD".toList ∨ z ∈ "pPbB".toList)

private theorem stop_iff (f : Frame) (a : Facts) : stop f a = true ↔ Jhay f.right := by
  have chars (c : Char) :
      "JBGQDjbgqdKPCWTcwtkp".toList.contains c = true ↔
      (c ∈ "kKgG".toList ∨ c ∈ "cCjJ".toList ∨ c ∈ "wWqQ".toList ∨
       c ∈ "tTdD".toList ∨ c ∈ "pPbB".toList) := by
    change ['J','B','G','Q','D','j','b','g','q','d','K','P','C','W','T','c','w','t','k','p'].contains c = true ↔
      (c ∈ ['k','K','g','G'] ∨ c ∈ ['c','C','j','J'] ∨ c ∈ ['w','W','q','Q'] ∨
       c ∈ ['t','T','d','D'] ∨ c ∈ ['p','P','b','B'])
    simp [or_assoc, or_comm, or_left_comm]
  unfold Jhay stop
  constructor
  · cases e : f.right.toList.getLast? with
    | none => simp
    | some z =>
      obtain ⟨front,h⟩ := List.getLast?_eq_some_iff.mp e
      exact fun hz => ⟨front,z,h,(chars z).mp hz⟩
  · rintro ⟨front,z,h,hz⟩
    rw [h,List.getLast?_concat]
    exact (chars z).mpr hz

def stopsSpec (q : Query) :=
  q.f.kind = .avyayi ∧ Jhay q.f.right ∧ (Added q .tac ∨ Unchanged q)

-- coverage: 5.4.111 | exactStops | Offer ṭac or no suffix on a jhay-final avyayībhāva.
-- reading: 5.4.111 | exactStops | Kāśikā reads jhay as a pratyāhāra, with anyatarasyām inherited, before the special mandatory śaradādi cases at 5.4.107. | Compound kind, final stem in phonemic SLP1, remaining members and proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactStops : RuleExact "5.4.111" (run .avyayi (.affix .tac) true stop) stopsSpec := by
  constructor
  · intro q
    simp [optional,stop_iff,done_iff,stopsSpec]
  · exact ⟨without (adverb "upa" "samiD"),by decide⟩
  · exact ⟨withStep (adverb "upa" "tapas") (.affix .tac),by decide⟩

def rightIs (s : String) (f : Frame) (_ : Facts) := f.right == s

def giriSpec (q : Query) :=
  q.f.kind = .avyayi ∧ q.f.right = "giri" ∧ (Added q .tac ∨ Unchanged q)

-- coverage: 5.4.112 | exactGiri | Give giri-final avyayībhāvas the same two ṭac alternatives.
-- reading: 5.4.112 | exactGiri | Kāśikā takes Senaka as an honorific and retains the choice. | Compound type, lexical final member and complete output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactGiri : RuleExact "5.4.112" (run .avyayi (.affix .tac) true (rightIs "giri")) giriSpec := by
  constructor
  · intro q
    simp [optional,rightIs,done_iff,giriSpec]
  · exact ⟨withStep (adverb "antar" "giri") (.affix .tac),by decide⟩
  · exact ⟨without (bahu "mahA" "giri"),by decide⟩

/-! ## Suffixes for bahuvrīhis

The heading introduced in 5.4.113 lasts to the end of the pāda.
The test svanga is the technical body-part classification of the use,
so a cart's sakthi and the eye of sugar cane are distinct from the
corresponding limbs. In 5.4.114 the referent of the whole is wood,
with finger-like projections, as opposed to measurement in fingers.
-/

def sac := Suffix.further "zac"
def sa := Suffix.further "za"
def ap := Suffix.further "ap"
def asic := Suffix.further "asic"
def anic := Suffix.further "anic"
def ic := Suffix.further "ic"
def kap := Suffix.further "kap"

def fromPair (ls rs : List String) (f : Frame) (_ : Facts) :=
  ls.contains f.left && rs.contains f.right

def limbs (f : Frame) (a : Facts) := a.svanga && ["sakTi","akzi"].contains f.right

def limbsSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.a.svanga = true ∧
  (q.f.right = "sakTi" ∨ q.f.right = "akzi") ∧ Added q sac

-- coverage: 5.4.113 | exactLimbs | Insert ṣac in bahuvrīhis with anatomical sakthi or akṣi.
-- reading: 5.4.113 | exactLimbs | Kāśikā requires the last member, in either lexical case, to denote a svāṅga. The basic instruction precedes special 5.4.121. | Members, compound designation, technical body-part sense and marked suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactLimbs : RuleExact "5.4.113" (run .bahu (.affix sac) false limbs) limbsSpec := by
  constructor
  · intro q
    simp [required,limbs,done_iff,limbsSpec,and_assoc]
  · exact ⟨withStep (bahu "lohita" "akzi") (.affix sac) {svanga := true},by decide⟩
  · exact ⟨withStep (bahu "dIrGa" "sakTi") (.affix sac),by decide⟩

def fingers (f : Frame) (a : Facts) := f.right == "aNguli" && a.timber && a.fingerLikeParts

def fingersSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "aNguli" ∧ q.a.timber = true ∧
    q.a.fingerLikeParts = true ∧ Added q sac

-- coverage: 5.4.114 | exactFingers | Extend ṣac to aṅguli when the compound describes fingered wood.
-- reading: 5.4.114 | exactFingers | Kāśikā distinguishes the implement with finger-like parts from a measured length of wood and from a hand. | Compound class, last lexeme, referent and part relation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactFingers : RuleExact "5.4.114" (run .bahu (.affix sac) false fingers) fingersSpec := by
  constructor
  · intro q
    simp [required,done_iff,fingers,fingersSpec,and_assoc]
  · exact ⟨withStep (bahu "dvi" "aNguli") (.affix sac)
      {timber := true, fingerLikeParts := true},by decide⟩
  · exact ⟨withStep (bahu "paYca" "aNguli") (.affix sac) {fingerLikeParts := true},by decide⟩

def headsSpec (q : Query) :=
  q.f.kind = .bahu ∧ (q.f.left = "dvi" ∨ q.f.left = "tri") ∧
    q.f.right = "mUrDan" ∧ Added q sa

-- coverage: 5.4.115 | exactHeads | Add ṣa after mūrdhan preceded by dvi or tri.
-- reading: 5.4.115 | exactHeads | Kāśikā on the distinct marker inventory of ṣa, without the c of ṣac. | Bahuvrīhi status, two rightmost lexical members and proposed affix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactHeads : RuleExact "5.4.115"
    (run .bahu (.affix sa) false (fromPair ["dvi","tri"] ["mUrDan"])) headsSpec := by
  constructor
  · intro q
    simp [required,done_iff,fromPair,headsSpec,and_assoc]
  · exact ⟨withStep (bahu "tri" "mUrDan") (.affix sa),by decide⟩
  · exact ⟨withStep (bahu "dvi" "mUrDan") (.affix sac),by decide⟩

/-- Ordinal status comes from the derivational suffix, not a list
of spelled-out numerals. In the negative example the fifth night
belongs to a fortnight. The fortnight itself is not one of the nights.
The two netṛ supplements are included. The separate ṭhac prescription
in the discussion of māsa does not concern ap. -/
def principal (f : Frame) (a : Facts) :=
  f.right == "pramARI" || (a.ordinalAffix && a.finalFeminine && a.ordinalInReferent) ||
    (f.right == "netf" && (a.star || f.vedic))

def principalSpec (q : Query) :=
  q.f.kind = .bahu ∧
   (q.f.right = "pramARI" ∨
    (q.a.ordinalAffix = true ∧ q.a.finalFeminine = true ∧ q.a.ordinalInReferent = true) ∨
    (q.f.right = "netf" ∧ q.a.star = true) ∨
    (q.f.right = "netf" ∧ q.f.vedic = true)) ∧ Added q ap

-- coverage: 5.4.116 | exactPrincipal | Insert ap with a principal feminine ordinal or pramāṇī and in the two netṛ supplements.
-- reading: 5.4.116 | exactPrincipal | Kāśikā includes an ordinal among the intended referents, takes pramāṇī lexically, and adds netṛ with a nakṣatra or in Vedic use. | Gender and affix of the last member, referential inclusion, lexical keys, asterism sense of the preceding member and register. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactPrincipal : RuleExact "5.4.116"
    (run .bahu (.affix ap) false principal) principalSpec := by
  constructor
  · intro q
    simp [required,done_iff,principal,principalSpec,and_or_left,or_assoc,and_assoc]
  · exact ⟨withStep (bahu "kalyARI" "paYcamI") (.affix ap)
      {ordinalAffix := true,finalFeminine := true,ordinalInReferent := true},by decide⟩
  · exact ⟨withStep (bahu "kalyARI" "paYcamI") (.affix ap)
      {ordinalAffix := true,finalFeminine := true},by decide⟩

def hairSpec (q : Query) :=
  q.f.kind = .bahu ∧ (q.f.left = "antar" ∨ q.f.left = "bahis") ∧
    q.f.right = "loman" ∧ Added q ap

-- coverage: 5.4.117 | exactHair | Add ap to loman after antar or bahis.
-- reading: 5.4.117 | exactHair | Kāśikā continues ap with these two adjacent predecessors in a bahuvrīhi. | Compound classification and lexical members before sandhi. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactHair : RuleExact "5.4.117"
    (run .bahu (.affix ap) false (fromPair ["antar","bahis"] ["loman"])) hairSpec := by
  constructor
  · intro q
    simp [required,fromPair,done_iff,hairSpec,and_assoc]
  · exact ⟨withStep (bahu "bahis" "loman") (.affix ap),by decide⟩
  · exact ⟨without (bahu "antar" "loman"),by decide⟩

/-! The sandhied opening of 118 is segmented ac + nāsikāyāḥ,
not a prescription of aÑ. The operation performs *both* the stem
replacement and the affixation. For 118 the distinct khura and khara
supplement and the nigama stipulations are separate instructions.
For 119 we include the vi supplement explicitly. Nyāsa takes the
label upasarga to pick out the prādi series even without a verb
governing the prefix. See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.119.htm.
-/

def nasalName (f : Frame) (_ : Facts) := f.name && f.right == "nAsikA" && f.left != "sTUla"

def noseSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.name = true ∧ q.f.right = "nAsikA" ∧
  q.f.left ≠ "sTUla" ∧ Realizes q "nas" (some .nas) (some .ac)

-- coverage: 5.4.118 | exactNose | Change nāsikā to nas and append ac in a name except after sthūla.
-- reading: 5.4.118 | exactNose | Kāśikā takes saṃjñā of the entire compound and excludes immediate sthūla, before the separate khura, khara and nigama supplements. | Whole-compound naming sense, type, last two members and output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.118.htm
theorem exactNose : RuleExact "5.4.118"
    (run .bahu (.changeAndAdd .nas .ac) false nasalName) noseSpec := by
  constructor
  · intro q
    simp [required,nasalName,done_iff,noseSpec,replace,and_assoc]
  · exact ⟨withStep {bahu "dru" "nAsikA" with name := true} (.changeAndAdd .nas .ac),by decide⟩
  · exact ⟨withStep {bahu "sTUla" "nAsikA" with name := true} (.changeAndAdd .nas .ac),by decide⟩

def nasalPreverb (q : Query) :=
  let base : Test := fun f a => a.pradi && f.right == "nAsikA"
  let m := if q.f.left == "vi" then Substitute.gra else .nas
  run .bahu (.changeAndAdd m .ac) false base q

def preverbSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.a.pradi = true ∧ q.f.right = "nAsikA" ∧
    ((q.f.left = "vi" ∧ Realizes q "gra" (some .gra) (some .ac)) ∨
     (q.f.left ≠ "vi" ∧ Realizes q "nas" (some .nas) (some .ac)))

-- coverage: 5.4.119 | exactNasalPreverb | Add ac to the nasal replacement following a prādi item, using gra after vi.
-- reading: 5.4.119 | exactNasalPreverb | Kāśikā and Nyāsa release the naming requirement and keep ac even for the special replacement after vi. | Lexical prādi membership of the preceding member, compound class, last two lexical identities. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.119.htm
theorem exactNasalPreverb : RuleExact "5.4.119" nasalPreverb preverbSpec := by
  constructor
  · intro q
    by_cases h : q.f.left = "vi" <;>
      simp [nasalPreverb,required,done_iff,h,preverbSpec,replace,and_assoc]
  · exact ⟨withStep (bahu "vi" "nAsikA") (.changeAndAdd .gra .ac) {pradi := true},by decide⟩
  · exact ⟨withStep (bahu "vi" "nAsikA") (.changeAndAdd .nas .ac) {pradi := true},by decide⟩

/-! In 120 whole expressions are stipulated. Here, exceptionally, the
result includes the contraction of the final member in the citation.
For prātar, śvas and divā we remove the ṭi portion. For the nouns
kukṣi and aśri we drop final i. For pāda the result has pad. The
suffix remains explicit. Nyāsa construes su as qualifying the
action at that time. Bālamanoramā explains that divā is indeclinable,
śāri a bird, aśri a corner and eṇī a doe. See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.120.htm.
-/

def fixedPair (f : Frame) (a : Facts) :=
  (f.left == "su" && ["prAtar","Svas","divA"].contains f.right && a.goodActivity) ||
  (f.left == "SAri" && f.right == "kukzi" && f.comparison == .leftStandard) ||
  (f.left == "catur" && f.right == "aSri" && a.corners) ||
  (f.right == "pAda" && f.comparison == .leftStandard &&
    (["eRI","aja"].contains f.left || (f.left == "prozWa" && a.ox)))

def reduced (r : String) :=
  if r == "pAda" then "pad"
  else if ["prAtar","Svas"].contains r then r.dropRight 2 else r.dropRight 1

def fixed (q : Query) :=
  q.f.kind == .bahu && q.f.earlier.isEmpty && fixedPair q.f q.a &&
    q.out == (attach {q.f with right := reduced q.f.right} .ac, none)

def stipulation (f : Frame) (a : Facts) (s : String) :=
  (f.left = "su" ∧ a.goodActivity = true ∧
    ((f.right = "prAtar" ∧ s = "prAt") ∨ (f.right = "Svas" ∧ s = "Sv") ∨
     (f.right = "divA" ∧ s = "div"))) ∨
  (f.left = "SAri" ∧ f.right = "kukzi" ∧ f.comparison = .leftStandard ∧ s = "kukz") ∨
  (f.left = "catur" ∧ f.right = "aSri" ∧ a.corners = true ∧ s = "aSr") ∨
  (f.right = "pAda" ∧ f.comparison = .leftStandard ∧
    (f.left = "eRI" ∨ f.left = "aja" ∨ f.left = "prozWa" ∧ a.ox = true) ∧ s = "pad")

private theorem stip_iff (f : Frame) (a : Facts) (s : String) :
    fixedPair f a = true ∧ reduced f.right = s ↔ stipulation f a s := by
  simp only [fixedPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false, stipulation]
  constructor
  · rintro ⟨((⟨⟨hs,ht⟩,ha⟩|⟨⟨hl,hr⟩,hc⟩)|⟨⟨hl,hr⟩,hc⟩)|⟨⟨hr,hc⟩,hl⟩,rfl⟩
    · refine .inl ⟨hs,ha,?_⟩
      rcases ht with h|h|h
      · exact .inl ⟨h,by rw [h]; decide⟩
      · exact .inr (.inl ⟨h,by rw [h]; decide⟩)
      · exact .inr (.inr ⟨h,by rw [h]; decide⟩)
    · exact .inr (.inl ⟨hl,hr,hc,by rw [hr]; decide⟩)
    · exact .inr (.inr (.inl ⟨hl,hr,hc,by rw [hr]; decide⟩))
    · exact .inr (.inr (.inr ⟨hr,hc,by simpa [or_assoc] using hl,by rw [hr]; decide⟩))
  · rintro (⟨h,ha,ht⟩|⟨hl,hr,hc,rfl⟩|⟨hl,hr,hc,rfl⟩|⟨hr,hc,hl,rfl⟩)
    · rcases ht with ⟨h₁,rfl⟩|⟨h₁,rfl⟩|⟨h₁,rfl⟩ <;>
        exact ⟨.inl (.inl (.inl ⟨⟨h,by simp [h₁]⟩,ha⟩)),by rw [h₁]; decide⟩
    · exact ⟨.inl (.inl (.inr ⟨⟨hl,hr⟩,hc⟩)),by rw [hr]; decide⟩
    · exact ⟨.inl (.inr ⟨⟨hl,hr⟩,hc⟩),by rw [hr]; decide⟩
    · exact ⟨.inr ⟨⟨hr,hc⟩,by simpa [or_assoc] using hl⟩,by rw [hr]; decide⟩

def fixedSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.earlier = [] ∧
    ∃ s, stipulation q.f q.a s ∧ Realizes q s none (some .ac)

-- coverage: 5.4.120 | exactStipulated | Form the eight fixed ac compounds, including the stipulated final-member changes.
-- reading: 5.4.120 | exactStipulated | Kāśikā's full list with Nyāsa on the good activity and the Bālamanoramā treatment of ṭi, final i and pāda. | Whole pairs of lexical entries, referents, interpretation of su and comparison standard. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.120.htm
theorem exactStipulated : RuleExact "5.4.120" fixed fixedSpec := by
  constructor
  · intro q
    have end_iff (s : String) :
        q.out = (attach {q.f with right := s} .ac, none) ↔ Realizes q s none (some .ac) :=
      done_iff {q with f := {q.f with right := s}} (.affix .ac)
    simp [fixed,fixedSpec,end_iff,← stip_iff,and_assoc]
  · exact ⟨⟨bahu "su" "prAtar", (attach (bahu "su" "prAt") .ac,none),
       {goodActivity := true}⟩, by decide⟩
  · exact ⟨withStep (bahu "su" "kukzi") (.affix .ac),by decide⟩

def trio := ["naY","dus","su"]
def FirstOfThree (s : String) := s = "naY" ∨ s = "dus" ∨ s = "su"

def ploughSpec (q : Query) :=
  q.f.kind = .bahu ∧ FirstOfThree q.f.left ∧
    (q.f.right = "hali" ∨ q.f.right = "sakTi") ∧ (Added q .ac ∨ Unchanged q)

-- coverage: 5.4.121 | exactPlough | Give ac or no affix with hali and sakthi after nañ, dus or su.
-- reading: 5.4.121 | exactPlough | Kāśikā's sakthi reading agrees with the pinned lemma. Hali is the i-stem. Śakti belongs to an alternative text. | Bahuvrīhi analysis, whole member citations and complete output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.121.htm
theorem exactPlough : RuleExact "5.4.121"
    (run .bahu (.affix .ac) true (fromPair trio ["hali","sakTi"])) ploughSpec := by
  constructor
  · intro q
    simp [optional,done_iff,fromPair,trio,FirstOfThree,ploughSpec,and_assoc]
  · exact ⟨without (bahu "naY" "sakTi"),by decide⟩
  · exact ⟨withStep (bahu "su" "Sakti") (.affix .ac),by decide⟩

/-- The Bālamanoramā reads nityam as making the discontinuation
of the preceding option clear. The Kāśikā instead sees an indication
of use elsewhere, citing alpamedhas. -/
def childrenSpec (q : Query) :=
  q.f.kind = .bahu ∧ FirstOfThree q.f.left ∧
    (q.f.right = "prajA" ∨ q.f.right = "meDA") ∧ Added q asic

-- coverage: 5.4.122 | exactChildren | Require asic on prajā and medhā after the three inherited first members.
-- reading: 5.4.122 | exactChildren | Bālamanoramā takes nityam to end the option while retaining nañ, dus and su. | Bahuvrīhi analysis, lexical pair and proposed output before marker deletion. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.122.htm
theorem exactChildren : RuleExact "5.4.122"
    (run .bahu (.affix asic) false (fromPair trio ["prajA","meDA"])) childrenSpec := by
  constructor
  · intro q
    simp [required,done_iff,fromPair,trio,FirstOfThree,childrenSpec,and_assoc]
  · exact ⟨withStep (bahu "dus" "meDA") (.affix asic),by decide⟩
  · exact ⟨without (bahu "dus" "meDA"),by decide⟩

def offspring (f : Frame) (_ : Facts) :=
  f.earlier.isEmpty && f.left == "bahu" && f.right == "prajA" && f.vedic

def offspringSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.earlier = [] ∧ q.f.left = "bahu" ∧
    q.f.right = "prajA" ∧ q.f.vedic = true ∧ Added q asic

-- coverage: 5.4.123 | exactManyChildren | Supply asic for the Vedic bahu and prajā formation.
-- reading: 5.4.123 | exactManyChildren | Kāśikā's whole bahuprajāḥ stipulation with asic of 5.4.122, specifically in chandas. | Register, whole lexical pair, compound class and proposed compound-final suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactManyChildren : RuleExact "5.4.123"
    (run .bahu (.affix asic) false offspring) offspringSpec := by
  constructor
  · intro q
    simp [required,done_iff,offspring,offspringSpec,and_assoc]
  · exact ⟨withStep {bahu "bahu" "prajA" with vedic := true} (.affix asic),by decide⟩
  · exact ⟨withStep (bahu "bahu" "prajA") (.affix asic),by decide⟩

def singlePrior (f : Frame) (_ : Facts) := f.earlier.isEmpty && f.right == "Darma"

def dharmaSpec (q : Query) :=
  q.f.kind = .bahu ∧ (q.f.earlier ++ [q.f.left]).length = 1 ∧
    q.f.right = "Darma" ∧ Added q anic

-- coverage: 5.4.124 | exactDharma | Add anic to dharma following exactly one member at this node.
-- reading: 5.4.124 | exactDharma | Bālamanoramā takes kevala to exclude an intervening middle member. Thus parama plus sva plus dharma is excluded. | Top-level member sequence, actual lexical final and compound kind. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.124.htm
theorem exactDharma : RuleExact "5.4.124"
    (run .bahu (.affix anic) false singlePrior) dharmaSpec := by
  constructor
  · intro q
    simp [required,done_iff,singlePrior,dharmaSpec,and_assoc]
  · exact ⟨withStep (bahu "priya" "Darma") (.affix anic),by decide⟩
  · exact ⟨withStep {bahu "sva" "Darma" with earlier := ["parama"]} (.affix anic),by decide⟩

def jaws (f : Frame) (a : Facts) :=
  f.right == "jamBa" && ["su","harita","tfRa","soma"].contains f.left &&
    match a.jambha with
    | .food => true
    | .tooth => !["tfRa","soma"].contains f.left || f.comparison == .leftStandard
    | .other => false

def jawsSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "jamBa" ∧
    (q.f.left = "su" ∨ q.f.left = "harita" ∨ q.f.left = "tfRa" ∨ q.f.left = "soma") ∧
    (q.a.jambha = .food ∨ (q.a.jambha = .tooth ∧
      ((q.f.left = "tfRa" ∨ q.f.left = "soma") → q.f.comparison = .leftStandard))) ∧
    Added q anic

-- coverage: 5.4.125 | exactJambha | The four specified predecessors yield anic with jambha in its food and tooth readings.
-- reading: 5.4.125 | exactJambha | Kāśikā with Nyāsa requires comparison for tṛṇa or soma in the tooth reading. Bālamanoramā identifies the stipulated ending as anic. | Adjacent members of the bahuvrīhi, sense of jambha and comparison relation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.125.htm
theorem exactJambha : RuleExact "5.4.125" (run .bahu (.affix anic) false jaws) jawsSpec := by
  constructor
  · intro q
    cases h : q.a.jambha <;> simp [required,done_iff,jaws,jawsSpec,h,and_assoc]
    intro _ _ _ _
    rw [← not_or]
    by_cases hx : q.f.left = "tfRa" ∨ q.f.left = "soma" <;> simp only [hx] <;> simp
  · exact ⟨withStep (bahu "tfRa" "jamBa") (.affix anic) {jambha := .food},by decide⟩
  · exact ⟨withStep (bahu "soma" "jamBa") (.affix anic) {jambha := .tooth},by decide⟩

def hunt (f : Frame) (a : Facts) :=
  f.earlier.isEmpty && f.left == "dakziRa" && f.right == "Irma" && a.wound && a.hunter

def huntSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.earlier = [] ∧ q.f.left = "dakziRa" ∧
    q.f.right = "Irma" ∧ q.a.wound = true ∧ q.a.hunter = true ∧ Added q anic

-- coverage: 5.4.126 | exactHunter | Supply anic to dakṣiṇa and īrma in the hunter-wound reading.
-- reading: 5.4.126 | exactHunter | Kāśikā and Bālamanoramā specify the right-side wound inflicted by a hunter. A wound from illness and a cart's īrma are excluded. | Whole pair, kind, wound sense, hunter as its agent and proposed ending. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.126.htm
theorem exactHunter : RuleExact "5.4.126" (run .bahu (.affix anic) false hunt) huntSpec := by
  constructor
  · intro q
    simp [required,done_iff,hunt,huntSpec,and_assoc]
  · exact ⟨withStep (bahu "dakziRa" "Irma") (.affix anic)
      {wound := true, hunter := true},by decide⟩
  · exact ⟨withStep (bahu "dakziRa" "Irma") (.affix anic) {wound := true},by decide⟩

def exchange (f : Frame) (a : Facts) :=
  f.earlier.isEmpty && f.left == f.right && a.link != .other

def exchangeSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.earlier = [] ∧ q.f.left = q.f.right ∧
   (q.a.link = .reciprocalLocation ∨ q.a.link = .reciprocalInstrument) ∧ Added q ic

-- coverage: 5.4.127 | exactExchange | Append ic to a reciprocal bahuvrīhi formed with identical members.
-- reading: 5.4.127 | exactExchange | Kāśikā identifies the 2.2.27 construction with reciprocal locative or instrumental participants. Lengthening and the further designation at 2.1.17 are independent. | Pre-lengthening repeated forms, compound class and reciprocal event roles. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.127.htm
theorem exactExchange : RuleExact "5.4.127"
    (run .bahu (.affix ic) false exchange) exchangeSpec := by
  constructor
  · intro q
    cases e : q.a.link <;> simp [required,done_iff,exchange,exchangeSpec,e,and_assoc]
  · exact ⟨withStep (bahu "keSa" "keSa") (.affix ic) {link := .reciprocalLocation},by decide⟩
  · exact ⟨withStep (bahu "dvi" "daRqa") (.affix ic) {link := .reciprocalInstrument},by decide⟩

/-! ## Replacing the last member or one sound of it

Nyāsa at https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.129.htm and https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.131.htm distinguishes whole jānu
replacement from the ṅit final replacement. Here UDa + an precedes
6.1.97, Danu + an precedes 6.1.77 and jAy + ni precedes 6.1.66.
Those intermediate spellings are deliberate. None is a declined word.
-/

def ending (key : String) (more : Test) : Test :=
  fun f a => f.right == key && more f a

private theorem changed (x y : String) (m : Substitute) (h : replace x m = y)
    (t : Test) (q : Query) :
    run .bahu (.change m) false (ending x t) q = true ↔
      q.f.kind = .bahu ∧ q.f.right = x ∧ t q.f q.a = true ∧ Replaced q y m := by
  by_cases r : q.f.right = x <;> simp [required,ending,done_iff,r,h]

private theorem alternate (x y : String) (m : Substitute) (h : replace x m = y)
    (t : Test) (q : Query) :
    run .bahu (.change m) true (ending x t) q = true ↔
      q.f.kind = .bahu ∧ q.f.right = x ∧ t q.f q.a = true ∧
        (Replaced q y m ∨ Unchanged q) := by
  by_cases r : q.f.right = x <;> simp [optional,ending,done_iff,r,h]

def afterWords (ls : List String) (f : Frame) (_ : Facts) := ls.contains f.left

def kneeSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "jAnu" ∧
    (q.f.left = "pra" ∨ q.f.left = "sam") ∧ Replaced q "jYu" .jnu

-- coverage: 5.4.129 | exactKnee | Replace the entire jānu member by jñu after pra or sam.
-- reading: 5.4.129 | exactKnee | Kāśikā and Nyāsa take the dual genitive as marking a replacement for the two environments. | Lexical members of the bahuvrīhi before sandhi, complete resulting constituent and substitution identity. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.129.htm
theorem exactKnee : RuleExact "5.4.129"
    (run .bahu (.change .jnu) false (ending "jAnu" (afterWords ["pra","sam"]))) kneeSpec := by
  constructor
  · intro q
    rw [changed _ "jYu" _ (by decide)]
    simp [afterWords,kneeSpec]
  · exact ⟨withStep (bahu "sam" "jAnu") (.change .jnu),by decide⟩
  · exact ⟨without (bahu "pra" "jAnu"),by decide⟩

def raisedSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "jAnu" ∧ q.f.left = "UrDva" ∧
    (Replaced q "jYu" .jnu ∨ Unchanged q)

-- coverage: 5.4.130 | exactRaised | Either retain jānu or replace it by jñu after ūrdhva.
-- reading: 5.4.130 | exactRaised | Kāśikā's additional environment makes the whole-member change optional. | Bahuvrīhi, neighboring lexical members, proposed output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactRaised : RuleExact "5.4.130"
    (run .bahu (.change .jnu) true (ending "jAnu" (afterWords ["UrDva"]))) raisedSpec := by
  constructor
  · intro q
    rw [alternate _ "jYu" _ (by decide)]
    simp [afterWords,raisedSpec]
  · exact ⟨without (bahu "UrDva" "jAnu"),by decide⟩
  · exact ⟨withStep (bahu "UrDva" "jAnu") (.affix (.further "jYu")),by decide⟩

def udderSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "UDas" ∧ q.a.feminine = true ∧ Replaced q "UDaan" .anang

-- coverage: 5.4.131 | exactUdder | In feminine reference replace the final s of ūdhas by an.
-- reading: 5.4.131 | exactUdder | Nyāsa's restricted option gives anaṅ only for a feminine referent. The new a meets the preceding a before pararūpa. | Bahuvrīhi type, last member, gender of the external referent, output before later contraction. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.131.htm
theorem exactUdder : RuleExact "5.4.131"
    (run .bahu (.change .anang) false (ending "UDas" (fun _ a => a.feminine))) udderSpec := by
  constructor
  · intro q
    exact changed _ "UDaan" _ (by decide) (fun _ a => a.feminine) q
  · exact ⟨withStep (bahu "kuRqa" "UDas") (.change .anang) {feminine := true},by decide⟩
  · exact ⟨withStep (bahu "mahat" "UDas") (.change .anang),by decide⟩

def bow := run .bahu (.change .anang) false (ending "Danus" (fun _ _ => true))
def namedBow := run .bahu (.change .anang) true (ending "Danus" (fun f _ => f.name))

def bowSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "Danus" ∧ Replaced q "Danuan" .anang

def namedBowSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "Danus" ∧ q.f.name = true ∧
    (Replaced q "Danuan" .anang ∨ Unchanged q)

-- coverage: 5.4.132 | exactBow | Apply anaṅ in place of the last s in dhanus.
-- reading: 5.4.132 | exactBow | Kāśikā's general prescription before 5.4.133. Neither feminine gender nor a particular first member is required. | Compound class, lexical last member and result before yaṇ. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.132.htm
theorem exactBow : RuleExact "5.4.132" bow bowSpec := by
  constructor
  · intro q
    unfold bow
    rw [changed _ "Danuan" _ (by decide)]
    simp [bowSpec]
  · exact ⟨withStep (bahu "puzpa" "Danus") (.change .anang),by decide⟩
  · exact ⟨without (bahu "puzpa" "Danus"),by decide⟩

-- coverage: 5.4.133 | exactNamedBow | For a name permit the unchanged dhanus alternative alongside anaṅ.
-- reading: 5.4.133 | exactNamedBow | Kāśikā varies 5.4.132 for the naming use alone. | Bahuvrīhi, final lexeme, whole-compound designation and proposed output. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.133.htm
theorem exactNamedBow : RuleExact "5.4.133" namedBow namedBowSpec := by
  constructor
  · intro q
    unfold namedBow
    rw [alternate _ "Danuan" _ (by decide)]
    rfl
  · exact ⟨without {bahu "Sata" "Danus" with name := true},by decide⟩
  · exact ⟨without (bahu "Sata" "Danus"),by decide⟩

def resolveBow (q : Query) := if q.f.name then namedBow q else bow q

theorem bowAlternatives (q : Query) : resolveBow q = true ↔
    q.f.kind = .bahu ∧ q.f.right = "Danus" ∧
      (Replaced q "Danuan" .anang ∨ q.f.name = true ∧ Unchanged q) := by
  cases h : q.f.name <;>
    simp [resolveBow,h,exactBow.iff_spec,exactNamedBow.iff_spec,bowSpec,namedBowSpec]

def wifeSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "jAyA" ∧ Replaced q "jAyni" .ning

-- coverage: 5.4.134 | exactWife | Replace the last ā of jāyā by ni, retaining y until the subsequent deletion.
-- reading: 5.4.134 | exactWife | Nyāsa distinguishes the ṅ-marked last-sound change from the later loss of y. The optional naming condition has ended. | Bahuvrīhi kind, final member and resulting string at the substitution step. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.134.htm
theorem exactWife : RuleExact "5.4.134"
    (run .bahu (.change .ning) false (ending "jAyA" (fun _ _ => true))) wifeSpec := by
  constructor
  · intro q
    rw [changed _ "jAyni" _ (by decide)]
    simp [wifeSpec]
  · exact ⟨withStep (bahu "vfdDa" "jAyA") (.change .ning),by decide⟩
  · exact ⟨⟨bahu "vfdDa" "jAyA",(bare (bahu "vfdDa" "jAni"),some .ning),{}⟩,by decide⟩

/-! For gandha the distinction is between a property inseparable
from the referent, a separate substance (e.g. a merchant's goods)
and the lexical sense of a small quantity. The latter has its own
instruction. The same chemical substance can be used differently.
For 137 the comparison is of odors, as in padmagandhi.
-/

def scent (f : Frame) (a : Facts) :=
  ["ud","pUti","su","suraBi"].contains f.left && a.smell == .intrinsic

def scentSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "ganDa" ∧
    (q.f.left = "ud" ∨ q.f.left = "pUti" ∨ q.f.left = "su" ∨ q.f.left = "suraBi") ∧
    q.a.smell = .intrinsic ∧ Replaced q "ganDi" .i

-- coverage: 5.4.135 | exactScent | Replace final a of gandha with i after ud, pūti, su and surabhi for an inherent smell.
-- reading: 5.4.135 | exactScent | Kāśikā with the tadekānta qualification as explained by Bālamanoramā. Separate merchandise is excluded. | Lexical pair, bahuvrīhi and distinction between quality and goods. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.135.htm
theorem exactScent : RuleExact "5.4.135"
    (run .bahu (.change .i) false (ending "ganDa" scent)) scentSpec := by
  constructor
  · intro q
    rw [changed _ "ganDi" _ (by decide)]
    simp [scent,scentSpec,and_assoc]
  · exact ⟨withStep (bahu "su" "ganDa") (.change .i) {smell := .intrinsic},by decide⟩
  · exact ⟨withStep (bahu "su" "ganDa") (.change .i) {smell := .extrinsic},by decide⟩

def traceSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "ganDa" ∧ q.a.smell = .smallAmount ∧ Replaced q "ganDi" .i

-- coverage: 5.4.136 | exactTrace | Require final i with gandha denoting a trace quantity.
-- reading: 5.4.136 | exactTrace | Bālamanoramā explains that the small-amount sense requires neither a predecessor from 135 nor an intrinsic odor. | Compound class, last lexeme, meaning of gandha and proposed edit. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.136.htm
theorem exactTrace : RuleExact "5.4.136"
    (run .bahu (.change .i) false (ending "ganDa" (fun _ a => a.smell == .smallAmount))) traceSpec := by
  constructor
  · intro q
    rw [changed _ "ganDi" _ (by decide)]
    simp [traceSpec]
  · exact ⟨withStep (bahu "sUpa" "ganDa") (.change .i) {smell := .smallAmount},by decide⟩
  · exact ⟨withStep (bahu "sUpa" "ganDa") (.change .i) {smell := .intrinsic},by decide⟩

def odorSimile (f : Frame) (a : Facts) :=
  f.comparison == .leftStandard && a.smell == .intrinsic

def odorSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "ganDa" ∧ q.f.comparison = .leftStandard ∧
    q.a.smell = .intrinsic ∧ Replaced q "ganDi" .i

-- coverage: 5.4.137 | exactOdorSimile | Give gandha final i when its preceding member supplies the standard of odor comparison.
-- reading: 5.4.137 | exactOdorSimile | Kāśikā's padmagandhi and Bālamanoramā on similarity to the odor associated with the standard. The standard is unrestricted lexically. | Compound kind, adjacent member roles, quality sense of gandha and resulting compound. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.137.htm
theorem exactOdorSimile : RuleExact "5.4.137"
    (run .bahu (.change .i) false (ending "ganDa" odorSimile)) odorSpec := by
  constructor
  · intro q
    rw [changed _ "ganDi" _ (by decide)]
    simp [odorSimile,odorSpec,and_assoc]
  · let f := {bahu "padma" "ganDa" with comparison := CompoundsFinal.Comparison.leftStandard}
    exact ⟨withStep f (.change .i) {smell := .intrinsic},by decide +revert⟩
  · exact ⟨withStep (bahu "padma" "ganDa") (.change .i) {smell := .intrinsic},by decide⟩

/-! ## Feet and teeth

Nyāsa on 5.4.138 places the lopa on the last a of pāda.
We use lexeme keys for the comparison standard. For 139 the
Kāśikā cites whole feminine forms. We test the full pairs, before
pād becomes pad at 6.4.130. The feminine suffix is a separate
*external* piece. Its obligation here overrides the ordinary option
of 4.1.8. See https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.139.htm.
-/

def elephants := ["hastin","kawola","gaRqola","gaRqolaka","mahilA","dAsI","gaRikA","kusUla"]

def footSimile (f : Frame) (_ : Facts) :=
  f.comparison == .leftStandard && !elephants.contains f.left

def footSimileSpec (q : Query) :=
  let p := q.f.left
  q.f.kind = .bahu ∧ q.f.right = "pAda" ∧ q.f.comparison = .leftStandard ∧
    p ≠ "hastin" ∧ p ≠ "kawola" ∧ p ≠ "gaRqola" ∧ p ≠ "gaRqolaka" ∧ p ≠ "mahilA" ∧
    p ≠ "dAsI" ∧ p ≠ "gaRikA" ∧ p ≠ "kusUla" ∧ Replaced q "pAd" .lopa

-- coverage: 5.4.138 | exactFootSimile | Delete the final a of pāda in comparisons outside the eight hastyādi exceptions.
-- reading: 5.4.138 | exactFootSimile | Kāśikā continues the comparison condition. Nyāsa locates lopa on the final a. | Bahuvrīhi status, last lexeme and identity and role of the standard. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.138.htm
theorem exactFootSimile : RuleExact "5.4.138"
    (run .bahu (.change .lopa) false (ending "pAda" footSimile)) footSimileSpec := by
  constructor
  · intro q
    rw [changed _ "pAd" _ (by decide)]
    simp [footSimile,footSimileSpec,elephants,and_assoc]
  · exact ⟨withStep {bahu "vyAGra" "pAda" with comparison := .leftStandard} (.change .lopa),by decide⟩
  · exact ⟨withStep {bahu "hastin" "pAda" with comparison := .leftStandard} (.change .lopa),by decide⟩

/-- The twenty-three first members of the Puṣpā list. For aṣṭāpadī
and niṣpadī use their lexical predecessors aṣṭan and nis here. The
other keys are the stems as cited in that list, prior to pāda. -/
def potSeries :=
  ["kumBa","Sata","azwan","jAla","eka","mAlA","muni","goDA","go","kalaSI",
   "Gfta","dAsI","nis","Ardra","kuRa","kfzRa","droRa","dru","Sakft","sUpa",
   "paYca","arva","stana"]

def potPair (f : Frame) (a : Facts) :=
  a.feminine && f.earlier.isEmpty && potSeries.contains f.left

def potFoot (p : Query × Option String) :=
  run .bahu (.change .lopa) false (ending "pAda" potPair) p.1 && p.2 == some "NIp"

def potSpec (p : Query × Option String) :=
  let q := p.1
  q.f.kind = .bahu ∧ q.f.right = "pAda" ∧ q.a.feminine = true ∧
    (∃ w ∈ potSeries, q.f.earlier ++ [q.f.left, q.f.right] = [w,"pAda"]) ∧
    Replaced q "pAd" .lopa ∧ p.2 = some "NIp"

-- coverage: 5.4.139 | exactPotFoot | The full kumbhapadī series requires final-a deletion and ṅīp in feminine reference.
-- reading: 5.4.139 | exactPotFoot | Kāśikā and Nyāsa on whole feminine formations and obligatory ṅīp even where a comparison or numeral independently supplies lopa. | Whole input pair in the Puṣpā list's lexical analysis, gender of the referent, edited compound and proposed external suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactPotFoot : RuleExact "5.4.139" potFoot potSpec := by
  constructor
  · intro p
    rw [potFoot,Bool.and_eq_true,changed _ "pAd" _ (by decide)]
    have aux (f : Frame) (w : String) :
        f.earlier ++ [f.left,f.right] = [w,"pAda"] ↔
          f.earlier = [] ∧ f.left = w ∧ f.right = "pAda" := by
      constructor
      · intro h
        have e : f.earlier = [] := by
          have k := congrArg List.length h
          simpa using k
        simp [e] at h
        exact ⟨e,h⟩
      · rintro ⟨h,e,t⟩
        rw [h,e,t]
        rfl
    simp only [potSpec,aux]
    by_cases h : p.1.f.right = "pAda" <;>
      simp [potPair,h,and_assoc,and_left_comm,and_comm]
  · exact ⟨(withStep (bahu "dAsI" "pAda") (.change .lopa) {feminine := true}, some "NIp"),by decide⟩
  · exact ⟨(withStep (bahu "Sata" "pAda") (.change .lopa) {feminine := true}, none),by decide⟩

/-- Numeral is the independently established saṃkhyā classification
of the first member of the compound. No finite list of numbers is
assumed. Retrieve the first member even on a longer frame. -/
def countOrSu (f : Frame) :=
  f.numeral || (f.earlier ++ [f.left]).head? == some "su"

def Initial (f : Frame) : Prop :=
  f.numeral = true ∨ ∃ rest, f.earlier ++ [f.left] = "su" :: rest

private theorem first_iff (f : Frame) : countOrSu f = true ↔ Initial f := by
  cases h : f.earlier <;> simp [countOrSu,Initial,h]

def countFeetSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "pAda" ∧ Initial q.f ∧ Replaced q "pAd" .lopa

-- coverage: 5.4.140 | exactCountFeet | Delete the final a of pāda for numeral-initial or su-initial bahuvrīhis.
-- reading: 5.4.140 | exactCountFeet | Kāśikā states independent grounds of lopa without the preceding comparison condition. | Compound members in order, initial numeral designation, lexical last and output before devoicing. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactCountFeet : RuleExact "5.4.140"
    (run .bahu (.change .lopa) false (ending "pAda" (fun f _ => countOrSu f))) countFeetSpec := by
  constructor
  · intro q
    rw [changed _ "pAd" _ (by decide)]
    simp [first_iff,countFeetSpec]
  · exact ⟨withStep {bahu "tri" "pAda" with numeral := true} (.change .lopa),by decide⟩
  · exact ⟨withStep (bahu "sama" "pAda") (.change .lopa),by decide⟩

def teeth (more : Test) := run .bahu (.change .datr) false (ending "danta" more)
def varyTeeth (more : Test) := run .bahu (.change .datr) true (ending "danta" more)

def ageSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "danta" ∧ Initial q.f ∧ q.a.indicatesAge = true ∧
    Replaced q "dat" .datr

-- coverage: 5.4.141 | exactAge | Replace danta by datṛ after a numeral or su when the teeth indicate age.
-- reading: 5.4.141 | exactAge | Kāśikā retains both initial alternatives. The marker ṛ is recorded for later ugit operations. | Initial analysis, age inference from dentition, compound class and marked outcome. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.141.htm
theorem exactAge : RuleExact "5.4.141"
    (teeth (fun f a => countOrSu f && a.indicatesAge)) ageSpec := by
  constructor
  · intro q
    unfold teeth
    rw [changed _ "dat" _ (by decide)]
    simp [ageSpec,first_iff,and_assoc]
  · exact ⟨withStep (bahu "su" "danta") (.change .datr) {indicatesAge := true},by decide⟩
  · exact ⟨withStep {bahu "dvi" "danta" with numeral := true} (.change .datr),by decide⟩

def verseSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "danta" ∧ q.f.vedic = true ∧ Replaced q "dat" .datr

-- coverage: 5.4.142 | exactVerse | Apply datṛ for danta in the Vedic register.
-- reading: 5.4.142 | exactVerse | Nyāsa specifically releases both age and numeral-initial restrictions in chandas. | Register, compound class, members and proposed datṛ change. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.142.htm
theorem exactVerse : RuleExact "5.4.142" (teeth (fun f _ => f.vedic)) verseSpec := by
  constructor
  · intro q
    exact changed _ "dat" _ (by decide) (fun f _ => f.vedic) q
  · exact ⟨withStep {bahu "patra" "danta" with vedic := true} (.change .datr),by decide⟩
  · exact ⟨withStep (bahu "patra" "danta") (.change .datr),by decide⟩

def toothNameSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "danta" ∧ q.a.feminine = true ∧ q.f.name = true ∧
    Replaced q "dat" .datr

-- coverage: 5.4.143 | exactToothName | Require datṛ for danta in a feminine name.
-- reading: 5.4.143 | exactToothName | Kāśikā requires a feminine external referent and a designation without restricting age or register. | Compound class, feminine reference, name use and proposed replacement. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.143.htm
theorem exactToothName : RuleExact "5.4.143"
    (teeth (fun f a => a.feminine && f.name)) toothNameSpec := by
  constructor
  · intro q
    unfold teeth
    rw [changed _ "dat" _ (by decide)]
    simp [toothNameSpec,and_assoc]
  · exact ⟨withStep {bahu "ayas" "danta" with name := true}
      (.change .datr) {feminine := true},by decide⟩
  · exact ⟨withStep (bahu "sama" "danta") (.change .datr) {feminine := true},by decide⟩

def colorNames (f : Frame) (_ : Facts) := ["SyAva","aroka"].contains f.left && f.name

def colorSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "danta" ∧ (q.f.left = "SyAva" ∨ q.f.left = "aroka") ∧
    q.f.name = true ∧ (Replaced q "dat" .datr ∨ Unchanged q)

-- coverage: 5.4.144 | exactColors | The naming cases after śyāva or aroka permit both datṛ and unchanged danta.
-- reading: 5.4.144 | exactColors | Kāśikā explicitly continues saṃjñā. Nyāsa discontinues striyām, so the option has no gender restriction. | Naming sense, lexical members, compound type and proposed form. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.144.htm
theorem exactColors : RuleExact "5.4.144" (varyTeeth colorNames) colorSpec := by
  constructor
  · intro q
    unfold varyTeeth
    rw [alternate _ "dat" _ (by decide)]
    simp [colorNames,colorSpec,and_assoc]
  · exact ⟨without {bahu "aroka" "danta" with name := true},by decide⟩
  · exact ⟨withStep (bahu "aroka" "danta") (.change .datr),by decide⟩

/-- Use the Kāśikā expansion of ca to the four further words
given there. For agra at the end of a larger word the relevant
constituent is recognized from its internal analysis. A string
ending with the same letters by accident will not do. -/
def priorParts (f : Frame) (a : Facts) :=
  if a.leftParts.isEmpty then [f.left] else a.leftParts

def dentalWords (f : Frame) (a : Facts) :=
  (priorParts f a).getLast? == some "agra" ||
    ["SudDa","SuBra","vfza","varAha","ahi","mUzika","gardaBa","SiKara"].contains f.left

def dentalWordsSpec (q : Query) :=
  let x := q.f.left
  q.f.kind = .bahu ∧ q.f.right = "danta" ∧
    ((∃ p, priorParts q.f q.a = p ++ ["agra"]) ∨
      x = "SudDa" ∨ x = "SuBra" ∨ x = "vfza" ∨ x = "varAha" ∨
      x = "ahi" ∨ x = "mUzika" ∨ x = "gardaBa" ∨ x = "SiKara") ∧
    (Replaced q "dat" .datr ∨ Unchanged q)

-- coverage: 5.4.145 | exactDentalWords | Offer datṛ and danta after an agra-final member or the eight cited alternatives.
-- reading: 5.4.145 | exactDentalWords | Kāśikā carries vibhāṣā and supplies ahi, mūṣika, gardabha and śikhara under ca. This takes the stated expansion, without inferring further words by analogy. | Predecessor's lexical key and internal constituents, right member, compound class and proposed change. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.145.htm
theorem exactDentalWords : RuleExact "5.4.145" (varyTeeth dentalWords) dentalWordsSpec := by
  constructor
  · intro q
    unfold varyTeeth
    rw [alternate _ "dat" _ (by decide)]
    simp [dentalWords,dentalWordsSpec,List.getLast?_eq_some_iff]
  · exact ⟨withStep (bahu "kuqmalAgra" "danta") (.change .datr)
      {leftParts := ["kuqmala","agra"]},by decide⟩
  · exact ⟨without (bahu "sama" "danta"),by decide⟩

/-! ## Distinguish kakuda from kākuda

Avasthā is the stage or physical condition of the bearer, for
example maturity or strength. Color of the hump alone does not
suffice. For the mountain case name means the actual conventional
designation of that mountain. A merely three-peaked description
does not acquire the designation here. Kākuda with the long vowel
denotes the palate in the next pair. The output precedes final
devoicing in all four rules.
-/

def physical (_ : Frame) (a : Facts) := a.indicatesAge || a.condition

def humpSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "kakuda" ∧
    (q.a.indicatesAge = true ∨ q.a.condition = true) ∧ Replaced q "kakud" .lopa

-- coverage: 5.4.146 | exactHump | Remove the last a of kakuda when the compound indicates age or bodily condition.
-- reading: 5.4.146 | exactHump | Kāśikā contrasts maturity and build with śvetakakuda referring to color alone. | Bahuvrīhi, final lexeme, age or other condition and proposed edit. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.146.htm
theorem exactHump : RuleExact "5.4.146"
    (run .bahu (.change .lopa) false (ending "kakuda" physical)) humpSpec := by
  constructor
  · intro q
    rw [changed _ "kakud" _ (by decide)]
    simp [physical,humpSpec]
  · exact ⟨withStep (bahu "pUrRa" "kakuda") (.change .lopa) {indicatesAge := true},by decide⟩
  · exact ⟨withStep (bahu "Sveta" "kakuda") (.change .lopa),by decide⟩

def peak (f : Frame) (a : Facts) :=
  f.earlier.isEmpty && f.left == "tri" && a.mountain && f.name

def mountainSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "kakuda" ∧ q.f.earlier = [] ∧
    q.f.left = "tri" ∧ q.a.mountain = true ∧ q.f.name = true ∧ Replaced q "kakud" .lopa

-- coverage: 5.4.147 | exactPeak | Require the final-a deletion in the particular mountain name Trikakut.
-- reading: 5.4.147 | exactPeak | Kāśikā and Nyāsa require the whole pair as the conventional name of a mountain, excluding ordinary description. | Exact members, compound class, mountain reference and conventional naming sense. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.147.htm
theorem exactPeak : RuleExact "5.4.147"
    (run .bahu (.change .lopa) false (ending "kakuda" peak)) mountainSpec := by
  constructor
  · intro q
    rw [changed _ "kakud" _ (by decide)]
    simp [peak,mountainSpec,and_assoc]
  · exact ⟨withStep {bahu "tri" "kakuda" with name := true} (.change .lopa)
      {mountain := true},by decide⟩
  · exact ⟨withStep (bahu "tri" "kakuda") (.change .lopa) {mountain := true},by decide⟩

def palate (ls : List String) (f : Frame) (a : Facts) := ls.contains f.left && a.palate

def palateSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "kAkuda" ∧ (q.f.left = "ud" ∨ q.f.left = "vi") ∧
    q.a.palate = true ∧ Replaced q "kAkud" .lopa

-- coverage: 5.4.148 | exactPalate | Remove final a of kākuda after ud or vi.
-- reading: 5.4.148 | exactPalate | Kāśikā identifies kākuda with the palate. Nyāsa assigns the deletion to the end even after the ablative citation. | Bahuvrīhi, adjacent lexical keys and meaning of the last member. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.148.htm
theorem exactPalate : RuleExact "5.4.148"
    (run .bahu (.change .lopa) false (ending "kAkuda" (palate ["ud","vi"]))) palateSpec := by
  constructor
  · intro q
    rw [changed _ "kAkud" _ (by decide)]
    simp [palate,palateSpec,and_assoc]
  · exact ⟨withStep (bahu "ud" "kAkuda") (.change .lopa) {palate := true},by decide⟩
  · exact ⟨without (bahu "vi" "kAkuda") {palate := true},by decide⟩

def fullSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "kAkuda" ∧ q.f.left = "pUrRa" ∧ q.a.palate = true ∧
    (Replaced q "kAkud" .lopa ∨ Unchanged q)

-- coverage: 5.4.149 | exactFull | Allow either kākud or kākuda after pūrṇa.
-- reading: 5.4.149 | exactFull | Kāśikā continues the palate word with optional deletion, distinct from the age example with kakuda. | Adjacent members, compound class, palate sense and proposed output. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactFull : RuleExact "5.4.149"
    (run .bahu (.change .lopa) true (ending "kAkuda" (palate ["pUrRa"]))) fullSpec := by
  constructor
  · intro q
    rw [alternate _ "kAkud" _ (by decide)]
    simp [palate,fullSpec,and_assoc]
  · exact ⟨without (bahu "pUrRa" "kAkuda") {palate := true},by decide⟩
  · exact ⟨without (bahu "pUrRa" "kakuda") {indicatesAge := true},by decide⟩

def heart (f : Frame) (a : Facts) :=
  f.earlier.isEmpty && match a.relation with
    | .friend => f.left == "su"
    | .enemy => f.left == "dus"
    | .other => false

def heartSpec (q : Query) :=
  q.f.kind = .bahu ∧ q.f.right = "hfdaya" ∧ q.f.earlier = [] ∧
    ((q.f.left = "su" ∧ q.a.relation = .friend) ∨
     (q.f.left = "dus" ∧ q.a.relation = .enemy)) ∧ Replaced q "hfd" .hrd

-- coverage: 5.4.150 | exactHeart | Replace hṛdaya by hṛd in the two expressions for friend and enemy.
-- reading: 5.4.150 | exactHeart | Kāśikā pairs su with mitra and dus with amitra respectively. A compassionate person or thief alone does not entail those relations. | Whole pair before sandhi, bahuvrīhi class and target relation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.150.htm
theorem exactHeart : RuleExact "5.4.150"
    (run .bahu (.change .hrd) false (ending "hfdaya" heart)) heartSpec := by
  constructor
  · intro q
    rw [changed _ "hfd" _ (by decide)]
    cases h : q.a.relation <;> simp [heart,heartSpec,h,and_assoc]
  · exact ⟨withStep (bahu "dus" "hfdaya") (.change .hrd) {relation := .enemy},by decide⟩
  · exact ⟨withStep (bahu "su" "hfdaya") (.change .hrd) {relation := .enemy},by decide⟩

/-! ## The three direct grants of kap

The same frame and preceding members are retained. The number in
the uras group belongs to the final member *inside* the compound,
not to the referent of the bahuvrīhi. Kāśikā expressly distinguishes
the five inflected singular citations from the six stem citations.
Our lexical keys for pumān and anaḍvān are puMs and anaquh.
The gaṇasūtra for artha after nañ is included.
-/

def stems := ["uras","sarpis","upAnah","daDi","maDu","SAli"]
def singularOnly := ["puMs","anaquh","nO","payas","lakzmI"]

def inventory (f : Frame) (a : Facts) :=
  stems.contains f.right ||
    (singularOnly.contains f.right && a.finalNumber == .sg) ||
    (f.left == "naY" && f.right == "arTa")

def Listed (f : Frame) (a : Facts) :=
  let r := f.right
  r = "uras" ∨ r = "sarpis" ∨ r = "upAnah" ∨ r = "daDi" ∨ r = "maDu" ∨ r = "SAli" ∨
    ((r = "puMs" ∨ r = "anaquh" ∨ r = "nO" ∨ r = "payas" ∨ r = "lakzmI") ∧
      a.finalNumber = .sg) ∨ (f.left = "naY" ∧ r = "arTa")

private theorem inventory_iff (f : Frame) (a : Facts) :
    inventory f a = true ↔ Listed f a := by
  simp [inventory,Listed,stems,singularOnly,or_assoc]

def grant (t : Test) := run .bahu (.affix kap) false t

def Given (p : Frame → Facts → Prop) (q : Query) :=
  q.f.kind = .bahu ∧ p q.f q.a ∧ Added q kap

private theorem grant_iff (t : Test) (p : Frame → Facts → Prop)
    (h : ∀ f a, t f a = true ↔ p f a) (q : Query) :
    grant t q = true ↔ Given p q := by
  simp [grant,required,done_iff,h,Given]

-- coverage: 5.4.151 | exactInventory | Append kap to uras and the other listed endings, respecting the five singular citations and negative artha.
-- reading: 5.4.151 | exactInventory | Kāśikā and Nyāsa distinguish lexical and inflected members of the series and include the artha gaṇasūtra. | Final lexical key and its internal number, preceding negative particle, compound class and suffix. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactInventory : RuleExact "5.4.151" (grant inventory) (Given Listed) := by
  constructor
  · exact grant_iff _ _ inventory_iff
  · exact ⟨withStep (bahu "avamukta" "upAnah") (.affix kap) {finalNumber := .du},by decide⟩
  · exact ⟨withStep (bahu "dvi" "puMs") (.affix kap) {finalNumber := .du},by decide⟩

def inStem (f : Frame) (a : Facts) := ['i','n'].isSuffixOf f.right.toList && a.feminine

def FeminineIn (f : Frame) (a : Facts) :=
  (∃ root, root ++ ['i','n'] = f.right.toList) ∧ a.feminine = true

private theorem in_iff (f : Frame) (a : Facts) : inStem f a = true ↔ FeminineIn f a := by
  rw [inStem,Bool.and_eq_true,FeminineIn]
  exact and_congr_left' List.isSuffixOf_iff_suffix

-- coverage: 5.4.152 | exactFeminineIn | Require kap on an in-final bahuvrīhi referring to a feminine entity.
-- reading: 5.4.152 | exactFeminineIn | Kāśikā contrasts the feminine referent with the masculine example. Bālamanoramā includes in within gmini. | Last-member phonemes before n deletion, compound kind, external gender and proposed suffix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.152.htm
theorem exactFeminineIn : RuleExact "5.4.152" (grant inStem) (Given FeminineIn) := by
  constructor
  · exact grant_iff _ _ in_iff
  · exact ⟨withStep (bahu "bahu" "daRqin") (.affix kap) {feminine := true},by decide⟩
  · exact ⟨withStep (bahu "bahu" "daRqin") (.affix kap),by decide⟩

/-- The t in ṛt is for pronunciation in this reading. The notation
distinguishes f = ṛ and F = ṝ. Nadī is the technical classification
of the last constituent, including its own final derivation. It is
not inferred from a vowel of the complete inflected compound. -/
def vocalicR (f : Frame) := f.right.toList.getLast?.any (['f','F'].contains ·)

def FinalR (f : Frame) :=
  ∃ root, f.right.toList = root ++ ['f'] ∨ f.right.toList = root ++ ['F']

private theorem vocalic_iff (f : Frame) : vocalicR f = true ↔ FinalR f := by
  have h : vocalicR f = true ↔
      f.right.toList.getLast? = some 'f' ∨ f.right.toList.getLast? = some 'F' := by
    unfold vocalicR
    cases f.right.toList.getLast? <;> simp
  rw [h,FinalR,exists_or]
  simp only [List.getLast?_eq_some_iff]

def nadiR (f : Frame) (a : Facts) := a.nadi || vocalicR f
def NadiOrR (f : Frame) (a : Facts) := a.nadi = true ∨ FinalR f

private theorem nadi_iff (f : Frame) (a : Facts) : nadiR f a = true ↔ NadiOrR f a := by
  simp [nadiR,NadiOrR,vocalic_iff]

-- coverage: 5.4.153 | exactNadiOrR | Require kap following a nadī member or a vocalic-r ending.
-- reading: 5.4.153 | exactNadiOrR | Kāśikā reads t as a pronunciation aid. Bālamanoramā locates the nadī designation on the final member with no restriction on external gender. | Technical designation and sounds of the final member, compound type and complete proposal. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.153.htm
theorem exactNadiOrR : RuleExact "5.4.153" (grant nadiR) (Given NadiOrR) := by
  constructor
  · exact grant_iff _ _ nadi_iff
  · exact ⟨withStep (bahu "bahu" "kartf") (.affix kap),by decide⟩
  · exact ⟨without (bahu "bahu" "kumArI") {nadi := true},by decide⟩

/-! ## Residual kap

The comparison is with *prescriptions*, including optional ones,
not merely endings that happened to surface. The input log consists
of the earlier compound-final proposals made at this point in the
derivation. For 5.4.68–150 it records each issuer and the actual
outcome at a compound occurrence. The log can contain proposals
for unrelated occurrences. Its accuracy is an upstream assumption,
as is that of the grammatical classifications.

The three kap provisions above are computed here and cannot be
overridden by an empty earlier log. In particular the dual of puṃs
and non-feminine daṇḍin can reach the residual option, unlike their
direct counterparts.
-/

structure Proposal where
  occurrence : Nat
  /-- Index 0 is 5.4.68 and index 82 is 5.4.150. -/
  issuer : Fin 83
  product : Output

structure History where
  current : Nat
  earlier : List Proposal := []

structure Review where
  q : Query
  history : History

def residual (d : History) (f : Frame) (a : Facts) :=
  !((d.earlier.map Proposal.occurrence).contains d.current) &&
    ![inventory,inStem,nadiR].any (fun t => t f a)

def Remainder (d : History) (f : Frame) (a : Facts) :=
  (∀ e ∈ d.earlier, e.occurrence ≠ d.current) ∧
    ¬ Listed f a ∧ ¬ FeminineIn f a ∧ ¬ NadiOrR f a

private theorem residual_iff (d : History) (f : Frame) (a : Facts) :
    residual d f a = true ↔ Remainder d f a := by
  have previous : (d.earlier.map Proposal.occurrence).contains d.current = false ↔
      ∀ e ∈ d.earlier, e.occurrence ≠ d.current := by
    simp [← Bool.not_eq_true,List.contains_iff_mem]
  rw [residual,Bool.and_eq_true,Bool.not_eq_true',previous,Remainder]
  apply and_congr_right'
  simp [← Bool.not_eq_true,inventory_iff,in_iff,nadi_iff]

def remainder (r : Review) := run .bahu (.affix kap) true (residual r.history) r.q

def remainderSpec (r : Review) :=
  r.q.f.kind = .bahu ∧ Remainder r.history r.q.f r.q.a ∧
    (Added r.q kap ∨ Unchanged r.q)

-- coverage: 5.4.154 | exactRemainder | Supply both kap and the unmodified bahuvrīhi when no earlier samāsānta is prescribed.
-- reading: 5.4.154 | exactRemainder | Kāśikā requires lack of a prior prescription for this occurrence. The three immediately preceding rules are tested afresh. | Current occurrence, upstream 5.4.68–150 proposal log by issuer and occurrence, frame, number, gender and technical classes. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.154.htm
theorem exactRemainder : RuleExact "5.4.154" remainder remainderSpec := by
  constructor
  · intro r
    simp [remainder,optional,done_iff,residual_iff,remainderSpec]
  · exact ⟨⟨without (bahu "dvi" "puMs") {finalNumber := .du},⟨1,[]⟩⟩,by decide⟩
  · exact ⟨⟨without (bahu "priya" "sarpis"),⟨1,[]⟩⟩,by decide⟩

theorem earlierOptionMatters :
    let f := bahu "UrDva" "jAnu"
    let q := without f
    let log : History := ⟨1,[⟨1,62,retain f⟩,⟨1,62,applyStep f (.change .jnu)⟩]⟩
    run .bahu (.change .jnu) true (ending "jAnu" (afterWords ["UrDva"])) q = true ∧
      remainder ⟨q,log⟩ = false := by decide

/-! ## Inhibitions

For a requested source, reconstruct an actual proposed attachment
using that rule. An inhibition withdraws this attachment and returns
the unchanged compound at this step. This distinguishes the scope
of 155 from the broader 156 and from 157–160, which target the
nadī or vocalic-r grant. No prohibition by itself creates a new
residual option.
-/

inductive Origin where
  | series | inFinal | nadiOrR | residual
  deriving DecidableEq

structure Check where
  r : Review
  origin : Origin

def propose (c : Check) :=
  let q := {c.r.q with out := applyStep c.r.q.f (.affix kap)}
  match c.origin with
  | .series => grant inventory q
  | .inFinal => grant inStem q
  | .nadiOrR => grant nadiR q
  | .residual => remainder ⟨q,c.r.history⟩

def Available (c : Check) : Prop :=
  let f := c.r.q.f
  let a := c.r.q.a
  f.kind = .bahu ∧
    match c.origin with
    | .series => Listed f a
    | .inFinal => FeminineIn f a
    | .nadiOrR => NadiOrR f a
    | .residual => Remainder c.r.history f a

theorem propose_iff (c : Check) : propose c = true ↔ Available c := by
  cases h : c.origin <;>
    simp [propose,Available,h,grant,remainder,required,optional,inventory_iff,in_iff,nadi_iff,
      residual_iff]

def cancel (test : Origin → Frame → Facts → Bool) (c : Check) :=
  propose c && test c.origin c.r.q.f c.r.q.a && c.r.q.out == retain c.r.q.f

def Withdrawn (c : Check) := Available c ∧ Unchanged c.r.q

private theorem cancel_iff (t : Origin → Frame → Facts → Bool) (c : Check) :
    cancel t c = true ↔ Withdrawn c ∧ t c.origin c.r.q.f c.r.q.a = true := by
  simp [cancel,Withdrawn,same_iff,propose_iff,and_assoc,and_left_comm,and_comm]

private def blockSample (s : Origin) (f : Frame) (a : Facts := {}) : Check :=
  ⟨⟨without f a,⟨0,[]⟩⟩,s⟩

def proper (s : Origin) (f : Frame) (_ : Facts) := s == .residual && f.name

def properSpec (c : Check) :=
  Withdrawn c ∧ c.origin = .residual ∧ c.r.q.f.name = true

-- coverage: 5.4.155 | exactProper | Withdraw the residual kap proposal in a designation.
-- reading: 5.4.155 | exactProper | Bālamanoramā limits the prohibition to immediately preceding 5.4.154. Direct nadī kap is unaffected by this rule. | Naming use, compound, proposal log and requested source of kap. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.155.htm
theorem exactProper : RuleExact "5.4.155" (cancel proper) properSpec := by
  constructor
  · intro c
    simp [cancel_iff,proper,properSpec]
  · exact ⟨blockSample .residual {bahu "viSva" "yaSas" with name := true},by decide⟩
  · exact ⟨blockSample .nadiOrR {bahu "bahu" "kumArI" with name := true}
      {nadi := true},by decide⟩

/-- The īyasun formation of the last member is supplied by the
derivational analysis, prior to any further feminine affix. It
need not end in literal Iyas, as śreyasī illustrates. -/
def comparator (_ : Origin) (_ : Frame) (a : Facts) := a.iyas

def comparativeSpec (c : Check) := Withdrawn c ∧ c.r.q.a.iyas = true

-- coverage: 5.4.156 | exactComparative | Withdraw any kap grant to an īyas-final bahuvrīhi, including the feminine derivative.
-- reading: 5.4.156 | exactComparative | Kāśikā and Nyāsa block both compulsory and optional kap. The separate prohibition of shortening is not a kap operation. | Final member's īyasun history before any feminine extension, proposal source, compound and earlier log. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.156.htm
theorem exactComparative : RuleExact "5.4.156" (cancel comparator) comparativeSpec := by
  constructor
  · exact cancel_iff comparator
  · exact ⟨blockSample .nadiOrR (bahu "bahu" "SreyasI") {iyas := true,nadi := true},by decide⟩
  · exact ⟨blockSample .residual (bahu "bahu" "yaSas"),by decide⟩

theorem twoComparatives :
    cancel comparator (blockSample .residual (bahu "bahu" "Sreyas") {iyas := true}) = true ∧
    cancel comparator (blockSample .nadiOrR (bahu "bahu" "SreyasI")
      {iyas := true,nadi := true}) = true := by decide

def direct (test : Test) (s : Origin) (f : Frame) (a : Facts) :=
  s == .nadiOrR && test f a

def DirectLoss (c : Check) := Withdrawn c ∧ c.origin = .nadiOrR

private theorem direct_iff (t : Test) (c : Check) :
    cancel (direct t) c = true ↔ DirectLoss c ∧ t c.r.q.f c.r.q.a = true := by
  simp [cancel_iff,direct,DirectLoss,and_assoc]

def brother (f : Frame) (a : Facts) := f.right == "BrAtf" && a.praise

def brotherSpec (c : Check) :=
  DirectLoss c ∧ c.r.q.f.right = "BrAtf" ∧ c.r.q.a.praise = true

-- coverage: 5.4.157 | exactBrother | Withdraw the ṛ-final kap for bhrātṛ in a laudatory sense.
-- reading: 5.4.157 | exactBrother | Nyāsa takes vandita as praise and identifies 5.4.153 as the proposal. Merely greeting someone is insufficient. | Bahuvrīhi analysis, final lexeme, praise of the brother and source of kap. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.157.htm
theorem exactBrother : RuleExact "5.4.157" (cancel (direct brother)) brotherSpec := by
  constructor
  · intro c
    simp [direct_iff,brother,brotherSpec]
  · exact ⟨blockSample .nadiOrR (bahu "su" "BrAtf") {praise := true},by decide⟩
  · exact ⟨blockSample .nadiOrR (bahu "mUrKa" "BrAtf"),by decide⟩

def verseR (f : Frame) (_ : Facts) := f.vedic && vocalicR f

def verseRSpec (c : Check) :=
  DirectLoss c ∧ c.r.q.f.vedic = true ∧ FinalR c.r.q.f

-- coverage: 5.4.158 | exactVedicR | Withdraw kap after vocalic r in Vedic usage.
-- reading: 5.4.158 | exactVedicR | Kāśikā specifies ṛvarṇa in chandas. This does not bar a nadī ending on grounds of register alone. | Final phonemes, compound type, register and source of the pending suffix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.158.htm
theorem exactVedicR : RuleExact "5.4.158" (cancel (direct verseR)) verseRSpec := by
  constructor
  · intro c
    simp [direct_iff,verseR,verseRSpec,vocalic_iff]
  · exact ⟨blockSample .nadiOrR {bahu "hata" "mAtf" with vedic := true},by decide⟩
  · exact ⟨blockSample .nadiOrR (bahu "hata" "mAtf"),by decide⟩

def tendons (f : Frame) (a : Facts) := ["nAqI","tantrI"].contains f.right && a.svanga

def tendonsSpec (c : Check) :=
  DirectLoss c ∧ (c.r.q.f.right = "nAqI" ∨ c.r.q.f.right = "tantrI") ∧
    c.r.q.a.svanga = true

-- coverage: 5.4.159 | exactTendons | Withdraw nadī kap with anatomical nāḍī or tantrī.
-- reading: 5.4.159 | exactTendons | Kāśikā distinguishes bodily channels from a hollow post and the strings of a lute. Later shortening is independent. | Technical nadī and svāṅga analyses, last member, compound kind and proposal source. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.159.htm
theorem exactTendons : RuleExact "5.4.159" (cancel (direct tendons)) tendonsSpec := by
  constructor
  · intro c
    simp [direct_iff,tendons,tendonsSpec]
  · exact ⟨blockSample .nadiOrR (bahu "bahu" "tantrI") {nadi := true,svanga := true},by decide⟩
  · exact ⟨blockSample .nadiOrR (bahu "bahu" "tantrI") {nadi := true},by decide⟩

def weaving (f : Frame) (a : Facts) :=
  f.earlier.isEmpty && f.left == "nis" && f.right == "pravARI" && a.weavingRodRemoved

def weavingSpec (c : Check) :=
  let f := c.r.q.f
  DirectLoss c ∧ f.earlier = [] ∧ f.left = "nis" ∧ f.right = "pravARI" ∧
    c.r.q.a.weavingRodRemoved = true

-- coverage: 5.4.160 | exactWeaving | Withdraw nadī kap in nis plus pravāṇī describing a newly finished fabric.
-- reading: 5.4.160 | exactWeaving | Kāśikā identifies this as a prohibition of nadī kap when the weaver's rod has been removed. The output precedes shortening and ṣatva. | Entire lexical pair, finished-weaving relation, technical nadī status and source of kap. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.160.htm
theorem exactWeaving : RuleExact "5.4.160" (cancel (direct weaving)) weavingSpec := by
  constructor
  · intro c
    simp [direct_iff,weaving,weavingSpec,and_assoc]
  · exact ⟨blockSample .nadiOrR (bahu "nis" "pravARI")
      {nadi := true,weavingRodRemoved := true},by decide⟩
  · exact ⟨blockSample .nadiOrR (bahu "nis" "pravARI") {nadi := true},by decide⟩

end Panini.Certified.CompoundTails
