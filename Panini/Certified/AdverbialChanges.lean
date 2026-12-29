import Panini.RuleExact

/-!
# Praise, quantities, case derivatives, transformations and ḍāc

The unit of analysis is a **local offer** at the taddhita stage.
A result gives the entire sequence up to and including the technical
affix. Thus tasi follows a case-ending, whereas śas in 5.4.43 follows
a nominal base. Elision of sup, marker removal, accent, stem changes,
sandhi and the eventual verb are external. The one explicit stem edit
here is 5.4.51, evaluated after the choice of cvi.

An empty list is silence on the given ground. The outcome `phrase`
leaves formation to the unextended construction. For example, on the
distributive reading reduplication in that construction has its own
rule. The general option follows 4.1.82 as invoked by the Kāśikā at
5.4.39, 44 and 52, and the express nitya ruling at 40 is respected.
For 41 only the assignment of the Vedic suffixes in a derivation is
asked, independently of choosing to express praise by a phrase.
Additional vārttikas, in particular ādyādi at 44, are separate grounds.
See https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/चतुर्थः_पादः .

Each input is an upstream analysis. A base is presented by lexical
keys in unaccented SLP1, a single entry for a designated lexeme even
when historically complex. A productive formation can have multiple
constituents. The ḍāc inputs expose the repeated units or the numeral
and its following member where relevant. The grammatical attributes
belong to the proposed reading of the base, including its own syntactic
relation to the governing expression. The program does no parsing.
-/

namespace Panini.Certified.AdverbialChanges

inductive Case where
  | first | second | third | fourth | fifth | sixth | seventh
  deriving DecidableEq, Repr

inductive Count where
  | one | two | many
  deriving DecidableEq, Repr

inductive Role where
  | agent | object | instrument | recipient | source | locus | nonKaraka
  deriving DecidableEq, Repr

inductive Verb where
  | kr | bhu | asVerb | sampad | jahati | jihite | ruh | other
  deriving DecidableEq, Repr

inductive Quantity where
  | large | small | other
  deriving DecidableEq, Repr

inductive Valuation where
  | desirable | undesirable | unmarked
  deriving DecidableEq, Repr

inductive Link where
  | pratiKarmapravacaniya | surpassing | steadfastness | censure
  | fallingShort | bad | faction | other
  deriving DecidableEq, Repr

inductive Action where
  | ploughing | delay | severePain | extractingInsides | complying
  | displeasing | cooking | oath | shaving | other
  deriving DecidableEq, Repr

/-- The semantic roles of the nominal in an underlying sampad clause. -/
inductive ChangeRole where
  | subject | location | other
  deriving DecidableEq, Repr

inductive Sound where
  | indistinctEcho | speechEcho | ordinary
  deriving DecidableEq, Repr

structure Frame where
  parts : List String
  vedic : Bool := false
  praise : Bool := false
  role : Role := .nonKaraka
  quantity : Quantity := .other
  activity : Valuation := .unmarked
  numeral : Bool := false
  oneInDerivation : Bool := false
  distributive : Bool := false
  ending : Case := .first
  count : Count := .one
  link : Link := .other
  verb : Verb := .other
  disease : Bool := false
  remedy : Bool := false
  changeRole : ChangeRole := .other
  previously : Option Bool := none
  subsequently : Bool := false
  entireSubstance : Bool := false
  acrossAll : Bool := false
  control : Option (Nat × Nat) := none
  owner : Option Nat := none
  referent : Nat := 0
  giftDue : Option (Nat × Nat) := none
  sound : Sound := .ordinary
  withIti : Bool := false
  initialNumeral : Bool := false
  action : Action := .other
  auspicious : Bool := false
  deriving Repr

inductive Suffix where
  | sa | sna | til | tatil | shas | tasi | cvi | sati | tra | dac | other
  deriving DecidableEq, Repr

inductive Piece where
  | nominal (key : String)
  | sup (c : Case) (n : Count)
  | affix (s : Suffix)
  deriving DecidableEq, Repr

inductive Result where
  | phrase
  | derived (word : List Piece)
  deriving DecidableEq, Repr

structure Query where
  f : Frame
  result : Result

def material (f : Frame) (inflected : Bool) : List Piece :=
  f.parts.map Piece.nominal ++ (if inflected then [.sup f.ending f.count] else [])

def attach (f : Frame) (inflected : Bool) (s : Suffix) : Result :=
  .derived (material f inflected ++ [.affix s])

/-- Form all affixed alternatives, adjoining the phrase only for a live option. -/
def generate (f : Frame) (inflected optional : Bool) (ss : List Suffix) : List Result :=
  let forms := ss.map (attach f inflected)
  if optional && !ss.isEmpty then .phrase :: forms else forms

def run (inflected optional : Bool) (choices : Frame → List Suffix) (q : Query) : Bool :=
  (generate q.f inflected optional (choices q.f)).contains q.result

/-- Inspect a proposed result from the right. -/
def Attached (q : Query) (inflected : Bool) (s : Suffix) : Prop :=
  ∃ w, q.result = .derived w ∧ w.reverse =
    .affix s :: (if inflected then [.sup q.f.ending q.f.count] else []) ++
      q.f.parts.reverse.map Piece.nominal

def Allows (q : Query) (inflected : Bool) (s : Suffix) : Prop :=
  q.result = .phrase ∨ Attached q inflected s

private theorem attach_iff (q : Query) (i : Bool) (s : Suffix) :
    attach q.f i s = q.result ↔ Attached q i s := by
  constructor
  · intro h
    refine ⟨_, h.symm, ?_⟩
    cases i <;> simp [material]
  · rintro ⟨w, hw, rev⟩
    rw [hw, attach, Result.derived.injEq, ← List.reverse_inj, rev]
    cases i <;> simp [material]

private theorem none_iff (q : Query) (i b : Bool) :
    (generate q.f i b []).contains q.result = true ↔ False := by simp [generate]

private theorem single_iff (q : Query) (i : Bool) (s : Suffix) :
    (generate q.f i true [s]).contains q.result = true ↔ Allows q i s := by
  rw [List.contains_iff_mem]
  change q.result ∈ [Result.phrase, attach q.f i s] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, Allows, ← attach_iff,
    eq_comm (a := q.result) (b := attach q.f i s)]

private theorem pair_iff (q : Query) (i : Bool) (s t : Suffix) :
    (generate q.f i true [s,t]).contains q.result = true ↔
      Allows q i s ∨ Attached q i t := by
  rw [List.contains_iff_mem]
  change q.result ∈ [Result.phrase, attach q.f i s, attach q.f i t] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, Allows, ← attach_iff,
    eq_comm (a := q.result) (b := attach q.f i s),
    eq_comm (a := q.result) (b := attach q.f i t), or_assoc]

private theorem fixed_iff (q : Query) (i : Bool) (s : Suffix) :
    (generate q.f i false [s]).contains q.result = true ↔ Attached q i s := by
  rw [List.contains_iff_mem]
  change q.result ∈ [attach q.f i s] ↔ _
  rw [List.mem_singleton, eq_comm, attach_iff]

def offer (i : Bool) (s : Suffix) (test : Frame → Bool) : Query → Bool :=
  run i true (fun f => if test f then [s] else [])

private theorem offer_iff (q : Query) (i : Bool) (s : Suffix) (test : Frame → Bool) :
    offer i s test q = true ↔ test q.f = true ∧ Allows q i s := by
  unfold offer run
  cases h : test q.f <;> simp only [h, Bool.false_eq_true, if_true, if_false,
    false_and, true_and, single_iff, none_iff]

private def witness (f : Frame) (i : Bool) (s : Suffix) : Query :=
  ⟨f, attach f i s⟩

def clay (f : Frame) : List Suffix :=
  if f.praise && f.parts == ["mfd"] then [.sa, .sna] else []

def ClayPraise (q : Query) : Prop :=
  q.f.parts = ["mfd"] ∧ q.f.praise = true ∧
    (Attached q false .sa ∨ Attached q false .sna)

-- coverage: 5.4.40 | exactClay | Either sa or sna for praised mṛd, excluding a plain option.
-- reading: 5.4.40 | exactClay | Kāśikā nitya reading, mṛd carried from 5.4.39, exceptional to rūpap. | Lexeme and evaluative sense. Bālamanoramā also reports an optional interpretation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.40.htm
theorem exactClay : RuleExact "5.4.40" (run false false clay) ClayPraise := by
  constructor
  · intro q
    unfold run clay ClayPraise
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [List.contains_iff_mem]
      change q.result ∈ [attach q.f false .sa, attach q.f false .sna] ↔ _
      simp only [List.mem_cons, List.not_mem_nil, or_false, h.1, h.2, true_and, ← attach_iff]
      exact or_congr eq_comm eq_comm
    · rw [none_iff]
      rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact iff_of_false id (fun ⟨e,p,_⟩ => h ⟨p,e⟩)
  · exact ⟨witness {parts := ["mfd"], praise := true} false .sna, by decide⟩
  · exact ⟨⟨{parts := ["mfd"], praise := true}, .phrase⟩, by decide⟩

def hymn (f : Frame) : List Suffix :=
  if f.vedic && f.praise then
    if f.parts == ["vfka"] then [.til]
    else if f.parts == ["jyezWa"] then [.tatil] else []
  else []

def VedicPraise (q : Query) : Prop :=
  q.f.praise = true ∧ q.f.vedic = true ∧
    ((q.f.parts = ["vfka"] ∧ Attached q false .til) ∨
     (q.f.parts = ["jyezWa"] ∧ Attached q false .tatil))

-- coverage: 5.4.41 | exactHymn | Pair vṛka with til and jyeṣṭha with tātil when expressing Vedic praise.
-- reading: 5.4.41 | exactHymn | Kāśikā yathāsaṃkhya assignment replacing rūpap under chandas and praise. | Lexeme, sense and register. Query asks which affix to attach within derivation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.41.htm
theorem exactHymn : RuleExact "5.4.41" (run false false hymn) VedicPraise := by
  constructor
  · intro q
    unfold run hymn VedicPraise
    simp only [Bool.and_eq_true, beq_iff_eq]
    split
    · rename_i h
      split
      · rename_i e
        simp only [fixed_iff, h.1, h.2, e, true_and]
        simp [show "vfka" ≠ "jyezWa" by decide]
      · split <;> simp_all only [fixed_iff, none_iff, true_and, false_and, false_or, or_self]
    · rw [none_iff]
      rename_i h
      exact iff_of_false id (fun ⟨p,v,_⟩ => h ⟨v,p⟩)
  · exact ⟨witness {parts := ["vfka"], vedic := true, praise := true} false .til, by decide⟩
  · exact ⟨witness {parts := ["jyezWa"], vedic := true, praise := true} false .til, by decide⟩

/-- The Kāśikā's auspicious-use qualification makes the direction of
the evaluation matter. Quantity is a sense, open to all synonyms. -/
def amount (f : Frame) : Bool :=
  f.role != .nonKaraka &&
    ((f.activity == .desirable && f.quantity == .large) ||
     (f.activity == .undesirable && f.quantity == .small))

def AuspiciousAmount (q : Query) : Prop :=
  q.f.role ≠ .nonKaraka ∧
    ((q.f.quantity = .large ∧ q.f.activity = .desirable) ∨
     (q.f.quantity = .small ∧ q.f.activity = .undesirable)) ∧
    Allows q false .shas

-- coverage: 5.4.42 | exactAmount | Optional śas on the many or few reading of a kāraka, including synonyms.
-- reading: 5.4.42 | exactAmount | Kāśikā with maṅgala restriction, much in beneficial acts or little in undesirable ones. | Magnitude sense, type of activity and semantic role independently supplied. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.42.htm
theorem exactAmount : RuleExact "5.4.42" (offer false .shas amount) AuspiciousAmount := by
  constructor
  · intro q
    rw [offer_iff]
    simp only [amount, AuspiciousAmount, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne]
    simp only [and_assoc, and_comm, and_left_comm]
  · exact ⟨witness {parts := ["BUri"], quantity := .large, activity := .desirable,
                    role := .object} false .shas, by decide⟩
  · exact ⟨witness {parts := ["bahu"], quantity := .large,
                    activity := .desirable} false .shas, by decide⟩

/-- One unit in the nominal derivation, independently of the number
supplied by sentence inflection. A measure may have that reading.
A generic pot with an ordinary singular ending need not. -/
def distribution (f : Frame) : Bool :=
  (f.numeral || f.oneInDerivation) && f.distributive && f.role != .nonKaraka

def Distributed (q : Query) : Prop :=
  q.f.role ≠ .nonKaraka ∧ q.f.distributive = true ∧
    (q.f.numeral = true ∨ q.f.oneInDerivation = true) ∧ Allows q false .shas

-- coverage: 5.4.43 | exactDistribution | Optional śas on a numeral or a term denoting one unit under distributive kāraka reference.
-- reading: 5.4.43 | exactDistribution | Kāśikā and Nyāsa, ekavacana concerns the unit in vṛtti. Kāraka continues, quantity and evaluation do not. | Numeral status, denotation independent of sup, distributive sense and role. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.43.htm
theorem exactDistribution : RuleExact "5.4.43" (offer false .shas distribution) Distributed := by
  constructor
  · intro q
    rw [offer_iff]
    simp only [distribution, Distributed, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
    simp only [and_assoc, and_comm, and_left_comm]
  · exact ⟨witness {parts := ["kArzApaRa"], role := .object, oneInDerivation := true,
                    distributive := true} false .shas, by decide⟩
  · exact ⟨witness {parts := ["Gawa"], role := .object,
                    distributive := true} false .shas, by decide⟩

/-- Each link is the relation of the **specified case**. In particular
prati here is the karmapravacanīya assigning the fifth case under
2.3.11, not just an adjacent word. Faction refers to the genitive of
the side supported amid conflicting parties. The instrumental links
describe the intended predicate. Falling short and being bad here
mean factual deficiency and badness, distinct from intended censure. -/
def tasi (c : Case) (scope : Frame → Bool) : Query → Bool :=
  offer true .tasi (fun f => f.ending == c && scope f)

private theorem tasi_iff (q : Query) (c : Case) (scope : Frame → Bool) :
    tasi c scope q = true ↔ q.f.ending = c ∧ scope q.f = true ∧ Allows q true .tasi := by
  unfold tasi
  rw [offer_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

def prati (f : Frame) := f.link == .pratiKarmapravacaniya

def WithPrati (q : Query) : Prop :=
  q.f.link = .pratiKarmapravacaniya ∧ q.f.ending = .fifth ∧ Allows q true .tasi

-- coverage: 5.4.44 | exactPrati | Offer tasi after a fifth-case form licensed by prati, retaining the phrase option.
-- reading: 5.4.44 | exactPrati | Kāśikā with Nyāsa on the karmapravacanīya use at 2.3.11, excluding the separate ādyādi supplement. | Base, case and number, plus the case-governing relation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.44.htm
theorem exactPrati : RuleExact "5.4.44" (tasi .fifth prati) WithPrati := by
  constructor
  · intro q
    rw [tasi_iff]
    simp only [prati, beq_iff_eq, WithPrati, and_left_comm, and_comm, and_assoc]
  · exact ⟨witness {parts := ["vAsudeva"], ending := .fifth,
                    link := .pratiKarmapravacaniya} true .tasi, by decide⟩
  · exact ⟨witness {parts := ["vAsudeva"], ending := .second,
                    link := .pratiKarmapravacaniya} true .tasi, by decide⟩

def source (f : Frame) : Bool :=
  f.role == .source && ![Verb.jahati, .ruh].contains f.verb

def FromSource (q : Query) : Prop :=
  q.f.role = .source ∧ q.f.ending = .fifth ∧ q.f.verb ≠ .ruh ∧
    q.f.verb ≠ .jahati ∧ Allows q true .tasi

-- coverage: 5.4.45 | exactSource | Optional tasi after an apādāna ablative outside hā of jahāti and ruh.
-- reading: 5.4.45 | exactSource | Kāśikā takes hīya as indicating the abandonment root, distinct from jihīte. Prefixed instances keep the root identity. | Base, case and number, apādāna analysis and related root. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.45.htm
theorem exactSource : RuleExact "5.4.45" (tasi .fifth source) FromSource := by
  constructor
  · intro q
    rw [tasi_iff]
    simp [source, FromSource, List.contains_iff_mem, and_comm, and_assoc, and_left_comm]
  · exact ⟨witness {parts := ["BUmi"], ending := .fifth, role := .source,
                    verb := .jihite} true .tasi, by decide⟩
  · exact ⟨witness {parts := ["sArTa"], ending := .fifth, role := .source,
                    verb := .jahati} true .tasi, by decide⟩

def nonAgent (links : List Link) (f : Frame) : Bool :=
  links.contains f.link && f.role != .agent

def esteem := nonAgent [.surpassing, .steadfastness, .censure]

def Appraisal (q : Query) : Prop :=
  q.f.role ≠ .agent ∧ q.f.ending = .third ∧
    (q.f.link = .surpassing ∨ q.f.link = .steadfastness ∨ q.f.link = .censure) ∧
    Allows q true .tasi

-- coverage: 5.4.46 | exactAppraisal | Offer tasi for the instrumental of atigraha, avyathana or kṣepa except an agent.
-- reading: 5.4.46 | exactAppraisal | Kāśikā on preference over others, absence of wavering and blame. The third case replaces the fifth as input. | Base, case and number, semantic role and intended predication. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.46.htm
theorem exactAppraisal : RuleExact "5.4.46" (tasi .third esteem) Appraisal := by
  constructor
  · intro q
    rw [tasi_iff]
    simp [esteem, nonAgent, Appraisal, List.contains_iff_mem, and_assoc, and_comm, and_left_comm]
  · exact ⟨witness {parts := ["vftta"], ending := .third, role := .instrument,
                    link := .steadfastness} true .tasi, by decide⟩
  · exact ⟨witness {parts := ["devadatta"], ending := .third, role := .agent,
                    link := .censure} true .tasi, by decide⟩

def deficiency := nonAgent [.fallingShort, .bad]

def Shortcoming (q : Query) : Prop :=
  q.f.role ≠ .agent ∧ (q.f.link = .fallingShort ∨ q.f.link = .bad) ∧
    q.f.ending = .third ∧ Allows q true .tasi

-- coverage: 5.4.47 | exactShortcoming | Optional tasi after a non-agent instrumental linked to hīyamāna or pāpa.
-- reading: 5.4.47 | exactShortcoming | Kāśikā factual deficiency or badness as an additional ground to 5.4.46. Intended blame is handled there. | Base, case and number, semantic role and intended predication. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.47.htm
theorem exactShortcoming : RuleExact "5.4.47" (tasi .third deficiency) Shortcoming := by
  constructor
  · intro q
    rw [tasi_iff]
    simp [deficiency, nonAgent, Shortcoming, List.contains_iff_mem, and_assoc, and_comm,
      and_left_comm]
  · exact ⟨witness {parts := ["cAritra"], ending := .third, role := .instrument,
                    link := .bad} true .tasi, by decide⟩
  · exact ⟨witness {parts := ["devadatta"], ending := .third, role := .agent,
                    link := .fallingShort} true .tasi, by decide⟩

def side (f : Frame) := f.link == .faction

def Partisanship (q : Query) : Prop :=
  q.f.link = .faction ∧ q.f.ending = .sixth ∧ Allows q true .tasi

-- coverage: 5.4.48 | exactSide | Offer tasi for a genitive expressing adherence to one of different sides.
-- reading: 5.4.48 | exactSide | Kāśikā vyāśraya with a genitive relative to pakṣa. No instrumental or agent restriction continues. | Base, case and number, intended relation to a party. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.48.htm
theorem exactSide : RuleExact "5.4.48" (tasi .sixth side) Partisanship := by
  constructor
  · intro q
    rw [tasi_iff]
    simp only [side, Partisanship, beq_iff_eq, and_comm, and_assoc, and_left_comm]
  · exact ⟨witness {parts := ["arjuna"], ending := .sixth, link := .faction}
                    true .tasi, by decide⟩
  · exact ⟨witness {parts := ["vfkza"], ending := .sixth} true .tasi, by decide⟩

def treatment (f : Frame) := f.remedy && f.disease

def Medical (q : Query) : Prop :=
  q.f.disease = true ∧ q.f.ending = .sixth ∧ q.f.remedy = true ∧ Allows q true .tasi

-- coverage: 5.4.49 | exactTreatment | Offer tasi for a disease in the genitive when its treatment is meant.
-- reading: 5.4.49 | exactTreatment | Kāśikā apanayana as medical counteraction. Vyāśraya is replaced, the genitive and option continue. | Base, case and number, disease denotation and therapeutic purpose. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.49.htm
theorem exactTreatment : RuleExact "5.4.49" (tasi .sixth treatment) Medical := by
  constructor
  · intro q
    rw [tasi_iff]
    simp only [treatment, Medical, Bool.and_eq_true, and_comm, and_assoc, and_left_comm]
  · exact ⟨witness {parts := ["kAsa"], ending := .sixth, disease := true,
                    remedy := true} true .tasi, by decide⟩
  · exact ⟨witness {parts := ["pravAhikA"], ending := .sixth, disease := true}
                    true .tasi, by decide⟩

/-- The base predicates the resulting form. The input records whether
that predicate held before, whether it holds in the result and the role
of the target in the underlying becoming. No earlier state asserted
(`none`) is different from a previously absent property. -/
def change (f : Frame) : Bool :=
  f.previously == some false && f.subsequently && f.changeRole == .subject

def Transformation (f : Frame) : Prop :=
  f.changeRole = .subject ∧ f.previously = some false ∧ f.subsequently = true

def three (v : Verb) := [Verb.kr, .bhu, .asVerb].contains v

def Four (v : Verb) : Prop := v = .sampad ∨ v = .kr ∨ v = .bhu ∨ v = .asVerb
def Three (v : Verb) : Prop := v = .kr ∨ v = .bhu ∨ v = .asVerb

private theorem change_iff (f : Frame) : change f = true ↔ Transformation f := by
  simp [change, Transformation, and_assoc, and_comm, and_left_comm]

private theorem three_iff (v : Verb) : three v = true ↔ Three v := by
  simp [three, Three, List.contains_iff_mem]

def cvi (f : Frame) := change f && three f.verb

def Becoming (q : Query) : Prop :=
  Three q.f.verb ∧ Transformation q.f ∧ Allows q false .cvi

private def turnInto (key : String) (v : Verb) : Frame :=
  {parts := [key], verb := v, previously := some false,
   subsequently := true, changeRole := .subject}

-- coverage: 5.4.50 | exactBecoming | Offer cvi for the previously unrealized result predicated of the subject of becoming.
-- reading: 5.4.50 | exactBecoming | Kāśikā including abhūtatadbhāva and the sampad agent, with kṛ, bhū or as. Phrase option per Laghu. | Result predicate, states before and after, role in the underlying becoming and associated root. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.50.htm
theorem exactBecoming : RuleExact "5.4.50" (offer false .cvi cvi) Becoming := by
  constructor
  · intro q
    rw [offer_iff]
    simp only [cvi, Becoming, Bool.and_eq_true, change_iff, three_iff, and_assoc, and_left_comm]
  · exact ⟨witness (turnInto "Sukla" .kr) false .cvi, by decide⟩
  · exact ⟨witness {turnInto "devagfha" .bhu with changeRole := .location}
             false .cvi, by decide⟩

/-- Kārtsnya is the complete conversion of a substance. Abhividhi
concerns all members of the relevant plurality, even if the change
in each is partial. Neither implies the other. The ordinary three
verbs preserve cvi in both constructions. With sampad there is
only the sāti derivation and the unextended construction. -/
def wholly (f : Frame) : List Suffix :=
  if f.entireSubstance && cvi f then [.sati, .cvi] else []

def Whole (q : Query) : Prop :=
  q.f.entireSubstance = true ∧ Transformation q.f ∧ Three q.f.verb ∧
    (Allows q false .sati ∨ Attached q false .cvi)

-- coverage: 5.4.52 | exactWhole | For complete transformation preserve cvi alongside sāti and the unextended option.
-- reading: 5.4.52 | exactWhole | Kāśikā on kārtsnya and vibhāṣā licensing the competing cvi with all 5.4.50 conditions. | Result predicate, before and after states, underlying role, associated root and extent of conversion. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.52.htm
theorem exactWhole : RuleExact "5.4.52" (run false true wholly) Whole := by
  constructor
  · intro q
    unfold run wholly cvi Whole
    split <;> rename_i h <;> simp only [Bool.and_eq_true, change_iff, three_iff] at h
    · simp only [pair_iff, h.1, h.2.1, h.2.2, true_and]
    · rw [none_iff]
      exact iff_of_false id (fun ⟨a,b,c,_⟩ => h ⟨a,b,c⟩)
  · exact ⟨witness {turnInto "agni" .bhu with entireSubstance := true}
             false .cvi, by decide⟩
  · exact ⟨witness (turnInto "Sukla" .bhu) false .sati, by decide⟩

def throughout (f : Frame) : List Suffix :=
  if f.acrossAll && change f then
    if f.verb == .sampad then [.sati]
    else if three f.verb then [.sati, .cvi] else []
  else []

def Pervasive (q : Query) : Prop :=
  q.f.acrossAll = true ∧ Transformation q.f ∧
    ((Four q.f.verb ∧ Allows q false .sati) ∨
     (Three q.f.verb ∧ Attached q false .cvi))

-- coverage: 5.4.53 | exactPervasive | When conversion extends across all, add sampad to the sāti verbs while excluding it from cvi.
-- reading: 5.4.53 | exactPervasive | Kāśikā abhividhi includes partial change in each of all the individuals. Retains vibhāṣā and phrase option. | Result predicate, before and after states, underlying role, associated root and coverage of individuals. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.53.htm
theorem exactPervasive : RuleExact "5.4.53" (run false true throughout) Pervasive := by
  constructor
  · intro q
    unfold run throughout Pervasive
    split <;> rename_i h <;> simp only [Bool.and_eq_true, change_iff] at h
    · simp only [h.1, h.2, true_and, beq_iff_eq, three_iff]
      split
      · rename_i e
        rw [single_iff]
        simp [Four, Three, e]
      · rename_i e
        change _ ↔ ((q.f.verb = .sampad ∨ Three q.f.verb) ∧ _) ∨ _
        split <;> simp_all only [three_iff, pair_iff, none_iff, true_and, false_and, false_or]
    · rw [none_iff]
      exact iff_of_false id (fun ⟨a,b,_⟩ => h ⟨a,b⟩)
  · exact ⟨witness {turnInto "udaka" .sampad with acrossAll := true}
             false .sati, by decide⟩
  · exact ⟨witness {turnInto "udaka" .sampad with acrossAll := true}
             false .cvi, by decide⟩

/-- The supplied owner-denotation of the nominal, entity to be
described and intended relation of control are independent.
The pairs in control and giftDue run from person to thing. -/
def controlled (f : Frame) : Bool :=
  (f.verb == .sampad || three f.verb) &&
    (match f.owner with
      | some who => f.control == some (who, f.referent)
      | none => false)

def Subjection (f : Frame) : Prop :=
  Four f.verb ∧ ∃ who, f.owner = some who ∧ f.control = some (who, f.referent)

private theorem control_iff (f : Frame) : controlled f = true ↔ Subjection f := by
  unfold controlled Subjection
  cases h : f.owner <;> simp [three_iff, Four, Three]

def UnderControl (q : Query) : Prop :=
  Subjection q.f ∧ Allows q false .sati

private def disposal : Frame :=
  {parts := ["brAhmaRa"], verb := .sampad, owner := some 1, referent := 2,
   control := some (1,2)}

-- coverage: 5.4.54 | exactControl | Offer sāti on the owner's name for what is subject to that owner.
-- reading: 5.4.54 | exactControl | Kāśikā explicitly drops abhūtatadbhāva and retains kṛ, bhū, as and sampad. General phrase option. | Owner designation, intended control relation, target referent and associated root. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.54.htm
theorem exactControl : RuleExact "5.4.54" (offer false .sati controlled) UnderControl := by
  constructor
  · intro q
    rw [offer_iff, control_iff]
    rfl
  · exact ⟨witness disposal false .sati, by decide⟩
  · exact ⟨witness {disposal with control := some (3,2)} false .sati, by decide⟩

def transfer (f : Frame) : List Suffix :=
  if controlled f && f.giftDue == f.control then [.sati, .tra] else []

def DueGift (q : Query) : Prop :=
  Four q.f.verb ∧
    (∃ who, q.f.owner = some who ∧ q.f.control = some (who, q.f.referent) ∧
      q.f.giftDue = some (who, q.f.referent)) ∧
    (Allows q false .sati ∨ Attached q false .tra)

-- coverage: 5.4.55 | exactTransfer | Offer trā or sāti where an item to be given is placed under the intended recipient's control.
-- reading: 5.4.55 | exactTransfer | Kāśikā deya restricts the dependence relation in 5.4.54. All four verbs and the general phrase option continue. | Owner designation, referent, control and gift obligations with participant identities, associated root. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.55.htm
theorem exactTransfer : RuleExact "5.4.55" (run false true transfer) DueGift := by
  constructor
  · intro q
    unfold run transfer DueGift
    split <;> rename_i h <;> simp only [Bool.and_eq_true, control_iff, beq_iff_eq] at h
    · rcases h with ⟨⟨v,x,e,c⟩,g⟩
      rw [pair_iff]
      exact ⟨fun p => ⟨v,⟨x,e,c,g.trans c⟩,p⟩, fun p => p.2.2⟩
    · rw [none_iff]
      apply iff_of_false id
      rintro ⟨v,⟨x,e,c,g⟩,_⟩
      exact h ⟨⟨v,x,e,c⟩,g.trans c.symm⟩
  · exact ⟨witness {disposal with giftDue := some (1,2)} false .tra, by decide⟩
  · exact ⟨witness {disposal with giftDue := some (3,2)} false .tra, by decide⟩

/-- 5.4.51 concerns the deletion once cvi is chosen. The final
lexeme is exposed also inside compounds, following the Nyāsa on
durmanas. No further vowel operation is attributed to this rule. -/
structure Edit where
  q : Query
  chosen : Suffix

def trim (e : Edit) : Bool :=
  let f := e.q.f
  match f.parts.reverse with
  | [] => false
  | key :: earlier =>
    cvi f && e.chosen == .cvi &&
      ["arus","manas","cakzus","cetas","rahas","rajas"].contains key &&
      (attach {f with parts := earlier.reverse ++ [key.dropRight 1]} false .cvi == e.q.result)

def LossPair (key stripped : String) : Prop :=
  (key = "arus" ∧ stripped = "aru") ∨
  (key = "manas" ∧ stripped = "mana") ∨
  (key = "cakzus" ∧ stripped = "cakzu") ∨
  (key = "cetas" ∧ stripped = "ceta") ∨
  (key = "rahas" ∧ stripped = "raha") ∨
  (key = "rajas" ∧ stripped = "raja")

def Loss (e : Edit) : Prop :=
  e.chosen = .cvi ∧ Transformation e.q.f ∧ Three e.q.f.verb ∧
    ∃ prior key stripped,
      e.q.f.parts = prior ++ [key] ∧ LossPair key stripped ∧
      e.q.result = .derived (prior.map Piece.nominal ++ [.nominal stripped, .affix .cvi])

private theorem loss_iff (key : String) :
    ["arus","manas","cakzus","cetas","rahas","rajas"].contains key = true ↔
    LossPair key (key.dropRight 1) := by
  rw [List.contains_iff_mem]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl) <;> unfold LossPair <;> decide
  · unfold LossPair
    rintro (⟨k,_⟩|⟨k,_⟩|⟨k,_⟩|⟨k,_⟩|⟨k,_⟩|⟨k,_⟩) <;> simp [k]

private theorem loss_length {key stripped : String} (h : LossPair key stripped) :
    key.dropRight 1 = stripped := by
  unfold LossPair at h
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

-- coverage: 5.4.51 | exactLoss | Delete the final s of the six specified final lexemes at cvi, including compound finals.
-- reading: 5.4.51 | exactLoss | Kāśikā and Nyāsa read 5.4.50 as already giving cvi and 5.4.51 as adding obligatory lopa. | Base constituents exposing the final lexeme, becoming analysis, associated root and selected suffix. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.51.htm
theorem exactLoss : RuleExact "5.4.51" trim Loss := by
  constructor
  · intro e
    unfold trim Loss
    constructor
    · intro h
      dsimp only at h
      split at h
      · contradiction
      · rename_i k xs rev
        simp only [cvi, Bool.and_eq_true, change_iff, three_iff, beq_iff_eq, loss_iff] at h
        rcases h with ⟨⟨⟨⟨t,v⟩,s⟩,l⟩,o⟩
        refine ⟨s,t,v,xs.reverse,k,k.dropRight 1,?_,l,?_⟩
        · simpa using congrArg List.reverse rev
        · simpa [attach, material] using o.symm
    · rintro ⟨s,t,v,xs,k,x,a,l,o⟩
      have h : LossPair k (k.dropRight 1) := by rw [loss_length l]; exact l
      simp [a, cvi, change_iff, three_iff, t, v, s, (loss_iff k).mpr h,
        attach, material, loss_length l, o]
      simpa using (loss_iff k).mpr h
  · exact ⟨⟨⟨{turnInto "manas" .bhu with parts := ["ud","manas"]},
      .derived [.nominal "ud",.nominal "mana",.affix .cvi]⟩,.cvi⟩, by decide⟩
  · exact ⟨⟨witness (turnInto "arus" .kr) false .cvi, .cvi⟩, by decide⟩

/-- On this reading the frame for the affix is already prepared by
doubling, which is a preceding operation in anticipation of ḍāc.
Each unit is represented before junction changes. Counting the SLP1
vowel symbols counts e, ai, o, au once each. -/
def vowels (word : String) : List Char :=
  word.toList.filter (fun x => "aAiIuUfFxXeEoO".toList.contains x)

def echo (f : Frame) : Bool :=
  match f.parts with
  | [a,b] => three f.verb && !f.withIti && f.sound == .indistinctEcho &&
    a == b && decide (1 < (vowels a).length)
  | _ => false

def Echoed (q : Query) : Prop :=
  q.f.sound = .indistinctEcho ∧ q.f.withIti = false ∧ Three q.f.verb ∧
    (∃ unit, q.f.parts = [unit,unit] ∧ 2 ≤ (vowels unit).length) ∧ Allows q false .dac

-- coverage: 5.4.57 | exactEcho | Offer ḍāc after a doubled imitation of indistinct sound with at least two vowels per unit and no following iti.
-- reading: 5.4.57 | exactEcho | Kāśikā places doubling before the suffix and resumes kṛ, bhū and as. General phrase option. | Units before junction phonology, nature of the imitated sound, presence of iti and associated root. | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/चतुर्थः_पादः
theorem exactEcho : RuleExact "5.4.57" (offer false .dac echo) Echoed := by
  constructor
  · intro q
    rw [offer_iff]
    unfold Echoed echo
    constructor
    · rintro ⟨h,ans⟩
      split at h
      · rename_i a b e
        simp only [Bool.and_eq_true, three_iff, Bool.not_eq_true', beq_iff_eq,
          decide_eq_true_eq] at h
        rcases h with ⟨⟨⟨⟨v,i⟩,s⟩,rfl⟩,n⟩
        exact ⟨s,i,v,⟨a,e,n⟩,ans⟩
      · contradiction
    · rintro ⟨s,i,v,⟨a,e,n⟩,ans⟩
      exact ⟨by simp [e,s,i,three_iff,v,show 1 < (vowels a).length from n], ans⟩
  · exact ⟨witness {parts := ["pawat","pawat"], sound := .indistinctEcho, verb := .asVerb}
             false .dac, by decide⟩
  · exact ⟨witness {parts := ["Srat","Srat"], sound := .indistinctEcho, verb := .kr}
             false .dac, by decide⟩

/-- The new kṛ condition removes bhū and as throughout the remaining
series. The particular activity of ploughing extends only through
the second prescription. At 5.4.61 the cited Kāśikā spells both
sapattra and niṣpattra with two t sounds. Our pinned edition has
niṣpatra for the second word. Here the lexical keys follow the Kāśikā. -/
def withKr (test : Frame → Bool) : Query → Bool :=
  offer false .dac (fun f => f.verb == .kr && test f)

private theorem kr_iff (q : Query) (test : Frame → Bool) :
    withKr test q = true ↔ q.f.verb = .kr ∧ test q.f = true ∧ Allows q false .dac := by
  unfold withKr
  rw [offer_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

def lexical (words : List String) (act : Action) (f : Frame) :=
  (words.map (fun x => [x])).contains f.parts && f.action == act

def furrow := lexical ["dvitIya", "tftIya", "Samba", "bIja"] .ploughing

def Plough (q : Query) : Prop :=
  q.f.action = .ploughing ∧ q.f.verb = .kr ∧
    (q.f.parts = ["dvitIya"] ∨ q.f.parts = ["tftIya"] ∨
     q.f.parts = ["Samba"] ∨ q.f.parts = ["bIja"]) ∧ Allows q false .dac

-- coverage: 5.4.58 | exactPlough | Offer ḍāc for dvitīya, tṛtīya, śamba and bīja in ploughing with kṛ.
-- reading: 5.4.58 | exactPlough | Kāśikā expressly discontinues bhū and as. General phrase option. | Lexeme, associated root and sense of tilling. | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/चतुर्थः_पादः
theorem exactPlough : RuleExact "5.4.58" (withKr furrow) Plough := by
  constructor
  · intro q
    rw [kr_iff]
    simp [furrow, lexical, Plough, List.contains_iff_mem, and_assoc, and_left_comm, and_comm]
  · exact ⟨witness {parts := ["Samba"], action := .ploughing, verb := .kr}
             false .dac, by decide⟩
  · exact ⟨witness {parts := ["dvitIya"], action := .ploughing, verb := .bhu}
             false .dac, by decide⟩

def multiple (f : Frame) : Bool :=
  match f.parts with
  | [_, last] => f.initialNumeral && last == "guRa" && f.action == .ploughing
  | _ => false

def RepeatedPlough (q : Query) : Prop :=
  (∃ number, q.f.parts = [number,"guRa"]) ∧ q.f.initialNumeral = true ∧
    q.f.verb = .kr ∧ q.f.action = .ploughing ∧ Allows q false .dac

-- coverage: 5.4.59 | exactRepeated | Offer ḍāc for a numeral followed by guṇa in tilling with kṛ.
-- reading: 5.4.59 | exactRepeated | Kāśikā takes anta as proximity of guṇa to the numeral, continuing kṛ and kṛṣi. General phrase option. | Numeral constituent of arbitrary internal complexity, final member, sense and associated root. | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/चतुर्थः_पादः
theorem exactRepeated : RuleExact "5.4.59" (withKr multiple) RepeatedPlough := by
  constructor
  · intro q
    rw [kr_iff]
    unfold multiple RepeatedPlough
    constructor
    · rintro ⟨v,h,ans⟩
      split at h
      · rename_i n last e
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨⟨n,by rw [e,h.1.2]⟩,h.1.1,v,h.2,ans⟩
      · contradiction
    · rintro ⟨⟨n,e⟩,b,v,a,ans⟩
      exact ⟨v, by simp [e,b,a], ans⟩
  · exact ⟨witness {parts := ["dvi","guRa"], initialNumeral := true, verb := .kr,
                    action := .ploughing} false .dac, by decide⟩
  · exact ⟨witness {parts := ["dvi","guRa"], initialNumeral := true,
                    verb := .kr} false .dac, by decide⟩

def postpone := lexical ["samaya"] .delay

def TimePassing (q : Query) : Prop :=
  q.f.parts = ["samaya"] ∧ q.f.action = .delay ∧ q.f.verb = .kr ∧ Allows q false .dac

-- coverage: 5.4.60 | exactDelay | Offer ḍāc after samaya for letting the appointed time pass with kṛ.
-- reading: 5.4.60 | exactDelay | Kāśikā yāpanā as delaying a due activity. Kṛ continues, ploughing ceases. General phrase option. | Lexical base, associated root and intended action. | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/चतुर्थः_पादः
theorem exactDelay : RuleExact "5.4.60" (withKr postpone) TimePassing := by
  constructor
  · intro q
    rw [kr_iff]
    simp [postpone, lexical, TimePassing, List.contains_iff_mem, and_assoc, and_left_comm, and_comm]
  · exact ⟨witness {parts := ["samaya"], action := .delay, verb := .kr} false .dac, by decide⟩
  · exact ⟨witness {parts := ["samaya"], verb := .kr} false .dac, by decide⟩

def wound := lexical ["sapattra", "nizpattra"] .severePain

def Wounding (q : Query) : Prop :=
  q.f.action = .severePain ∧ (q.f.parts = ["sapattra"] ∨ q.f.parts = ["nizpattra"]) ∧
    q.f.verb = .kr ∧ Allows q false .dac

-- coverage: 5.4.61 | exactWounding | Offer ḍāc with kṛ after sapattra or niṣpattra in causing severe pain.
-- reading: 5.4.61 | exactWounding | Kāśikā ativyathana as extreme injury. The tree senses supply negative controls. General phrase option. | Lexical base, associated root and intended action. | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/चतुर्थः_पादः
theorem exactWounding : RuleExact "5.4.61" (withKr wound) Wounding := by
  constructor
  · intro q
    rw [kr_iff]
    simp [wound, lexical, Wounding, List.contains_iff_mem, and_assoc, and_left_comm, and_comm]
  · exact ⟨witness {parts := ["nizpattra"], action := .severePain, verb := .kr}
             false .dac, by decide⟩
  · exact ⟨witness {parts := ["sapattra"], verb := .kr} false .dac, by decide⟩

def remove := lexical ["nizkula"] .extractingInsides

def Extraction (q : Query) : Prop :=
  q.f.action = .extractingInsides ∧ q.f.parts = ["nizkula"] ∧
    q.f.verb = .kr ∧ Allows q false .dac

-- coverage: 5.4.62 | exactExtraction | Offer ḍāc after niṣkula with kṛ for removal of the contents from within.
-- reading: 5.4.62 | exactExtraction | Kāśikā niṣkoṣaṇa as bringing out the inner parts. General phrase option. | Lexical base, associated root and intended action. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.62.htm
theorem exactExtraction : RuleExact "5.4.62" (withKr remove) Extraction := by
  constructor
  · intro q
    rw [kr_iff]
    simp [remove, lexical, Extraction, List.contains_iff_mem, and_assoc, and_left_comm, and_comm]
  · exact ⟨witness {parts := ["nizkula"], action := .extractingInsides, verb := .kr}
             false .dac, by decide⟩
  · exact ⟨witness {parts := ["nizkula"], verb := .kr} false .dac, by decide⟩

def please := lexical ["suKa", "priya"] .complying

def Compliance (q : Query) : Prop :=
  q.f.action = .complying ∧ q.f.verb = .kr ∧
    (q.f.parts = ["suKa"] ∨ q.f.parts = ["priya"]) ∧ Allows q false .dac

-- coverage: 5.4.63 | exactCompliance | Offer ḍāc after sukha or priya with kṛ for acting in accord with someone's wishes.
-- reading: 5.4.63 | exactCompliance | Kāśikā ānulomya as pleasing the person to be conciliated. Mere comfort is insufficient. General phrase option. | Lexical base, associated root and intended action. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.63.htm
theorem exactCompliance : RuleExact "5.4.63" (withKr please) Compliance := by
  constructor
  · intro q
    rw [kr_iff]
    simp [please, lexical, Compliance, List.contains_iff_mem, and_assoc, and_left_comm, and_comm]
  · exact ⟨witness {parts := ["priya"], action := .complying, verb := .kr} false .dac, by decide⟩
  · exact ⟨witness {parts := ["suKa"], verb := .kr} false .dac, by decide⟩

def oppose := lexical ["duHKa"] .displeasing

def Displeasure (q : Query) : Prop :=
  q.f.parts = ["duHKa"] ∧ q.f.action = .displeasing ∧
    q.f.verb = .kr ∧ Allows q false .dac

-- coverage: 5.4.64 | exactDispleasure | Offer ḍāc after duḥkha with kṛ for acting against someone's wishes.
-- reading: 5.4.64 | exactDispleasure | Kāśikā prātilomya as displeasing a master or similar person. Mere discomfort is insufficient. General phrase option. | Lexical base, associated root and intended action. | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/चतुर्थः_पादः
theorem exactDispleasure : RuleExact "5.4.64" (withKr oppose) Displeasure := by
  constructor
  · intro q
    rw [kr_iff]
    simp [oppose, lexical, Displeasure, List.contains_iff_mem, and_assoc, and_left_comm, and_comm]
  · exact ⟨witness {parts := ["duHKa"], action := .displeasing, verb := .kr}
             false .dac, by decide⟩
  · exact ⟨witness {parts := ["duHKa"], action := .severePain, verb := .kr}
             false .dac, by decide⟩

def spit := lexical ["SUla"] .cooking

def Roasting (q : Query) : Prop :=
  q.f.action = .cooking ∧ q.f.parts = ["SUla"] ∧ q.f.verb = .kr ∧ Allows q false .dac

-- coverage: 5.4.65 | exactRoasting | Offer ḍāc after śūla with kṛ when cooking is meant.
-- reading: 5.4.65 | exactRoasting | Kāśikā pāka, exemplified by cooking meat on a spit. General phrase option. | Lexical base, associated root and intended action. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.65.htm
theorem exactRoasting : RuleExact "5.4.65" (withKr spit) Roasting := by
  constructor
  · intro q
    rw [kr_iff]
    simp [spit, lexical, Roasting, List.contains_iff_mem, and_assoc, and_left_comm, and_comm]
  · exact ⟨witness {parts := ["SUla"], action := .cooking, verb := .kr} false .dac, by decide⟩
  · exact ⟨witness {parts := ["SUla"], action := .severePain, verb := .kr} false .dac, by decide⟩

def truth (f : Frame) := f.action != .oath && f.parts == ["satya"]

def WithoutOath (q : Query) : Prop :=
  q.f.parts = ["satya"] ∧ q.f.verb = .kr ∧ q.f.action ≠ .oath ∧ Allows q false .dac

-- coverage: 5.4.66 | exactWithoutOath | Offer ḍāc after satya with kṛ outside oath-taking.
-- reading: 5.4.66 | exactWithoutOath | Kāśikā excludes śapatha and gives a merchant confirming a purchase as an instance. General phrase option. | Lexical base, associated root and intended action. | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/चतुर्थः_पादः
theorem exactWithoutOath : RuleExact "5.4.66" (withKr truth) WithoutOath := by
  constructor
  · intro q
    rw [kr_iff]
    simp [truth, WithoutOath, and_assoc, and_left_comm, and_comm]
  · exact ⟨witness {parts := ["satya"], verb := .kr} false .dac, by decide⟩
  · exact ⟨witness {parts := ["satya"], verb := .kr, action := .oath} false .dac, by decide⟩

def tonsure (f : Frame) := f.auspicious && lexical ["madra"] .shaving f

def Shaving (q : Query) : Prop :=
  q.f.action = .shaving ∧ q.f.parts = ["madra"] ∧ q.f.auspicious = true ∧
    q.f.verb = .kr ∧ Allows q false .dac

-- coverage: 5.4.67 | exactShaving | Offer ḍāc after madra in its auspicious sense for shaving with kṛ.
-- reading: 5.4.67 | exactShaving | Kāśikā parivāpaṇa as tonsure and madra as maṅgala. General phrase option. | Lexical base, sense of madra, associated root and intended action. | https://sa.wikisource.org/wiki/काशिका/पञ्चमोऽध्यायः/चतुर्थः_पादः
theorem exactShaving : RuleExact "5.4.67" (withKr tonsure) Shaving := by
  constructor
  · intro q
    rw [kr_iff]
    simp [tonsure, lexical, Shaving, List.contains_iff_mem, and_assoc, and_left_comm, and_comm]
  · exact ⟨witness {parts := ["madra"], action := .shaving, auspicious := true, verb := .kr}
             false .dac, by decide⟩
  · exact ⟨witness {parts := ["madra"], auspicious := true, verb := .kr}
             false .dac, by decide⟩

/-- Distinct choices on the very same material. The nominal form
without the underlying case cannot witness attachment of tasi. -/
theorem ablationContrast :
    let f : Frame := {parts := ["grAma"], ending := .fifth, role := .source}
    tasi .fifth source (witness f true .tasi) = true ∧
    tasi .fifth source ⟨f,.phrase⟩ = true ∧
    tasi .fifth source (witness f false .tasi) = false ∧
    tasi .fifth source (witness {f with verb := .ruh} true .tasi) = false ∧
    tasi .fifth prati (witness f true .tasi) = false := by decide

theorem conversionContrast :
    let f := {turnInto "udaka" .bhu with acrossAll := true}
    run false true throughout (witness f false .cvi) = true ∧
    run false true throughout (witness f false .sati) = true ∧
    run false true throughout ⟨f,.phrase⟩ = true ∧
    run false true wholly (witness f false .sati) = false ∧
    run false true throughout (witness {f with verb := .sampad} false .cvi) = false := by decide

theorem echoContrast :
    let f : Frame := {parts := ["Karawa","Karawa"], sound := .indistinctEcho, verb := .bhu}
    offer false .dac echo (witness f false .dac) = true ∧
    offer false .dac echo (witness {f with withIti := true} false .dac) = false ∧
    withKr furrow (witness {f with parts := ["bIja"], action := .ploughing}
      false .dac) = false := by decide

end Panini.Certified.AdverbialChanges
