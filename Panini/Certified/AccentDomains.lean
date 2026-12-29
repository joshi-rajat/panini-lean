import Panini.RuleExact
import Panini.Certified.FinalAccent
import Panini.Certified.PitchExceptions

/-!
# The second member and lexical accent classes

The readings follow the Puṣpā Kāśikā at the individual sūtras,
with the Nyāsa at the corresponding Sanskrit Documents pages.
The scope tests transmit the heading before a recipient's local
modification. The lexical tests are proposals or explicit vetoes
prior to separate rules and junction changes. Pitch means primary
accent, before recitation. As in FinalAccent, each member has a slot
for each vowel and a lexical key independent of the proposed contour.
-/

namespace Panini.Certified.AccentDomains

/-! ### Headings

At 111, *uttarapada* reaches the very end of the pāda. Initial
position stops before bhagāla. Udātta up to that point is already
supplied by 64. At 143 the final udātta instruction resumes after the
retention section. The recipient at 199 locally changes the position.
-/

inductive Instruction where
  | second | initial | final | high | other (s : String)
  deriving DecidableEq

structure Route where
  chapter : Nat := 6
  pada : Nat := 2
  destination : Nat
  prior : List Instruction := []
  proposed : List Instruction

def transmit (d : Nat → List Instruction) (r : Route) :=
  r.chapter == 6 && r.pada == 2 && !(d r.destination).isEmpty &&
    r.proposed == r.prior ++ d r.destination

def second (i : Nat) : List Instruction :=
  if (List.range' 112 25).contains i then [.second,.initial]
  else if (List.range' 137 63).contains i then [.second] else []

def Second (r : Route) := r.chapter = 6 ∧ r.pada = 2 ∧
  ((111 < r.destination ∧ r.destination < 137 ∧
    r.proposed.reverse = .initial :: .second :: r.prior.reverse) ∨
   (137 ≤ r.destination ∧ r.destination ≤ 199 ∧
    r.proposed.reverse = .second :: r.prior.reverse))

-- coverage: 6.2.111 | exactSecond | Transmit the second member through 199 but its initial position only through 136.
-- reading: 6.2.111 | exactSecond | Kāśikā gives separate boundaries for uttarapada and ādi, before local refinements. | Recipient address and prior and proposed instruction sequences. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactSecond : RuleExact "6.2.111" (transmit second) Second := by
  refine ⟨?_,⟨{destination := 137, proposed := [.second]},by decide⟩,
    ⟨{destination := 137, proposed := [.second,.initial]},by decide⟩⟩
  intro r
  have h : r.destination ∈ List.range' 112 25 ↔ 111 < r.destination ∧ r.destination < 137 := by
    rw [List.mem_range'_1]; omega
  have j : r.destination ∈ List.range' 137 63 ↔ 137 ≤ r.destination ∧ r.destination ≤ 199 := by
    rw [List.mem_range'_1]; omega
  have rev (xs : List Instruction) :
      r.proposed.reverse = xs.reverse ++ r.prior.reverse ↔ r.proposed = r.prior ++ xs := by
    rw [← List.reverse_append,List.reverse_inj]
  have a := rev [.second,.initial]
  have b := rev [.second]
  simp at a b
  by_cases e : 111 < r.destination ∧ r.destination < 137
  · have g : ¬137 ≤ r.destination := by omega
    simp [transmit,second,Second,h,j,e,g,a,and_assoc]
  · by_cases g : 137 ≤ r.destination ∧ r.destination ≤ 199 <;>
      simp [transmit,second,Second,h,j,e,g,a,b,and_assoc,← and_assoc]

def last (i : Nat) : List Instruction :=
  if (List.range' 144 56).contains i then [.final,.high] else []

def Last (r : Route) := r.chapter = 6 ∧ r.pada = 2 ∧
    143 < r.destination ∧ r.destination ≤ 199 ∧
    r.proposed.reverse = .high :: .final :: r.prior.reverse

-- coverage: 6.2.143 | exactLast | Supply final udātta under the second-member heading to the remainder of the pāda.
-- reading: 6.2.143 | exactLast | Kāśikā reads the new position after the lexical-pitch section, before local exceptions including 199. | Recipient address and prior and proposed instruction sequences. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactLast : RuleExact "6.2.143" (transmit last) Last := by
  refine ⟨?_,⟨{destination := 144, prior := [.second], proposed := [.second,.final,.high]},by decide⟩,
    ⟨{destination := 200, proposed := [.final,.high]},by decide⟩⟩
  intro r
  have h : r.destination ∈ List.range' 144 56 ↔ 143 < r.destination ∧ r.destination ≤ 199 := by
    rw [List.mem_range'_1]; omega
  have rev : r.proposed.reverse = .high :: .final :: r.prior.reverse ↔
      r.proposed = r.prior ++ [.final,.high] := by
    simp
  by_cases e : 143 < r.destination ∧ r.destination ≤ 199 <;>
    simp [transmit,last,Last,h,e,rev,and_assoc,← and_assoc]

/-! ### Lexical compounds

Open groups are supplied additional records by lexicography. An
extension has a citation and a headword, independent of the input
tones. Headwords are lexical identities, including any stipulated
sense and formative history. Grammatical constraints are checked
separately. The listed entries do not depend on external records.
-/

structure Record where
  lemma : String
  citation : String

def known (xs : List String) (extra : List Record) (w : String) :=
  (xs ++ extra.map Record.lemma).contains w

def Known (xs : List String) (extra : List Record) (w : String) :=
  w ∈ xs ∨ ∃ e ∈ extra, e.lemma = w

theorem known_iff (xs : List String) (extra : List Record) (w : String) :
    known xs extra w = true ↔ Known xs extra w := by
  simp [known,Known]

open FinalAccent

structure Example where
  q : Query
  additional : List Record := []

def impose (x : Example) (g : Bool) := run .rightLast (fun _ => g) x.q

theorem impose_iff (x : Example) (g : Bool) :
    impose x g = true ↔ g = true ∧ Pattern .rightLast x.q.b x.q.tones := by
  simp [impose,run,readings,pattern_iff,List.mem_ite_nil_right]

private def word (k : String) (n : Nat) : Member :=
  ⟨k,⟨.high,.low⟩,List.replicate n ⟨.low,.low⟩⟩

/-! The first interpretation of the yāna etc. glosses treats
them as common collocations. The gaṇa is open and includes the
two Vedic citations with punar. Kāśikā's asañjñārtha here extends
the treatment beyond names. We test the listed compound as a
whole and kta on its last member, without imposing the naming
condition of 146. The reading uses prayukta of the Puṣpā text.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.147.htm
-/

def increased := ["pravṛddha","prayukta","avahita","khaṭvārūḍha","kaviśasta",
  "punarutsyūta","punarniṣkṛta"]

def growth (x : Example) :=
  impose x (x.q.b.rightAffix == some .kta && known increased x.additional x.q.b.whole)

def Growth (x : Example) :=
  Known increased x.additional x.q.b.whole ∧ x.q.b.rightAffix = some .kta ∧
    Pattern .rightLast x.q.b x.q.tones

private def grown : Frame :=
  {left := word "pra" 0, right := word "vṛddha" 1, whole := "pravṛddha",
   kind := .tatpurusa, gati := true, rightAffix := some .kta}

-- coverage: 6.2.147 | exactGrowth | Give a listed pravṛddhādi compound final udātta on its kta member, including uses outside names.
-- reading: 6.2.147 | exactGrowth | Kāśikā first account with yāna etc. illustrative and both punar entries of the open group. | Independent compound lemma, further gaṇa records, final affix history, slots and proposed pitch. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactGrowth : RuleExact "6.2.147" growth Growth := by
  refine ⟨?_, ⟨{q := ⟨grown,[.low,.low,.high]⟩},by decide⟩,
    ⟨{q := ⟨grown,[.high,.low,.low]⟩},by decide⟩⟩
  intro x
  simp [growth,Growth,impose_iff,known_iff,and_assoc,and_left_comm,and_comm]

/-! Nyāsa takes the previous rule's atideśa itself as the object
of the prohibition. The input to a veto is an actual proposed
contour from 175, including which prescription was being transferred.
This makes no decision about the output of unrelated accent rules.
We use the SLP1 lexical keys of PitchExceptions **here only**.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.176.htm
-/

namespace Parts
open PitchExceptions

structure Test where
  t : Transfer
  partOfWhole : Bool
  additional : List Record := []

def units := ["guRa","akzara","CandomAna","sUkta","aDyAya"]

def veto (x : Test) :=
  x.partOfWhole && known units x.additional x.t.q.f.right && copyRule x.t

def Veto (x : Test) :=
  CopyRule x.t ∧ Known units x.additional x.t.q.f.right ∧ x.partOfWhole = true

private def cord : Transfer :=
  ⟨.general,⟨{left := "bahu", right := "guRa", kind := .bahu, manyOfRight := true},
      [.low,.low,.low,.udatta]⟩⟩

-- coverage: 6.2.176 | exactUnits | Veto the bahu transfer on guṇādi members denoting constituent parts.
-- reading: 6.2.176 | exactUnits | Nyāsa understood as a prohibition on the transfer in 175, with Kāśikā’s open lexical list. | The 175 prescription and contour under challenge, lexical additions, and part versus quality denotation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactUnits : RuleExact "6.2.176" veto Veto := by
  refine ⟨?_, ⟨⟨cord,true,[]⟩,by decide⟩, ⟨⟨cord,false,[]⟩,by decide⟩⟩
  intro x
  simp [veto,Veto,known_iff,exactTransfer.iff_spec,and_assoc,and_left_comm,and_comm]

end Parts

/-! The principal nirudakādi recitation uses nirulapa, niṣkālaka
and dustarīpa. The rival readings nirupala, niṣkālika and
nistarīpa or nistarīka are separate. Our entries are the lexical
compounds on the prādi and bahuvrīhi analyses. The ordinary
avyayībhāva already has the same pitch independently. The privative
niṣkālaka is a prādi compound on kālaka with kan, and dus in
dustarīpa expresses contempt. The pari provision is tested directly
on its two members.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.184.htm
-/

def dryKeys := ["nirudaka","nirulapa","nirmaśaka","nirmakṣika","niṣpeṣa",
   "nirajina","udajina","upājina"]

def pariKeys := ["hasta","pāda","keśa","karṣa"]

structure Privative extends Example where
  formation : Option (String × String) := none

def dry (x : Privative) :=
  let b := x.q.b
  impose x.toExample ([Kind.tatpurusa,.bahuvrihi].contains b.kind &&
    (if b.whole == "niṣkālaka" then b.kind == .tatpurusa && x.formation == some ("kāla","kan")
     else if b.whole == "dustarīpa" then b.kind == .tatpurusa && b.censure
     else (b.left.key == "pari" && pariKeys.contains b.right.key) ||
       known dryKeys x.additional b.whole))

def Dry (x : Privative) :=
  let b := x.q.b
  (b.kind = .tatpurusa ∨ b.kind = .bahuvrihi) ∧
   ((b.whole = "niṣkālaka" ∧ b.kind = .tatpurusa ∧ x.formation = some ("kāla","kan")) ∨
    (b.whole = "dustarīpa" ∧ b.kind = .tatpurusa ∧ b.censure = true) ∨
    (b.whole ≠ "niṣkālaka" ∧ b.whole ≠ "dustarīpa" ∧
      ((b.left.key = "pari" ∧ (b.right.key = "hasta" ∨ b.right.key = "pāda" ∨
       b.right.key = "keśa" ∨ b.right.key = "karṣa")) ∨ Known dryKeys x.additional b.whole))) ∧
   Pattern .rightLast b x.q.tones

private def water : Frame :=
  {left := word "nir" 0, right := word "udaka" 2, whole := "nirudaka", kind := .bahuvrihi}

-- coverage: 6.2.184 | exactDry | Assign final udātta to the open nirudakādi compounds, including the four pari combinations.
-- reading: 6.2.184 | exactDry | Kāśikā primary recitation and Nyāsa on prādi, bahuvrīhi, kan and the pejorative sense. | Lexical whole and members, compound analysis, secondary formation, sense, further entries and proposed contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/02/
theorem exactDry : RuleExact "6.2.184" dry Dry := by
  refine ⟨?_,⟨{q := ⟨water,score water .rightLast⟩},by decide⟩,
    ⟨{q := ⟨water,score water .leftFirst⟩},by decide⟩⟩
  intro x
  by_cases a : x.q.b.whole = "niṣkālaka"
  · simp [dry,Dry,impose_iff,a,show "niṣkālaka" ≠ "dustarīpa" by decide,and_assoc]
  by_cases j : x.q.b.whole = "dustarīpa"
  · simp [dry,Dry,impose_iff,j,show "dustarīpa" ≠ "niṣkālaka" by decide,and_assoc]
  simp [dry,Dry,impose_iff,known_iff,a,j,pariKeys,and_assoc]

/-! ### Single stem contours

Lexical keys are unaccented citation stems before inflection. Thus
in yuga the exceptional absence of guṇa on yuj is reflected by
the actual spelling at input. Nyāsa, 6.1.160, identifies prefixed
kvip for the three Vedic roots and takes stotra as a sāman.
The reading is vyadha and unrestricted uttama and śaśvattama.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.160.htm
-/

inductive Meaning where
  | epoch | yoke | poison | instrument | pit | action | object | other
  deriving DecidableEq

structure Single where
  m : Member
  suffixName : String := ""
  root : String := ""
  meaning : Meaning := .other
  preverbs : List String := []
  vedic : Bool := false
  inSaman : Bool := false
  actionCensured : Bool := false
  named : Bool := false
  agreement : Bool := false
  further : List Record := []
  tones : List Pitch

theorem low (m : Member) (ts : List Pitch) :
    Low m.rest.length ts ↔ ts = List.replicate m.rest.length .low := by
  simp [Low,List.eq_replicate_iff]

def finalPitch (x : Single) :=
  x.tones == List.replicate x.m.rest.length Pitch.low ++ [.high]

theorem finalPitch_iff (x : Single) : finalPitch x ↔ Final x.m x.tones := by
  simp [finalPitch,Final,low]

def meals := ["uñcha","mleccha","jañja","jalpa","bhakṣa","mantha","bhoga","deha"]
def tools := ["vega","veda","veṣṭa","bandha"]

def glean (x : Single) :=
  let w := x.m.key
  let s := x.suffixName
  let m := x.meaning
  ((s == "ghañ" &&
      (meals.contains w || (tools.contains w && m == .instrument) ||
       (w == "yuga" && x.root == "yuj" && [Meaning.epoch,.yoke].contains m) ||
       (w == "tāpa" && x.actionCensured))) ||
    (s == "ap" && (["japa","vyadha"].contains w ||
      [("gara",Meaning.poison),("dara",.pit)].contains (w,m))) ||
    (x.vedic && !x.preverbs.isEmpty && s == "kvip" && ["stu","yu","dru"].contains x.root) ||
    (w == "vartani" && x.inSaman) ||
    (w == "sāmba" && x.actionCensured) ||
    (s == "tamap" && ["uttama","śaśvattama"].contains w)) && finalPitch x

def Glean (x : Single) :=
  let w := x.m.key
  let s := x.suffixName
  let m := x.meaning
  ((s = "ghañ" ∧ (w ∈ meals ∨ (w ∈ tools ∧ m = .instrument) ∨
      (w = "yuga" ∧ x.root = "yuj" ∧ (m = .epoch ∨ m = .yoke)) ∨
      (w = "tāpa" ∧ x.actionCensured))) ∨
   (s = "ap" ∧ (w = "japa" ∨ w = "vyadha" ∨ w = "gara" ∧ m = .poison ∨
     w = "dara" ∧ m = .pit)) ∨
   (x.vedic ∧ x.preverbs ≠ [] ∧ s = "kvip" ∧
     (x.root = "stu" ∨ x.root = "yu" ∨ x.root = "dru")) ∨
   (w = "vartani" ∧ x.inSaman) ∨ (w = "sāmba" ∧ x.actionCensured) ∨
   (s = "tamap" ∧ (w = "uttama" ∨ w = "śaśvattama"))) ∧ Final x.m x.tones

private def poison : Single :=
  {m := word "gara" 1, suffixName := "ap", meaning := .poison, tones := [.low,.high]}

-- coverage: 6.1.160 | exactGlean | Give the last vowel of uñchādi stems udātta under the individual sense, suffix and register conditions.
-- reading: 6.1.160 | exactGlean | Puṣpā Kāśikā with vyadha, unrestricted superlatives and Nyāsa on Vedic prefixed kvip and stotra. | Stem with vowel tier, derivation including root and prefixes, meaning, Vedic and song context, censure and proposed pitch. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactGlean : RuleExact "6.1.160" glean Glean := by
  refine ⟨?_, ⟨poison,by decide⟩, ⟨{poison with meaning := .other},by decide⟩⟩
  intro x
  simp [glean,Glean,finalPitch_iff,and_assoc,or_assoc]

/-! ## Sūtra and vārttika at the end of the pāda

Siddhāntakaumudī 3933 reads the prescription as a Vedic option on
the following *saktha*. It explicitly places the more general verse
about the four positions under a separate vārttika. We certify the
sūtra on this reading. The examples with other heads and the other
placements under that verse are outside this reading of the sūtra.

Nyāsa confirms bahuvrīhi and the connection with the preceding
saktha. The kra qualification limits 198 in its own branch. We
keep the available ordinary outputs exactly as computed for 198
and the cit default. The extra Vedic accent falls on the a of
sakth, distinct from the final a supplied by ṣac. SLP1 is used
as in the imported PitchExceptions.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.2.199.htm
-/

namespace Veda
open PitchExceptions

def recite (q : Ask) :=
  q.f.vedic && ((saktha q.f && mark q ((seats q.f.first).length + 1)) || withCit q)

def Recite (q : Ask) :=
  q.f.vedic = true ∧ Saktha q.f ∧
   (High q (front q.f + 1) ∨ EndCompound q ∨ (¬ Kra q.f.first ∧ Keep q))

private def anji : Form :=
  {left := "aYji", right := "sakTi", second := "sakT", ending := .sac,
   kind := .bahu, vedic := true, old := [.low,.udatta]}

-- coverage: 6.2.199 | exactRecite | Optionally accent the start of saktha in a Vedic bahuvrīhi, preserving the prior alternatives.
-- reading: 6.2.199 | exactRecite | Siddhāntakaumudī 3933 sūtra reading, treating the general verse on four positions as the separate vārttika specified there. | Vedic use, compound type, sakthi and ṣac, realized members, prior first-member pitch and proposed contour. | https://sa.wikisource.org/wiki/%E0%A4%B8%E0%A4%BF%E0%A4%A6%E0%A5%8D%E0%A4%A7%E0%A4%BE%E0%A4%A8%E0%A5%8D%E0%A4%A4%E0%A4%95%E0%A5%8C%E0%A4%AE%E0%A5%81%E0%A4%A6%E0%A5%80/%E0%A4%AA%E0%A5%8D%E0%A4%B0%E0%A4%95%E0%A4%B0%E0%A4%A3%E2%80%8C%E0%A5%AC%E0%A5%A7-%E0%A5%AD%E0%A5%A7
theorem exactRecite : RuleExact "6.2.199" recite Recite := by
  refine ⟨?_,⟨⟨anji,[.low,.low,.udatta,.low]⟩,by decide⟩,
    ⟨⟨{anji with vedic := false},[.low,.low,.udatta,.low]⟩,by decide⟩⟩
  intro q
  simp [recite,Recite,saktha_iff,mark_iff,cakraContrast,lengthSeats,front,← and_or_left]

example : recite ⟨anji,[.low,.udatta,.low,.low]⟩ ∧
    recite ⟨anji,[.low,.low,.low,.udatta]⟩ ∧
    ¬ recite ⟨anji,[.udatta,.low,.low,.low]⟩ := by decide

end Veda

/-! ## Vṛṣādi

Use Puṣpā's list and suffix analyses. Thus taya is included and
mantra is independent. The disyllabic śama and raṇa of gaṇasūtra
173 are the exceptional ac formations. We take the Nyāsa's
restriction to names together with its interpretation of saṃmati
(agreement) and the respective action and object roles. The reading
extending the condition to mantra is separate. For vaha we take
the instrumental gha formation of gocarādi as specified in 3.3.119.
Further lexical entries of this open class are contextual, i.e.
attested for the given formation, independent of the tones queried.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.203.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.119.htm
-/

def acStems := ["vṛṣa","jana","jvara","graha","haya","gaya","naya","taya","aya",
  "aṃśa","veda","aśa","dava","mantra","kalpa"]

def simple := [("sūda","ka"),("śānti","ktic"),("kāma","ghañ"),("yāma","ghañ"),
               ("pāda","ghañ")]

def bull (x : Single) :=
  let w := x.m.key
  let a := x.suffixName
  (if ["śama","raṇa"].contains w then
    a == "ac" && x.named && x.agreement &&
      [("śama",Meaning.action),("raṇa",.object)].contains (w,x.meaning)
   else (a == "ac" && acStems.contains w) ||
    (a == "aṅ" && ["guhā","ārā","dhārā","kārā"].contains w) ||
    simple.contains (w,a) || (w == "vaha" && a == "gha" && x.meaning == .instrument) ||
    x.further.any fun e => e.lemma == w) &&
  x.tones == Pitch.high :: List.replicate x.m.rest.length .low

def Bull (x : Single) :=
  let w := x.m.key
  let a := x.suffixName
  (((w = "śama" ∧ x.meaning = .action ∨ w = "raṇa" ∧ x.meaning = .object) ∧
     a = "ac" ∧ x.named ∧ x.agreement) ∨
   (w ≠ "śama" ∧ w ≠ "raṇa" ∧
    ((a = "ac" ∧ w ∈ acStems) ∨
     (a = "aṅ" ∧ (w = "guhā" ∨ w = "ārā" ∨ w = "dhārā" ∨ w = "kārā")) ∨
     (w = "sūda" ∧ a = "ka") ∨ (w = "śānti" ∧ a = "ktic") ∨
     ((w = "kāma" ∨ w = "yāma" ∨ w = "pāda") ∧ a = "ghañ") ∨
     (w = "vaha" ∧ a = "gha" ∧ x.meaning = .instrument) ∨
     (∃ e ∈ x.further, e.lemma = w)))) ∧ Initial x.m x.tones

private def carrying : Single :=
  {m := word "vaha" 1, suffixName := "gha", meaning := .instrument, tones := [.high,.low]}

-- coverage: 6.1.203 | exactBull | Give initial udātta to vṛṣādi including the paired meanings of śama and raṇa and the gocarādi vaha.
-- reading: 6.1.203 | exactBull | Puṣpā Kāśikā with taya and independent mantra, Nyāsa on designation, agreement and the two roles in gaṇa rule 173. | Independent suffix history and sense, naming, contextual extensions of the open class, vowel slots and proposed contour. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
theorem exactBull : RuleExact "6.1.203" bull Bull := by
  refine ⟨?_,⟨carrying,by decide⟩,⟨{carrying with suffixName := "ghañ"},by decide⟩⟩
  intro x
  by_cases p : x.m.key = "śama"
  · simp [bull,Bull,p,Initial,low,show "śama" ≠ "raṇa" by decide,
      and_assoc,and_left_comm,and_comm]
  by_cases q : x.m.key = "raṇa"
  · simp [bull,Bull,q,Initial,low,show "raṇa" ≠ "śama" by decide,
      and_assoc,and_left_comm,and_comm]
  simp [bull,Bull,p,q,Initial,low,simple,or_and_right,or_assoc,and_assoc]

/-! Controls on the same analyses with a changed semantic role,
terminal affix, compound status or register. -/

private def pacification : Single :=
  {m := word "śama" 1, suffixName := "ac", named := true, agreement := true,
   meaning := .action, tones := [.high,.low]}

example : bull pacification = true ∧
    bull {pacification with meaning := .object} = false ∧
    bull {pacification with named := false} = false := by decide

private def hymn : Single :=
  {m := word "pariṣṭut" 2, suffixName := "kvip", root := "stu",
   preverbs := ["pari"], vedic := true, tones := [.low,.low,.high]}

example : glean hymn = true ∧ glean {hymn with vedic := false} = false ∧
    glean {hymn with preverbs := []} = false := by decide

example : growth {q := ⟨{grown with rightAffix := some .ktavatu},score grown .rightLast⟩} =
    false ∧ dry {q := ⟨{water with kind := .avyayibhava},score water .rightLast⟩} =
    false := by decide

example : second 136 = [.second,.initial] ∧ second 137 = [.second] ∧
    second 199 ++ last 199 = [.second,.final,.high] ∧
    second 200 ++ last 200 = [] := by decide

end Panini.Certified.AccentDomains
