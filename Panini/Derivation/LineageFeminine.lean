import Panini.Batch.B007
import Panini.Batch.B013
import Panini.Batch.B063
import Panini.Batch.B064
import Panini.Batch.B065
import Panini.Batch.B066
import Panini.Batch.B067
import Panini.Batch.B068
import Panini.Batch.B069
import Panini.Batch.B158
import Panini.Batch.B159
import Panini.Batch.B185
import Panini.Grammar.Phonemes

/-!
# Feminine derivation around the taddhita heading

All examples are principal bases in a feminine use. We produce
unaccented stems, before case inflection. An empty list means only
that a particular operation in this file gives no output. In
particular the lineage fragment below asks for the paths in
4.1.78–81. It does not enumerate ordinary feminine alternatives for
bases outside that fragment.

Kāśikā ad 4.1.73 on the two readings of baidī, 4.1.75 on eastern
āvaṭyāyanī, and 4.1.77 with the Nyāsa on age and the Bālamanoramā
on n loss. The gaṇa assignment of avaṭa is supplied.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.73.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.74.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.75.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.76.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.77.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.17.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.48.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.104.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.17.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm
-/

namespace Panini.Derivation.LineageFeminine

open Batch Grammar
open B067 (Feminine Affix Introduction Relation Patronymic Nucleus)

def initialGrade (w : String) :=
  String.mk (B069.strengthen (B158.aiEdit (.tad .other) w.data))

def baida := initialGrade "bida" ++ "a"

/-- Select the two contrasted readings, restricted to añ from Bida.
The relation to a male bearer is supplied separately from the
descent calculation for that bearer. -/
inductive Use where
  | className | wife
  deriving DecidableEq, Repr

def bida (u : Use) (genitive : Bool) (n : Nat) : List Feminine :=
  let ps := B068.derive "bida" {feminine := u == .className} genitive (.descent n) false
  if [B068.Affix.«añ»] ∈ ps then
    match B067.classFeminine baida .aNj (u == .className) with
    | some f => [f]
    | none =>
      (B065.byAssociation (baida.dropRight 1) true (u == .wife)).map
        fun a => ⟨B065.spell a,⟨41048,.ngISh⟩⟩
  else []

def baidi : Use → Feminine
  | .className => ⟨"baidī",⟨41073,.ngIn⟩⟩
  | .wife => ⟨"baidī",⟨41048,.ngISh⟩⟩

-- coverage: 4.1.104 | baida_split | Use the gotra añ path for Bida, excluding the immediate iñ from this particular construction.
-- coverage: 4.1.73 | baida_split | On this añ input the class reading invokes ṅīn and the relationship to a man does not.
-- coverage: 4.1.48 | baida_split | In the wife reading apply relational ṅīṣ to the designation baida.
-- connects: Panini.Batch.B068 | Panini.Batch.B067 | baida_split | The number of generations controls access to the class feminine in ṅīn from an actual añ path.
-- connects: Panini.Batch.B065 | Panini.Batch.B067 | baida_split | Spelling does not distinguish relational ṅīṣ from the jāti ṅīn.
theorem baida_split (u : Use) (g : Bool) (n : Nat) :
    bida u g n = if g = true ∧ 2 ≤ n then [baidi u] else [] := by
  match n with
  | 0 | 1 | 2 => cases g <;> cases u <;> decide
  | k + 3 =>
    have h : 2 ≤ k + 3 := by omega
    cases g <;> cases u <;> simp only [h] <;> rfl

theorem stem_insufficient :
    ¬ ∃ read : String → Affix, ∀ u f, f ∈ bida u true 2 → read f.stem = f.source.suffix := by
  rintro ⟨read,h⟩
  have c := h .className (baidi .className) (by decide)
  have w := h .wife (baidi .wife) (by decide)
  exact (by decide : Affix.ngIn ≠ .ngISh) (c.symm.trans w)

/-- Distinguish the affixes introduced under the heading from ṣpha,
which is explicitly designated taddhita earlier in 4.1.17. -/
inductive Tagged where
  | headed (a : Affix)
  | spha
  deriving DecidableEq, Repr

def avatya := initialGrade "avaṭa" ++ "ya"

def easternStem (s : String) : Option String := do
  let body := B159.expandInitial ['P','a']
  let extended ← Phonemes.slpToIAST? (String.mk (B158.aiEdit .feminineI body ++ ['I']))
  return String.mk (B158.aiEdit (.tad .longA) s.data) ++ extended

def avata (school : B064.School) : Option (String × List Tagged) := do
  let history : List Introduction := [⟨41105,.yaNj⟩]
  let a : B064.AStem := { stem := avatya, suffixName := "yañ", source := "avaṭa",
                          sense := .offspring }
  if B064.aChoice false school .ordinary a = .sphaNgis then
    return (← easternStem a.stem,(B067.secondary history).map Tagged.headed ++ [.spha])
  let f ← B067.cap a.stem .yaNj (school == .eastern)
  return (f.stem, (B067.secondary (history ++ [f.source])).map Tagged.headed)

-- coverage: 4.1.17 | schools | The eastern ṣpha is itself taddhita by express designation and is followed by ṅīṣ.
-- coverage: 4.1.75 | schools | General āvaṭyā takes cāp in place of the yañ default. Eastern āvaṭyāyanī has a different derivation.
-- coverage: 7.1.2 | schools | Expand initial ph of ṣpha to āyan on the eastern branch.
-- connects: Panini.Batch.B064 | Panini.Batch.B067 | schools | General cāp supersedes the earlier ṅīp route but leaves the eastern ṣpha route intact.
-- connects: Panini.Batch.B159 | Panini.Batch.B158 | schools | Expand ph before deletion of the final a in the ī derivative.
theorem schools (s : B064.School) :
    B064.yanChoice s "avaṭa" .offspring = (if s = .eastern then .sphaNgis else .ngip) ∧
    avata s = if s = .eastern then some ("āvaṭyāyanī",[.headed .yaNj,.spha])
              else some ("āvaṭyā",[.headed .yaNj]) := by
  cases s <;> decide +kernel

/-- Ti is consonant-initial and within the svādi range. Compare a
vowel-initial suffix feature as a control at the n-loss step. -/
def beforeTi (onset : Sound) : String :=
  let status := B013.svadiStatus "yuvan" ⟨onset,none,false⟩
  let xs := B185.nLopa ⟨[.y,.u,.v,.a],.n⟩ (B007.isStem .simple) (status == .pada) .other
  Integration.Nasal.spell (xs.map B163.Phone.listed)

def age (w : String) (principal : Bool) : Option String := do
  guard principal
  let f ← B067.young w
  guard (B067.secondary [f.source] = [.ti])
  guard (B007.isStem (.taddhita .simple))
  let s := beforeTi .t ++ "ti"
  guard ((B066.classAffix (.simple s) .nonClass false).isNone)
  return s

-- coverage: 4.1.76 | age_name | The post-heading ti feeds secondary stem designation, unlike cāp and ṅīn.
-- coverage: 4.1.77 | age_name | Ti overrides the n-final feminine for principal yuvan. An age term fails the human class test for further ṅīṣ.
-- coverage: 8.2.7 | age_name | Delete nominal n before the consonant-initial ti in the pada environment, with a vowel-onset control.
-- connects: Panini.Batch.B013 | Panini.Batch.B185 | age_name | The t onset gives the pada property needed for n deletion.
-- connects: Panini.Batch.B067 | Panini.Batch.B066 | age_name | Treat this human age designation as non-jāti at the short-i feminine test.
theorem age_name (w : String) (p : Bool) :
    (age w p = some "yuvati" ↔ p = true ∧ w = "yuvan") ∧
    B063.proposals .feminine (.regular "yuvan" []) = [.extended "yuvan" .ngip] ∧
    B067.secondary [⟨41073,.ngIn⟩,⟨41074,.cAp⟩,⟨41077,.ti⟩] = [.ti] ∧
    beforeTi .t = "yuva" ∧ beforeTi .i = "yuvan" ∧
    B066.classAffix (.simple "yuvati") .humanClass false = some .ngis := by
  constructor
  · by_cases h : w = "yuvan"
    · subst w
      cases p <;> decide +kernel
    · simp [age, B067.young, h, guard]
  · decide +kernel


/-! ### Scanning the patronymic

The penult in 4.1.78 presupposes at least three nuclei. A long
vowel and a short vowel before a cluster are the two ways to make
it heavy. Do not count the two characters of an aspirate as a cluster
or the two components of a diphthong as separate vowels.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.78.htm
-/

open B163 (Phone Stem vowel)

def consonants (tail : Stem) : Nat :=
  (tail.takeWhile fun p => !vowel p).length

private theorem complement (p : Phone) :
    p.base ∈ decode .h 14 ↔ vowel p = false := by
  cases p with
  | listed x => cases x <;> decide
  | _ => decide

theorem cluster_iff (xs : Stem) :
    B013.startsCluster (xs.map Phone.base) = true ↔ 2 ≤ consonants xs := by
  match xs with
  | [] => decide
  | [x] =>
    cases hx : vowel x <;> simp [B013.startsCluster, consonants, hx]
  | x :: y :: ys =>
    cases hx : vowel x <;> cases hy : vowel y <;>
      simp [B013.startsCluster, complement, consonants, hx, hy]

def nucleus (q : B013.Quantity) (tail : Stem) : Nucleus :=
  ⟨q == .long,consonants tail⟩

-- coverage: 1.4.11 | weight_iff | Two following consonants measured on actual phones make a short penult heavy.
-- coverage: 1.4.12 | weight_iff | A long penult suffices regardless of the following cluster.
-- connects: Panini.Batch.B013 | Panini.Batch.B067 | weight_iff | For all tails, the count used by the lineage gate equals the guru test on the encoded sounds.
theorem weight_iff (q : B013.Quantity) (tail : Stem) (first : List Nucleus)
    (extra last : Nucleus) :
    B067.heavyPenult (first ++ [extra,nucleus q tail,last]) = true ↔
      B013.weights q (tail.map Phone.base) = [.guru] := by
  have h := cluster_iff tail
  cases q
  · cases hc : B013.startsCluster (tail.map Phone.base) <;>
      simp [B067.heavyPenult,nucleus,B013.weights,B013.proposedWeights,hc,← h]
  · simp [B067.heavyPenult,nucleus,B013.long_always_heavy]

def quantity : Phone → B013.Quantity
  | .listed .a | .listed .i | .listed .u | .listed .«ṛ» | .listed .«ḷ» => .short
  | _ => .long

def profile : Stem → List Nucleus
  | [] => []
  | p :: ps =>
    if vowel p then nucleus (quantity p) ps :: profile ps else profile ps

theorem count_nuclei (ps : Stem) :
    (profile ps).length = (ps.filter vowel).length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases h : vowel p <;> simp [profile,h,ih]

/-- A longest-token reading is specified for these lexical names, which
do not contain hiatus or an unaspirated stop followed by independent h.
The inventory check below validates that reading against the stem. -/
def readStem (w : String) : Stem := (Phonemes.readIAST w).headD []

def scan (w : String) := profile (readStem w)

theorem syllables :
    scan "vārāhi" = B067.varahi.nuclei ∧ scan "pauṇiki" = B067.pauniki.nuclei ∧
    scan "daivayajñi" = B067.daivayajni.nuclei ∧
    scan "kāṇṭheviddhi" = [⟨true,2⟩,⟨true,1⟩,⟨false,2⟩,⟨false,0⟩] ∧
    B067.heavyPenult (scan "krauḍi") = false := by decide +kernel


/-! ### Inferring the input to ṣyaṅ

We use the named examples of the Kāśikā. Krauḍi and Lāḍi are
supplied as existing iñ stems, following the Nyāsa's analysis of
the initial portion of the list. The remaining inputs name the
ancestor before vṛddhi. We take the reading kaṇṭheviddha with ṭh
and retain the written internal e. Vasiṣṭha and Dakṣa are
controls for an ṛṣi and a disyllabic derivative respectively.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.79.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.80.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.81.htm
https://sanskritvidya.com/panini/4/1/81
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.92.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.95.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.114.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.162.htm
-/

inductive Name where
  | varaha | karisa | kumuda
  | punika | bhunika | mukhara
  | kraudi | ladi
  | devayajna | sucivrksa | satyamugra | kantheviddha
  | vasistha | daksa
  deriving DecidableEq, Repr

def Name.raw : Name → String
  | .varaha => "varāha" | .karisa => "karīṣagandhi" | .kumuda => "kumudagandhi"
  | .punika => "puṇika" | .bhunika => "bhuṇika" | .mukhara => "mukhara"
  | .kraudi => "krauḍi" | .ladi => "lāḍi"
  | .devayajna => "devayajña" | .sucivrksa => "śucivṛkṣa"
  | .satyamugra => "satyamugra" | .kantheviddha => "kaṇṭheviddha"
  | .vasistha => "vasiṣṭha" | .daksa => "dakṣa"

def Name.supplied (r : Name) : Bool := r == .kraudi || r == .ladi

def incoming (r : Name) : Affix :=
  if r.supplied then .iNj
  else if !(B069.lexicalChoices r.raw).isEmpty then .aN
  else if B068.regular r.raw = .«iñ» then .iNj else .aN

def patronymic (r : Name) : String :=
  if r.supplied then r.raw
  else B069.render r.raw (B069.plain (if incoming r = .iNj then .iNj else .aN))

def context (r : Name) (rel : Relation) : Patronymic :=
  let w := patronymic r
  ⟨r.raw,w,incoming r,rel,r == .vasistha,scan w⟩

def names : List Name :=
  [.varaha,.karisa,.kumuda,.punika,.bhunika,.mukhara,.kraudi,.ladi,
   .devayajna,.sucivrksa,.satyamugra,.kantheviddha,.vasistha,.daksa]

theorem names_complete (r : Name) : r ∈ names := by cases r <;> decide

-- coverage: 4.1.95 | patronymics | Apply the a-final iñ default to the selected names outside the lexical override.
-- coverage: 4.1.114 | patronymics | The ṛṣi Vasiṣṭha takes aṇ in place of its regular iñ proposal.
-- connects: Panini.Batch.B068 | Panini.Batch.B069 | patronymics | For every newly formed stem the default adjusted for the lexical override gives exactly the name generator's list.
-- connects: Panini.Grammar.Phonemes | Panini.Batch.B069 | patronymics | The selected segmentation preserves every computed spelling and agrees with the separate diphthong-aware count.
theorem patronymics (r : Name) :
    (r.supplied = false → B069.nameForms r.raw = [patronymic r]) ∧
    Integration.Nasal.spell (readStem (patronymic r)) = patronymic r ∧
    (scan (patronymic r)).length = B069.vowels (patronymic r).data ∧
    (incoming r = .aN ↔ r = .vasistha ∨ r = .karisa ∨ r = .kumuda) := by
  cases r <;> decide +kernel

theorem profile_check :
    names.map patronymic =
      ["vārāhi","kārīṣagandha","kaumudagandha","pauṇiki","bhauṇiki","maukhari",
       "krauḍi","lāḍi","daivayajñi","śaucivṛkṣi","sātyamugri","kāṇṭheviddhi",
       "vāsiṣṭha","dākṣi"] ∧
    names.filter (fun r => B067.heavyPenult (scan (patronymic r))) =
      [.varaha,.karisa,.kumuda,.devayajna,.sucivrksa,.satyamugra,.kantheviddha,.vasistha] ∧
    context .varaha .gotra = B067.varahi ∧
    context .punika .gotra = B067.pauniki ∧
    context .devayajna .gotra = B067.daivayajni := by decide +kernel

/-! ### Replacement, addition, or direct feminine formation

Following the Kāśikā, take 78 and 79 as replacement of aṇ or iñ.
Use the affix analysis of 80. At 81 we represent the old mandatory
gotra replacement as optional. For immediate descent we add ṣyaṅ
as a new possibility. The choice of derivational analysis is explicit,
without claiming that spelling distinguishes it. The direct branch
goes through the human-class test of 4.1.65.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.65.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm
-/

inductive Treatment where
  | replace (rule : Nat)
  | add (rule : Nat)
  | direct
  deriving DecidableEq, Repr

structure Product where
  treatment : Treatment
  result : Feminine
  deriving DecidableEq, Repr

def yaRoute (p : Patronymic) : Treatment :=
  if B067.variants p then
    if p.relation = .gotra then .replace 41081 else .add 41081
  else if B067.standard p then .replace 41078
  else if B067.clanPart p then .replace 41079
  else .add 41080

def finish (p : Patronymic) (a : Affix) : Option Product := do
  match a with
  | .ShyaNg =>
    let t := yaRoute p
    let base := match t with
      | .replace _ => p.stem.dropRight 1
      | _ => String.mk (B158.aiEdit (.tad .other) p.stem.data)
    let f ← B067.cap (base ++ "ya") a false
    return ⟨t,f⟩
  | .ngISh =>
    let suffix ← B066.classAffix (.simple p.stem) .humanClass false
    guard (suffix = .ngis)
    let body := String.mk (B158.aiEdit .feminineI p.stem.data)
    return ⟨.direct,⟨body ++ "ī",⟨41065,.ngISh⟩⟩⟩
  | _ => none

def products (r : Name) (rel : Relation) :=
  let p := context r rel
  (B067.lineage p).filterMap (finish p)

def stems (r : Name) (rel : Relation) :=
  (products r rel).map (fun f => f.result.stem)

-- coverage: 4.1.74 | lineage_replay | Every licensed ṣyaṅ feeds cāp even though a direct ṅīṣ option can bypass it.
-- coverage: 4.1.65 | lineage_replay | For each of the four optional iñ names only a successful short-i human class test supplies the direct alternative.
-- coverage: 6.4.148 | lineage_replay | On the addition and direct ī routes remove the short i of the existing patronymic.
-- connects: Panini.Batch.B067 | Panini.Batch.B066 | lineage_replay | Replay the complete stem and final affix choice after subjecting direct ṅīṣ to the earlier class test.
-- connects: Panini.Batch.B067 | Panini.Batch.B158 | lineage_replay | Recompute independent feminine and taddhita boundary operations on the actual proposed branches.
theorem lineage_replay (r : Name) (rel : Relation) :
    (products r rel).map Product.result = B067.lineageStems (context r rel) := by
  have h : names.map (fun x => (products x rel).map Product.result) =
      names.map (fun x => B067.lineageStems (context x rel)) := by
    cases rel <;> decide +kernel
  exact List.map_eq_map_iff.mp h r (names_complete r)


/-- A replacement changes the exponent without introducing an
independent suffix. Only the new introductions after the patronymic
are counted here. -/
def added (x : Product) : List Affix :=
  let new : List Introduction := match x.treatment with
    | .add n => [⟨n,.ShyaNg⟩]
    | _ => []
  B067.secondary (new ++ [x.result.source])

def cap (t : Treatment) (w : String) : Product := ⟨t,⟨w,⟨41074,.cAp⟩⟩⟩
def direct (w : String) : Product := ⟨.direct,⟨w,⟨41065,.ngISh⟩⟩⟩

/-- Independent list of expected readings including branch order.
Outside the two descent contexts, 80 still applies to its listed
stems. Other uses are excluded from the inverse below. -/
def expected (r : Name) (rel : Relation) : List Product :=
  let mandatory := fun (n : Nat) (s : String) =>
    if rel = .gotra then [cap (.replace n) s] else []
  let both := fun (s i : String) =>
    if rel = .unrelated then []
    else [cap (if rel = .gotra then .replace 41081 else .add 41081) s,direct i]
  match r with
  | .varaha => mandatory 41078 "vārāhyā"
  | .karisa => mandatory 41078 "kārīṣagandhyā"
  | .kumuda => mandatory 41078 "kaumudagandhyā"
  | .punika => mandatory 41079 "pauṇikyā"
  | .bhunika => mandatory 41079 "bhauṇikyā"
  | .mukhara => mandatory 41079 "maukharyā"
  | .kraudi => [cap (.add 41080) "krauḍyā"]
  | .ladi => [cap (.add 41080) "lāḍyā"]
  | .devayajna => both "daivayajñyā" "daivayajñī"
  | .sucivrksa => both "śaucivṛkṣyā" "śaucivṛkṣī"
  | .satyamugra => both "sātyamugryā" "sātyamugrī"
  | .kantheviddha => both "kāṇṭheviddhyā" "kāṇṭheviddhī"
  | .vasistha | .daksa => []

-- coverage: 4.1.78 | all_forms | Long or cluster-heavy penults of non-sage gotra aṇ and iñ feed replacement, with ṛṣi and short-name controls.
-- coverage: 4.1.79 | all_forms | Three gotrāvayava stems reach the cāp form despite their light penults, only in gotra.
-- coverage: 4.1.80 | all_forms | Krauḍi and lāḍi qualify by lexical entry even without the gotra condition.
-- coverage: 4.1.81 | all_forms | Each of the four iñ inputs has two feminine forms in immediate descent and gotra and none from this rule outside descent.
-- connects: Panini.Batch.B069 | Panini.Batch.B067 | all_forms | The graded name feeds the weight test and the final choice of yaṅ and cāp or direct ī, retaining each branch.
theorem all_forms (r : Name) (rel : Relation) : products r rel = expected r rel := by
  have h : names.map (products · rel) = names.map (expected · rel) := by
    cases rel <;> decide +kernel
  exact List.map_eq_map_iff.mp h r (names_complete r)

def optionalNames : List Name := [.devayajna,.sucivrksa,.satyamugra,.kantheviddha]

-- coverage: 4.1.76 | histories | In this analysis the added ṣyaṅ is under the heading. Replacement of the inherited affix adds no new introduction.
theorem histories (r : Name) (hr : r ∈ optionalNames) :
    (products r .gotra).map added = [[],[]] ∧
    (products r .immediate).map added = [[.ShyaNg],[]] ∧
    products r .gotra ≠ products r .immediate ∧
    stems r .gotra = stems r .immediate := by
  unfold stems
  rw [all_forms, all_forms]
  simp only [optionalNames,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl <;> decide

def descent (r : Name) (genitive : Bool) (distance : Nat) : List String :=
  if genitive then
    match distance with
    | 0 => []
    | 1 => stems r .immediate
    | _ + 2 => stems r .gotra
  else []

-- coverage: 4.1.92 | depth | The genitive relation and positive descent are required in the descendant query, including the listed names.
-- coverage: 4.1.162 | depth | From the grandchild onward use the gotra analysis, in contrast to the single-edge case.
theorem depth (r : Name) (g : Bool) (n : Nat) :
    descent r g n ≠ [] ↔ g = true ∧ r ≠ .vasistha ∧ r ≠ .daksa ∧
      (2 ≤ n ∨ (n = 1 ∧ (r.supplied = true ∨ r ∈ optionalNames))) := by
  match n with
  | 0 => simp [descent]
  | 1 =>
    cases g
    · simp [descent]
    · simp only [descent,stems,all_forms]
      cases r <;> decide
  | k + 2 =>
    have h : 2 ≤ k + 2 := by omega
    cases g
    · simp [descent]
    · simp only [descent,stems,all_forms,h,true_or]
      cases r <;> decide


/-! ### Inverse on the descendant fragment

The inverse exposes the analysis of ṣyaṅ as well as the final
feminine introduction. The dictionary uses the independently
checked table to avoid repeatedly scanning each name in a search.
-/

structure Reading where
  name : Name
  relation : Relation
  branch : Product
  deriving DecidableEq, Repr

def inventory : List Reading :=
  names.flatMap fun r =>
    [Relation.immediate,.gotra].flatMap fun rel =>
      (expected r rel).map (Reading.mk r rel)

def parse (s : String) : List Reading :=
  inventory.filter fun x => x.branch.result.stem == s

theorem in_inventory (r : Name) (rel : Relation) (f : Product) :
    ⟨r,rel,f⟩ ∈ inventory ↔ rel ≠ .unrelated ∧ f ∈ products r rel := by
  cases rel <;> simp [inventory,names_complete,all_forms]

theorem parse_iff (w : String) (x : Reading) :
    x ∈ parse w ↔ x.relation ≠ .unrelated ∧ x.branch ∈ products x.name x.relation ∧
      x.branch.result.stem = w := by
  obtain ⟨r,rel,f⟩ := x
  simp only [parse,List.mem_filter,in_inventory,beq_iff_eq,and_assoc]

def identityOf (x : Reading) := (x.name,x.relation,x.branch.result.source.suffix)

def alternatives (r : Name) (a : Affix) : List (Name × Relation × Affix) :=
  if r.supplied = true ∨ r ∈ optionalNames then
    [(r,.immediate,a),(r,.gotra,a)]
  else [(r,.gotra,a)]

theorem recovery (r : Name) (rel : Relation) (f : Product)
    (hr : rel ≠ .unrelated) (hf : f ∈ products r rel) :
    (parse f.result.stem).map identityOf = alternatives r f.result.source.suffix := by
  have h : inventory.map (fun x => (parse x.branch.result.stem).map identityOf) =
      inventory.map (fun x => alternatives x.name x.branch.result.source.suffix) := by
    decide +kernel
  exact List.map_eq_map_iff.mp h ⟨r,rel,f⟩ ((in_inventory r rel f).mpr ⟨hr,hf⟩)

theorem exists_reading (w : String) (r : Name) (rel : Relation) (hr : rel ≠ .unrelated) :
    w ∈ stems r rel ↔ ∃ x ∈ parse w, x.name = r ∧ x.relation = rel := by
  rw [stems, List.mem_map]
  constructor
  · rintro ⟨b,hb,hw⟩
    exact ⟨⟨r,rel,b⟩,(parse_iff w _).mpr ⟨hr,hb,hw⟩,rfl,rfl⟩
  · rintro ⟨x,hx,rfl,rfl⟩
    exact ⟨x.branch,((parse_iff w x).mp hx).2⟩

theorem inverse_depth (w : String) (r : Name) (n : Nat) (g : Bool) :
    w ∈ descent r g n ↔ g = true ∧
      ∃ x ∈ parse w, x.name = r ∧
        ((n = 1 ∧ x.relation = .immediate) ∨ (2 ≤ n ∧ x.relation = .gotra)) := by
  cases g
  · simp [descent]
  · match n with
    | 0 => simp [descent]
    | 1 => simpa [descent] using exists_reading w r .immediate (by decide)
    | k + 2 =>
      have h : 2 ≤ k + 2 := by omega
      have h' : k + 2 ≠ 1 := by omega
      simpa [descent,h,h'] using exists_reading w r .gotra (by decide)

theorem no_descent_classifier :
    ¬ ∃ classify : String → Relation,
      ∀ w x, x ∈ parse w → classify w = x.relation := by
  rintro ⟨f,h⟩
  have directChild := h "daivayajñyā"
    ⟨.devayajna,.immediate,cap (.add 41081) "daivayajñyā"⟩ (by decide)
  have descendant := h "daivayajñyā"
    ⟨.devayajna,.gotra,cap (.replace 41081) "daivayajñyā"⟩ (by decide)
  exact (by decide : Relation.immediate ≠ .gotra) (directChild.symm.trans descendant)

theorem inverse_examples :
    inventory.length = 26 ∧
    (inventory.map (fun x => x.branch.result.stem)).eraseDups.length = 16 ∧
    (parse "vārāhyā").map identityOf = [(.varaha,.gotra,.cAp)] ∧
    (parse "maukharyā").map identityOf = [(.mukhara,.gotra,.cAp)] ∧
    (parse "śaucivṛkṣī").map identityOf =
      [(.sucivrksa,.immediate,.ngISh),(.sucivrksa,.gotra,.ngISh)] ∧
    parse "vāsiṣṭhyā" = [] ∧ parse "dākṣyā" = [] ∧ parse "vārāhi" = [] := by
  decide +kernel

end Panini.Derivation.LineageFeminine
