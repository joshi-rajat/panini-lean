import Panini.RuleExact
import Panini.Batch.B108
import Panini.Certified.FamilyNames
import Panini.Certified.RegionalSense
import Panini.Certified.Possession

/-!
# Usage in three taddhita prescriptions

Each operation concerns the derivational choice after 4.1.82.
The source keys are lexical identities in the senses of the cited
examples. Homonyms need different keys. The classes and semantic
connections are tested separately from the evidence for usage.

## What a citation supplies

A reading records the lexical base and the *sense* of a derivative,
a context key (e.g. a particular tradition or passage), and a whole
word normalized to its stem. In that word a lexical analysis aligns
the left segment with the source. The segment can show the independent
effects of grade, truncation, etc. before the right segment. For
instance the left part of glaucukāyanaka is glaucukāyan from
glucukāyani. Normalize later sandhi, inflection, and any feminine
extension before making this comparison. The evidence does not contain
the name of a taddhita, an instruction to use one, or a rule number.
On the different surface segments and their grade contrast see
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.2.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.117.htm

The input analysis must distinguish homonymous derivations, e.g. a
secondary diminutive in ka attached to a complete family name is a
different sense and has a different boundary. A whole citation must
have the expected right segment *at the aligned boundary*. Neither
a similar word ending nor use of the same derivative in another sense
suffices. The traditional examples are built in. Additional evidence
is scoped to the intended context, with its own lexical alignment.
The positive tests are complete relative to that analysis of usage.
A gap means insufficient evidence. A lexical exception is independent
of the contents of the extra corpus.
-/
namespace Panini.Certified.RegionalUsage

inductive Use where
  | offspring | familyDevotion | warriorDevotion
  | vedicPossession | ordinaryPossession | other
  deriving DecidableEq

structure Citation where
  base : String
  sense : Use
  context : String
  left : String
  word : String
  deriving DecidableEq

structure Corpus where
  context : String := ""
  examples : List Citation := []

def seen (c : Corpus) (s : String) (u : Use) (ending : String) :=
  c.examples.any fun a =>
    a.base == s && a.sense == u && a.context == c.context &&
    !a.left.toList.isEmpty && a.word == a.left ++ ending

def Attested (c : Corpus) (s : String) (u : Use) (ending : String) :=
  ∃ first rest, let left := String.mk (first :: rest)
               Citation.mk s u c.context left (left ++ ending) ∈ c.examples

theorem seen_iff (c : Corpus) (s : String) (u : Use) (e : String) :
    seen c s u e ↔ Attested c s u e := by
  simp only [seen,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨k,v,t,l,w⟩,hm,⟨⟨⟨⟨a,b⟩,d⟩,f⟩,g⟩⟩
    change k = s at a
    change v = u at b
    change t = c.context at d
    change w = l ++ e at g
    subst k v t w
    cases l with
    | mk xs =>
      cases xs with
      | nil => contradiction
      | cons h r => exact ⟨h,r,hm⟩
  · rintro ⟨h,r,hm⟩
    exact ⟨_,hm,⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩⟩

/-- For additional citations independently predict the source's left
segment from the ordinary phonology of the intended attachment.
This does not inspect the attested word. A phiñ formation with a
strengthened left segment cannot witness unstrengthened phin merely
by ending in āyani. -/
def check (c : Corpus) (s : String) (u : Use) (host ending : String) :=
  seen {c with examples := c.examples.filter fun a => a.left == host} s u ending

def Evidence (c : Corpus) (s : String) (u : Use) (host ending : String) :=
  host.toList ≠ [] ∧ Citation.mk s u c.context host (host ++ ending) ∈ c.examples

theorem check_iff (c : Corpus) (s : String) (u : Use) (host e : String) :
    check c s u host e ↔ Evidence c s u host e := by
  rw [check,seen_iff]
  constructor
  · rintro ⟨h,r,hm⟩
    obtain ⟨ex,eq⟩ := List.mem_filter.mp hm
    change (String.mk (h::r) == host) = true at eq
    rw [← beq_iff_eq.mp eq]
    exact ⟨by simp,ex⟩
  · rintro ⟨hn,hm⟩
    cases host with
    | mk xs =>
      cases xs with
      | nil => contradiction
      | cons h r => exact ⟨h,r,List.mem_filter.mpr ⟨hm,by simp⟩⟩

inductive Finding where
  | exception | positive | unknown
  deriving DecidableEq

def assess (blocked evidence : Bool) :=
  if blocked then Finding.exception else if evidence then .positive else .unknown

theorem positive_iff (b e : Bool) :
    assess b e = .positive ↔ b = false ∧ e = true := by
  cases b <;> cases e <;> decide

theorem gap_iff (b e : Bool) :
    assess b e = .unknown ↔ b = false ∧ e = false := by
  cases b <;> cases e <;> decide

/-! ## The eastern phin

In the Kāśikā and Nyāsa the geographical reference honours the
teachers, not a restriction that the bearer of the name live in
the east. It gives an option on the attested non-vṛddha sources.
Contrast the earlier phiñ, which also gives āyani but attracts
vṛddhi. The input includes the *technical* vṛddha classification
and the independently available earlier derivations (including
whatever changes their bases undergo). We retain these alternatives
when phin is available. The earlier prescriptions decide them
independently even where phin has no support.

The Nyāsa at 4.3.99 supplies mlucuka as well as glucuka. The two
negative examples are the sources of dākṣi and plākṣi.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.160.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.99.htm
-/

namespace Eastern

structure Question where
  frame : FamilyNames.Frame
  vrddha : Bool := false
  usage : Corpus := {}
  /-- Unstrengthened allomorph before āyani for additional usage. -/
  plain : String := ""
  prior : List (String × String) := []
  proposed : Nat × String × String

def traditional : Corpus :=
  ⟨"",[⟨"glucuka",.offspring,"","glucuk","glucukāyani"⟩,
       ⟨"ahicumbaka",.offspring,"","ahicumbak","ahicumbakāyani"⟩,
       ⟨"mlucuka",.offspring,"","mlucuk","mlucukāyani"⟩]⟩

def evidence (q : Question) :=
  let k := q.frame.stem
  assess (["dakṣa","plakṣa"].contains k)
    (seen traditional k .offspring "āyani" || check q.usage k .offspring q.plain "āyani")

def Supported (q : Question) :=
  let k := q.frame.stem
  k ≠ "dakṣa" ∧ k ≠ "plakṣa" ∧
    (k = "glucuka" ∨ k = "ahicumbaka" ∨ k = "mlucuka" ∨
      Evidence q.usage k .offspring q.plain "āyani")

theorem support (q : Question) : evidence q = .positive ↔ Supported q := by
  have t (k : String) : seen traditional k .offspring "āyani" ↔
      k = "glucuka" ∨ k = "ahicumbaka" ∨ k = "mlucuka" := by
    simp [seen,traditional,List.any_cons,eq_comm (b := k)] <;> decide
  simp [evidence,positive_iff,Supported,t,check_iff,not_or,and_assoc,or_assoc]

def choices (q : Question) :=
  let f := q.frame
  if FamilyNames.related f && !q.vrddha && evidence q == .positive then
    (f.source,f.stem,"phin") :: q.prior.map (fun a => (f.source,a))
  else []

def apply (q : Question) := (choices q).contains q.proposed

def Law (q : Question) :=
  FamilyNames.Descent q.frame ∧ q.vrddha = false ∧ Supported q ∧
    q.proposed.1 = q.frame.source ∧
    (q.proposed.2 = (q.frame.stem,"phin") ∨ q.proposed.2 ∈ q.prior)

private def son (s : String) : Question :=
  {frame := {stem := s}, prior := [(s,"iñ")], proposed := (1,s,"phin")}

-- coverage: 4.1.160 | exactPhin | Add phin to the independently licensed alternatives on supported non-vṛddha genitive descent bases, barring dakṣa and plakṣa.
-- reading: 4.1.160 | exactPhin | Kāśikā and Nyāsa on optionality and respect for eastern teachers, with the additional mlucuka example under 4.3.99 | Descent frame, technical vṛddha status, prior ordinary choices and independent usage with aligned stems in the open domain | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.160.htm
theorem exactPhin : RuleExact "4.1.160" apply Law := by
  refine ⟨?_,⟨son "glucuka",by decide⟩,⟨son "dakṣa",by decide⟩⟩
  rintro ⟨f,v,c,w,p,i,k,m⟩
  simp [apply,choices,List.mem_ite_nil_right,Law,FamilyNames.related_iff,
    support,eq_comm (a := f.source),and_assoc,← and_or_left]
  intro _ _ _
  rw [and_comm (a := (k,m) ∈ p),← and_or_left]

example : choices (son "glucuka") =
    [(1,"glucuka","phin"),(1,"glucuka","iñ")] := by decide
example : apply {son "glucuka" with proposed := (1,"glucuka","phiñ")} = false ∧
    apply {son "rājadanta" with vrddha := true} = false ∧
    apply {son "glucuka" with vrddha := true} = false ∧
    apply {son "mlucuka" with frame := {stem := "mlucuka",sense := .possession}} = false :=
  by decide

theorem excluded (c : Corpus) :
    evidence {son "dakṣa" with usage := c} = .exception ∧
    evidence {son "plakṣa" with usage := c} = .exception := ⟨rfl,rfl⟩

/-- The ordinary tikādi example of 4.1.154 has phiñ.
Its graded syllable prevents accidental reuse as a phin witness. -/
example :
    let x := {son "tika" with
              plain := "tik",
              usage := ⟨"family names",[⟨"tika",.offspring,"family names","taik","taikāyani"⟩]⟩}
    evidence x = .unknown ∧ apply x = false := by decide

theorem openEvidence (x : Question)
    (a : x.frame.stem ∉ ["glucuka","ahicumbaka","mlucuka","dakṣa","plakṣa"]) :
    evidence x = .positive ↔ Evidence x.usage x.frame.stem .offspring x.plain "āyani" := by
  simp [not_or] at a
  simp [support,Supported,a]

end Eastern

/-! ## Vuñ under bhakti

The Bālamanoramā does not limit gotra here to the technical
grandchild-and-later sense. We take a patronymic formation on
the source, of any descent grade. The alternative is an established
kṣatriya designation. Nyāsa specifically contrasts vidvān used of a
kṣatriya by apposition. RegionalSense supplies the related nominative
object of preference/service with the genitive possessor under 4.3.95.

This is the local proposal before 4.3.100, not a resolution of the
later transfer from the country. Preserve the special vun of 4.3.98
for Arjuna and the particular deity Vāsudeva. Kāśikā there already
presupposes vuñ for the other name reading of Vāsudeva. The two
derivatives can coincide in sound. A divine-name example cannot
license the human reading or conversely. At 99 Kāśikā explicitly
withholds vuñ on pāṇina and paurava. Their cha and other independent
alternatives lie outside this proposal. The additional mlucukāyani
example follows the Nyāsa. Normalized citations use aka at the
secondary boundary, e.g. nākul-aka after loss of the base vowel.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.98.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/03/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.99.htm
-/

namespace Loyalty
open RegionalSense

inductive Designation where
  | kshatriyaName | incidentalKshatriya | other
  deriving DecidableEq

structure Question where
  site : Site
  patronymic : Option FamilyNames.Layer := none
  title : Designation := .other
  /-- The independently predicted strong allomorph before aka. -/
  strong : String := ""
  usage : Corpus := {}
  proposed : Action

def citations : Corpus :=
  ⟨"",[⟨"glucukāyani",.familyDevotion,"","glaucukāyan","glaucukāyanaka"⟩,
       ⟨"mlucukāyani",.familyDevotion,"","mlaucukāyan","mlaucukāyanaka"⟩,
       ⟨"aupagava",.familyDevotion,"","aupagav","aupagavaka"⟩,
       ⟨"kāpaṭava",.familyDevotion,"","kāpaṭav","kāpaṭavaka"⟩,
       ⟨"vāsudeva",.familyDevotion,"","vāsudev","vāsudevaka"⟩,
       ⟨"vāsudeva",.warriorDevotion,"","vāsudev","vāsudevaka"⟩,
       ⟨"nakula",.warriorDevotion,"","nākul","nākulaka"⟩,
       ⟨"sahadeva",.warriorDevotion,"","sāhadev","sāhadevaka"⟩,
       ⟨"sāmba",.warriorDevotion,"","sāmb","sāmbaka"⟩]⟩

def trace (x : Question) (u : Use) :=
  seen citations x.site.stem u "aka" ||
    check x.usage x.site.stem u x.strong "aka"

def evidence (x : Question) :=
  assess (["pāṇina","paurava"].contains x.site.stem)
    ((x.patronymic.isSome && trace x .familyDevotion) ||
     (x.title == .kshatriyaName && trace x .warriorDevotion))

def AsFamily (x : Question) :=
  let s := x.site.stem
  s = "glucukāyani" ∨ s = "mlucukāyani" ∨ s = "aupagava" ∨ s = "kāpaṭava" ∨
    s = "vāsudeva" ∨ Evidence x.usage s .familyDevotion x.strong "aka"

def AsWarrior (x : Question) :=
  let s := x.site.stem
  s = "vāsudeva" ∨ s = "nakula" ∨ s = "sahadeva" ∨ s = "sāmba" ∨
    Evidence x.usage s .warriorDevotion x.strong "aka"

theorem family_iff (x : Question) : trace x .familyDevotion ↔ AsFamily x := by
  simp [trace,check_iff,seen,citations,AsFamily,eq_comm (b := x.site.stem),or_assoc]

theorem warrior_iff (x : Question) : trace x .warriorDevotion ↔ AsWarrior x := by
  simp [trace,check_iff,seen,citations,AsWarrior,eq_comm (b := x.site.stem),or_assoc]

def Law (x : Question) :=
  Devotion x.site ∧ x.site.kind = .person ∧ x.site.stem ≠ "arjuna" ∧
    x.site.stem ≠ "pāṇina" ∧ x.site.stem ≠ "paurava" ∧
    (((∃ layer, x.patronymic = some layer) ∧ AsFamily x) ∨
      x.title = .kshatriyaName ∧ AsWarrior x) ∧
    x.proposed = .attach x.site.source x.site.stem .«vuñ»

def proposal (x : Question) :=
  let s := x.site
  let menu := if s.kind == .person && s.stem != "arjuna" && evidence x == .positive
    then [attach s .«vuñ»] else []
  devotion s && menu.contains x.proposed

private def prince (s : String) : Question :=
  let f := preferred s .person
  {site := f,title := .kshatriyaName,proposed := attach f .«vuñ»}

private def family (s : String) : Question :=
  {prince s with patronymic := some ⟨.general,.other "phin"⟩,title := .other}

-- coverage: 4.3.99 | exactVunj | Select vuñ on supported patronymics and conventional warrior designations in bhakti, with the pāṇina and paurava exceptions.
-- reading: 4.3.99 | exactVunj | Kāśikā with Nyāsa and Bālamanoramā on established kṣatriya names and nontechnical gotra before 4.3.100 | Devotion and dependency analysis, source patronymic or name use and additional aligned citations with the independently graded host | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.3.99.htm
theorem exactVunj : RuleExact "4.3.99" proposal Law := by
  refine ⟨?_,⟨prince "nakula",by decide⟩,⟨prince "paurava",by decide⟩⟩
  intro x
  simp [proposal,Law,evidence,positive_iff,List.mem_ite_nil_right,
    exactDevotion.iff_spec,family_iff,warrior_iff,Option.isSome_iff_exists,
    not_or,attach,and_assoc]

example : proposal (family "glucukāyani") ∧
    proposal (family "mlucukāyani") ∧
    proposal {prince "nakula" with title := .incidentalKshatriya} = false ∧
    proposal {prince "nakula" with site := {preferred "nakula" .person with owner := .loc}} = false :=
  by decide

example : proposal (prince "vāsudeva") ∧
    proposal {prince "vāsudeva" with site := preferred "vāsudeva" .deity} = false ∧
    personal (attempt (preferred "vāsudeva" .deity) .vun) ∧
    proposal {prince "sāmba" with proposed := .attach 1 "sāmba" .vun} = false := by decide

theorem blocked (x : Question) (p : x.site.stem = "pāṇina" ∨ x.site.stem = "paurava") :
    proposal x = false ∧ evidence x = .exception := by
  have no : evidence x = .exception := by
    rcases p with a|a <;> simp [evidence,assess,a]
  simp [proposal,no]

/-- The special rule for Arjuna is maintained even when
supplementary evidence is supplied. Compare Nyāsa on 4.3.98. -/
theorem arjuna (x : Question) (a : x.site.stem = "arjuna") :
    proposal x = false := by simp [proposal,a]

/-- Use the stem actually cited in the descent record as the
nominative object of service, not the original name of the ancestor. -/
example : let c := Eastern.traditional.examples[0]
          let p : Eastern.Question := {frame := {stem := c.base}, proposed := (1,c.base,"phin")}
          Eastern.apply p ∧ proposal (family c.word) ∧
            proposal (family c.base) = false := by decide

end Loyalty

/-! ## The Vedic extension of vini

Follow the Sūtrārtha-vistāra at https://akshara.ru/sutraani/5/2/122
on the additional work of this sūtra. The Kāśikā examples agne
tejasvin and sūryo varcasvān already have the competing vini and
matup options of 5.2.121. A token with varcasvat cannot support
vini at that passage. Equally, it supplies no ban on varcasvin in
other passages. Here we ask specifically for the *extra* Vedic vini
operation beyond 121. Its absence leaves all earlier options alone.
The support of 5.2.94 is checked by Possession on both the genitive
and locative readings.

Take the seven forms of the first two vārttikas as positive lexical
evidence. Use the Puṣpā reading with dīrghatva **ca**. The Nyāsa
distinguishes the three stems which already end in ā. On marman
the final n is lost before lengthening. Also include the Kāśikā's
Vedic citation of āmayāvin, Taittirīya Saṃhitā 3.2.3.3. The extension
of that formation to common speech and the other vārttikas with
affixes other than vini are separate, as in the Sūtrārtha account.
The last sentence of the Kāśikā more broadly attributes all these
supplements to the word bahulam. No such broader exegesis is assumed.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/02/
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.122.htm
-/

namespace Vedic
open Batch.B106 (Register)
open Batch.B108 (Route)
open Possession (Support Appropriate)

structure Question where
  stem : String
  support : Support := Possession.owner
  style : Register := .vedic
  usage : Corpus := {}
  /-- Independent base phonology before vin in additional evidence. -/
  host : String := ""
  result : Route × String

def earlier (s : String) :=
  (Batch.B108.ordinaryVini s).contains .vini

def Prior (s : String) :=
  List.IsSuffix "as".toList s.toList ∨ s = "māyā" ∨ s = "medhā" ∨ s = "sraj"

theorem earlier_iff (s : String) : earlier s ↔ Prior s := by
  have h : Batch.B108.ends s "as" = true ↔ List.IsSuffix "as".toList s.toList := by
    apply (show ∀ t, Batch.B108.ends s t = true ↔ List.IsSuffix t.toList s.toList from
      fun t => by simp [Batch.B108.ends])
  simp [earlier,Batch.B108.vini_domain,h,Prior]

def longBases := ["aṣṭrā","mekhalā","rujā"]
def shortBases := ["dvaya","ubhaya","hṛdaya","āmaya"]

def bases (x : Question) : List String :=
  let s := x.stem
  if longBases.contains s then [s]
  else if shortBases.contains s then [s.dropRight 1 ++ "ā"]
  else if s == "marman" then [s.dropRight 2 ++ "ā"]
  else if check x.usage s .vedicPossession x.host "vin" then [x.host]
  else []

def BuiltIn (s b : String) :=
  (s = "aṣṭrā" ∧ b = "aṣṭrā") ∨ (s = "mekhalā" ∧ b = "mekhalā") ∨
  (s = "rujā" ∧ b = "rujā") ∨ (s = "dvaya" ∧ b = "dvayā") ∨
  (s = "ubhaya" ∧ b = "ubhayā") ∨ (s = "hṛdaya" ∧ b = "hṛdayā") ∨
  (s = "āmaya" ∧ b = "āmayā") ∨ (s = "marman" ∧ b = "marmā")

def Source (x : Question) (b : String) :=
  BuiltIn x.stem b ∨ ((∀ y, ¬ BuiltIn x.stem y) ∧ b = x.host ∧
    Evidence x.usage x.stem .vedicPossession b "vin")

theorem bases_iff (x : Question) (b : String) :
    b ∈ bases x ↔ Source x b := by
  by_cases l : x.stem ∈ longBases
  · simp [longBases] at l
    rcases l with h|h|h <;>
      simp [bases,Source,BuiltIn,longBases,h]
  by_cases k : x.stem ∈ shortBases
  · simp [shortBases] at k
    rcases k with h|h|h|h <;>
      simp [bases,Source,BuiltIn,longBases,shortBases,h] <;> rfl
  by_cases m : x.stem = "marman"
  · simp [bases,Source,BuiltIn,longBases,shortBases,m] <;> rfl
  have no (v : String) : ¬BuiltIn x.stem v := by
    simp [longBases,shortBases,not_or] at l k
    simp [BuiltIn,l,k,m]
  simp [bases,Source,no,l,k,m,check_iff,List.mem_ite_nil_right]
  by_cases h : b = x.host <;> simp [h]

def extend (x : Question) :=
  if x.style == .vedic && Possession.supported x.support && !earlier x.stem then
    (bases x).map (fun b => (Route.vini,b ++ "vin"))
  else []

def vini (x : Question) := (extend x).contains x.result

def Law (x : Question) :=
  x.style = .vedic ∧ Appropriate x.support ∧ ¬Prior x.stem ∧
    ∃ b, Source x b ∧ x.result = (.vini,b ++ "vin")

private def form (s w : String) : Question := {stem := s,result := (.vini,w)}

-- coverage: 5.2.122 | exactVini | Authorize additional attested Vedic vini for a supported possessive beyond 5.2.121, with length and n-loss in the listed sources.
-- reading: 5.2.122 | exactVini | Sūtrārtha-vistāra on the Vedic extension including the two length vārttikas with Puṣpā and the Vedic āmaya example, separate from additional common speech and other suffix supplements | Register, nominal stem, 5.2.94 possessive analysis, aligned Vedic citations and independent host phonology for further examples | https://akshara.ru/sutraani/5/2/122
theorem exactVini : RuleExact "5.2.122" vini Law := by
  refine ⟨?_,⟨form "marman" "marmāvin",by decide⟩,⟨form "marman" "marmanvin",by decide⟩⟩
  intro x
  simp [vini,extend,Law,List.mem_ite_nil_right,Possession.supported_iff,
    bases_iff,← earlier_iff,eq_comm (b := x.result),and_assoc]

theorem retained (x : Question) (previous : List (Route × String)) :
    x.result ∈ previous ++ extend x ↔ x.result ∈ previous ∨ Law x := by
  simp [← exactVini.iff_spec,vini]

example : vini (form "rujā" "rujāvin") ∧ vini (form "dvaya" "dvayāvin") ∧
    vini (form "hṛdaya" "hṛdayavin") = false ∧
    vini {form "ubhaya" "ubhayāvin" with support := Possession.place} ∧
    vini {form "marman" "marmāvin" with style := .common} = false ∧
    vini {form "mekhalā" "mekhalāvin" with support := ⟨.nom,.gen,0,.constant⟩} = false :=
  by decide

example : earlier "tejas" ∧ earlier "varcas" ∧
    extend (form "tejas" "tejasvin") = [] ∧ extend (form "varcas" "varcasvin") = [] :=
  by decide

private def fire : Corpus :=
  ⟨"agne",[⟨"tejas",.vedicPossession,"agne","tejas","tejasvin"⟩,
           ⟨"varcas",.vedicPossession,"sūrya","varcas","varcasvat"⟩]⟩

/-- Occurrence, context, and the distinct question of whether 122
supplies a new suffix are three different tests. -/
example : check fire "tejas" .vedicPossession "tejas" "vin" ∧
    check {fire with context := "sūrya"} "tejas" .vedicPossession "tejas" "vin" = false ∧
    check {fire with context := "sūrya"} "varcas" .vedicPossession "varcas" "vin" = false ∧
    check fire "tejas" .ordinaryPossession "tejas" "vin" = false ∧
    vini {form "tejas" "tejasvin" with usage := fire, host := "tejas"} = false := by decide

theorem additional (x : Question) (h : ∀ y, ¬ BuiltIn x.stem y) :
    vini x ↔ x.style = .vedic ∧ Appropriate x.support ∧ ¬Prior x.stem ∧
      Evidence x.usage x.stem .vedicPossession x.host "vin" ∧
      x.result = (.vini,x.host ++ "vin") := by
  simp [exactVini.iff_spec,Law,Source,h,and_assoc]

end Vedic

end Panini.Certified.RegionalUsage
