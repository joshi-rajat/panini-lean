import Panini.Certified.ActionRelations

/-!
# Lexical distribution of verbal nouns in Aṣṭādhyāyī 3.3

These questions concern one local licence. A proposal includes the
actual verbal stem, the accompanying words, and the affix with its
markers. Later changes including gender suffixes, accent and case
endings are independent. The ordinary headings up to 112 are those
of ActionRelations. Inputs distinguish a verbal root from a derivative
of it and homonymous roots from one another.

For open distributions we test analyses of transmitted readings.
A collection can be enlarged without changing the procedure.
Insufficient evidence is distinct from a prohibition. Completeness
as a report of a tradition requires its full relevant citations.

Each row is a normalized quotation of the nominal form with an
independently interpreted paraphrase. For example in *snānīyaṃ cūrṇam*
the referent of the nominal is the powder and the paraphrase has the
powder, not the bather, as the means. Indices are local to a citation.
Role links are between the root's event and entities in that context,
including the event itself for an action noun. Illnesses, when relevant,
are identified independently. Co-occurrence with an illness need not
make the head of a particular expression the illness.

Spelling is in unaccented IAST, normalized at the interface between
the exposed radical and the kṛt exponent. The expected radical contains
the accompanying members and the phonology of the host in the analysis
being tested. Its form comes from independent rules, before joining to
the exponent. Quotations have internal junction at that boundary,
any secondary suffixes, feminine operations and inflection undone.
For instance sudohanām provides sudohana, and pravāhikā provides
pravāhaka after undoing feminine ā formation and the change of a
to i. The replacements of yu and vu by ana and aka are those of
[7.1.1](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm).
We compare the whole word at that stage. The observations do not
supply grammatical affix names. Two derivations agreeing in form,
sense and context can both be compatible with an observation. No
claim of unique recovery from bare spelling is made.
-/

namespace Panini.Certified.NominalUsage
open ActionRelations

/-- The key identifies the reading of a lexical item, including
the textual locus or tradition when this matters. The intended role
is checked separately against the participants of the paraphrase. -/
structure Key where
  lexeme : String
  history : List String
  context : Context
  gender : Gender
  transitive : Bool
  conventional : Bool
  vedic : Bool
  interpretation : String
  deriving DecidableEq

inductive Force where
  | lightEffort | difficult | slightDegree | other
  deriving DecidableEq

structure Citation where
  key : Key
  word : String
  head : Nat
  links : List (Sense × Nat)
  illnesses : List Nat := []
  adverbReading : Force := .other

structure Evidence where
  interpretation : String
  radical : String
  readings : List Citation

structure Request where
  proposal : Query
  source : Evidence

def keyFor (x : Input) (e : Evidence) : Key :=
  ⟨x.key,x.history,x.left,x.gender,x.transitive,x.name,has x .vedic,e.interpretation⟩

def attested (e : Evidence) (x : Input) (piece : String) (illness : Bool := false) :=
  let k := keyFor x e
  let form := e.radical ++ piece
  e.readings.any fun c =>
    c.key == k && c.word == form && c.links.contains (x.sense,c.head) &&
      (!illness || c.illnesses.contains c.head)

/-- Independently look for one participant that is both identified
by the word and in the requested relation to the event. -/
def Cited (e : Evidence) (x : Input) (piece : String) (illness : Bool := false) :=
  ∃ c ∈ e.readings, c.key = keyFor x e ∧
    c.word.toList = e.radical.toList ++ piece.toList ∧
    ∃ i, c.head = i ∧ (x.sense,i) ∈ c.links ∧
      (illness = true → i ∈ c.illnesses)

theorem attested_iff (e : Evidence) (x : Input) (p : String) (b : Bool) :
    attested e x p b = true ↔ Cited e x p b := by
  have word (w : String) : w.data = e.radical.data ++ p.data ↔
      w = e.radical ++ p := by
    constructor
    · intro hw
      exact congrArg String.mk hw
    · rintro rfl
      rfl
  cases b <;> simp [attested,Cited,List.any_eq_true,word,and_assoc]

def issue (test : Evidence → Input → Bool) (a : Suffix) (r : Request) :=
  applyOne (test r.source) a .ordinary r.proposal

theorem issue_iff (test : Evidence → Input → Bool) (a : Suffix) (r : Request) :
    issue test a r = true ↔
      test r.source r.proposal.x = true ∧ Gives r.proposal a :=
  one _ _ _ _

private def ask (x : Input) (a : Suffix) : Query :=
  ⟨x,x.left,x.sounds,add a⟩

/-! ## 3.3.108

The disease must be named by the derivative itself. This is the
Kāśikā's disease prescription, with the Padamañjarī on the force
of ākhyā and the contrast of bubhukṣā with bhasmaka. A citation
of śiro'rti shows an i-stem and supplies no aka. The contribution
tested is the ṇvul exception to ktin and its alternatives. We do
not make the separate vārttikas about naming an activity, quoting
a root, or mentioning a sound into disease names.

[Pravacanam on 108](https://jainqq.org/pagetext/Paniniya_Ashtadhyayi_Pravachanam_Part_02/003297/393)
states the action and nonagent headings explicitly. We take
pravāhikā as the disease named for the repeated discharge, an
action reading, and distinguish the person suffering from it.

[Padamañjarī, 3.3.108](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः)
-/

def disease (e : Evidence) (x : Input) :=
  feminine x && x.name && attested e x "aka" true

def Illness (r : Request) :=
  let q := r.proposal
  Feminine q.x ∧ q.x.name = true ∧ Cited r.source q.x "aka" true ∧ Gives q .nvul

private def flux : Input :=
  {key := "vah", sounds := "vah", left.chain := [.pra], gender := .fem,
   name := true, sense := .action, transitive := true}

private def fluxRow : Citation :=
  {key := ⟨"vah",[],{chain := [.pra]},.fem,true,true,false,"grahaṇī"⟩,
   word := "pravāhaka", head := 2, links := [(.agent,1),(.action,2)], illnesses := [2]}

private def diseaseExample : Request :=
  ⟨ask flux .nvul,⟨"grahaṇī","pravāh",[fluxRow]⟩⟩

private def indirect : Request :=
  ⟨ask flux .nvul,⟨"grahaṇī","pravāh",[{fluxRow with illnesses := [1]}]⟩⟩

-- coverage: 3.3.108 | exactDisease | Attach ṇvul in a feminine disease name when matching usage identifies the referent itself as the illness.
-- reading: 3.3.108 | exactDisease | Kāśikā and Padamañjarī on the disease prescription with bahulam. Independent metalinguistic supplements are separate. | Feminine action or nonagent nominal analysis, conventional use, lexical context, radical, normalized citations with referents and illness indices, and proposed attachment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.108.htm
theorem exactDisease : RuleExact "3.3.108" (issue disease .nvul) Illness := by
  refine ⟨?_,⟨diseaseExample,by decide⟩,⟨indirect,by decide⟩⟩
  intro r
  simp [issue_iff,disease,Illness,fem_iff,attested_iff,and_assoc]

private def aching : Request :=
  let left : Context := {companion := .noun "śiras" .other}
  let x : Input :=
    {key := "ard",sounds := "ard",left,gender := .fem,name := true}
  let c : Citation :=
    {key := ⟨"ard",[],left,.fem,false,true,false,"headache"⟩,
     word := "śiro'rti",head := 1,links := [(.action,1)],illnesses := [1]}
  ⟨ask x .nvul,⟨"headache","śiro'rd",[c]⟩⟩

theorem diseaseChecks :
    issue disease .nvul aching = false ∧
    issue disease .nvul {diseaseExample with proposal := ask flux .ktin} = false ∧
    issue disease .nvul {diseaseExample with source.readings := []} = false ∧
    issue disease .nvul {diseaseExample with proposal.x.name := false} = false := by
  decide

/-! ## 3.3.118

Use the Nyāsa on this sūtra: the combination must convey a name
and prāyeṇa indicates that gha does not occupy the entire domain.
A positive analysis therefore asks for the matching attested a-stem.
This is the contribution of 118 itself before the separate special
lists and ghañ rules. Whether prāyeṇa can relax naming when carried
on into another prescription, e.g. 120, is a different question.
-/

def masculine (e : Evidence) (x : Input) :=
  x.gender == .masc && x.name && instrumentOrLocusTest x && attested e x "a"

def MasculineReading (r : Request) :=
  let q := r.proposal
  q.x.gender = .masc ∧ q.x.name = true ∧
    (q.x.sense = .means ∨ q.x.sense = .locus) ∧
    Cited r.source q.x "a" ∧ Gives q .gha

private def mine : Input :=
  {key := "kṛ",sounds := "kṛ",left.chain := [.aa],gender := .masc,
   sense := .locus,name := true,transitive := true}

private def mineRow : Citation :=
  {key := ⟨"kṛ",[],{chain := [.aa]},.masc,true,true,false,"place of origin"⟩,
   word := "ākara",head := 4,links := [(.agent,3),(.locus,4),(.object,5)]}

private def origin : Request :=
  ⟨ask mine .gha,⟨"place of origin","ākar",[mineRow]⟩⟩

-- coverage: 3.3.118 | exactMasculine | Attach gha in a usage-supported masculine instrument or locus name with the proper radical and exposed a.
-- reading: 3.3.118 | exactMasculine | Nyāsa on the designation conveyed by the whole combination and incomplete distribution of gha before the specific rules that follow. | Lexical and morphological analysis, gender, naming, role, predicted radical, normalized citations of the same construction with role links and proposed attachment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.118.htm
theorem exactMasculine : RuleExact "3.3.118" (issue masculine .gha) MasculineReading := by
  refine ⟨?_,⟨origin,by decide⟩,⟨{origin with proposal := ask mine .ghan},by decide⟩⟩
  intro r
  simp [issue_iff,masculine,MasculineReading,instrumentOrLocusTest,attested_iff,and_assoc]

theorem masculineChecks :
    issue masculine .gha {origin with proposal.x.sense := .means} = false ∧
    issue masculine .gha {origin with source.radical := "ākār"} = false ∧
    issue masculine .gha {origin with source.readings := []} = false ∧
    issue masculine .gha {origin with proposal.x.name := false} = false := by
  decide

private def lip : Request :=
  let context : Context := {companion := .noun "danta" .object}
  let x : Input :=
    {key := "chad X",sounds := "chādi",left := context,history := ["ṇic"],
     sense := .means,name := true,transitive := true}
  let c : Citation :=
    {key := ⟨"chad X",["ṇic"],context,.masc,true,true,false,"lip"⟩,
     word := "dantacchada",head := 2,links := [(.object,1),(.means,2)]}
  ⟨ask x .gha,⟨"lip","dantacchad",[c]⟩⟩

/-- The short vowel of 6.4.96 is part of the predicted form in the
comparison. The output here still attaches marked gha to chādi. -/
theorem toothCover :
    issue masculine .gha lip = true ∧
    issue masculine .gha {lip with source.radical := "dantacchād"} = false ∧
    issue masculine .gha {lip with proposal.x.sense := .object} = false := by
  decide

/-! ## 3.3.130

The Padamañjarī glosses "others" as verbs outside the motion class.
This is the extension of the yuc proposal in 129, with the same
construction and the same contrast between easy and difficult.
For Vedic occurrences we check the transmitted word. The use of api
in the Nyāsa also covers the five explicitly enumerated lexical
entries of ordinary usage. Those are an independent positive list.
The keys in order denote instructing, fighting, seeing, boldness
and forbearance. Other entries with similar spellings have other
lexical keys. The assignment of the action to an intransitive, the
object to a transitive, follows 3.4.70 as in ActionRelations.

The Kāśikā's two Vedic examples qualify the cow, the object of
milking or acquiring. For vid in the sense of acquiring, compare
[Pravacanam](https://jainqq.org/explore/003297/414).
[Padamañjarī 3.3.130](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः)
-/

def exceptions := ["śās","yudh","dṛś","dhṛṣ","mṛṣ"]

def readingOfAdverb (x : Input) : Force :=
  if x.left.adverb == .dur then .difficult else .lightEffort

/-- The lexical construction includes the force of the adverb.
Īṣat as a mere degree word cannot corroborate an ease reading. -/
def sameForce (e : Evidence) (x : Input) :=
  {e with readings := e.readings.filter fun c => c.adverbReading == readingOfAdverb x}

def SupportsManner (x : Input) (c : Citation) :=
  (x.left.adverb = .dur ∧ c.adverbReading = .difficult) ∨
  ((x.left.adverb = .su ∨ x.left.adverb = .isat) ∧ c.adverbReading = .lightEffort)

def VedicWord (e : Evidence) (x : Input) :=
  ∃ c ∈ e.readings, SupportsManner x c ∧ c.key = keyFor x e ∧
   c.word.toList = e.radical.toList ++ "ana".toList ∧ (x.sense,c.head) ∈ c.links

theorem corroborated (e : Evidence) (x : Input) (d : Direct x) :
    attested (sameForce e x) x "ana" = true ↔ VedicWord e x := by
  rw [attested_iff]
  rcases d.2.1 with ⟨h,_⟩|⟨h|h,_⟩ <;>
    simp [Cited,sameForce,VedicWord,SupportsManner,readingOfAdverb,h,keyFor,and_assoc]

def extension (e : Evidence) (x : Input) :=
  direct x && !has x .motion &&
    (if has x .vedic then attested (sameForce e x) x "ana" else exceptions.contains x.key)

def Five (k : String) :=
  k = "śās" ∨ k = "yudh" ∨ k = "dṛś" ∨ k = "dhṛṣ" ∨ k = "mṛṣ"

def ExtensionReading (r : Request) :=
  let x := r.proposal.x
  Direct x ∧ .motion ∉ x.facts ∧
    ((.vedic ∈ x.facts ∧ VedicWord r.source x) ∨
     (.vedic ∉ x.facts ∧ Five x.key)) ∧ Gives r.proposal .yuc

private def cow (k evidenceHost word : String) : Request :=
  let x : Input :=
    {key := k,sounds := if k = "vid VII" then "vid" else k,left.adverb := .su,
     sense := .object,gender := .fem,transitive := true,facts := [.vedic,.ease]}
  let c : Citation :=
    {key := ⟨k,[],{adverb := .su},.fem,true,false,true,"gām"⟩,
     word,head := 3,links := [(.agent,1),(.object,3)],adverbReading := .lightEffort}
  ⟨ask x .yuc,⟨"gām",evidenceHost,[c]⟩⟩

private def milking := cow "duh" "sudoh" "sudohana"
private def gaining := cow "vid VII" "suved" "suvedana"

-- coverage: 3.3.130 | exactExtension | License attested Vedic yuc on non-motion roots and the five ordinary lexical extensions in the ease and difficulty construction.
-- reading: 3.3.130 | exactExtension | Kāśikā and Padamañjarī on non-motion and Nyāsa on api extending to the five bhāṣā roots. Vedic evidence is specific to the construction. | Actual dhātu and context, transitivity, meaning, register, projected host, source citations with roles and proposed attachment. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.130.htm
theorem exactExtension : RuleExact "3.3.130" (issue extension .yuc) ExtensionReading := by
  refine ⟨?_,⟨milking,by decide⟩,⟨{milking with source.readings := []},by decide⟩⟩
  intro r
  by_cases d : Direct r.proposal.x
  · by_cases h : Fact.vedic ∈ r.proposal.x.facts <;>
      simp [issue_iff,extension,ExtensionReading,direct_iff,has,h,d,
        corroborated _ _ d,exceptions,Five,and_assoc]
  simp [issue_iff,extension,ExtensionReading,direct_iff,d]

private def difficult (k : String) : Request :=
  let x : Input :=
    {key := k,sounds := k,left.adverb := .dur,sense := .object,
     transitive := true,facts := [.difficulty]}
  ⟨ask x .yuc,⟨"","",[]⟩⟩

theorem yucChecks :
    issue extension .yuc gaining = true ∧
    issue extension .yuc {milking with source.readings := gaining.source.readings} = false ∧
    issue extension .yuc {milking with source.readings := milking.source.readings.map (fun c => {c with adverbReading := .slightDegree})} = false ∧
    issue extension .yuc {milking with proposal.x.facts := [.vedic,.motion,.ease]} = false ∧
    issue extension .yuc {milking with proposal.x.facts := [.vedic,.difficulty]} = false ∧
    issue extension .yuc {milking with proposal.x.facts := [.ease]} = false ∧
    issue extension .yuc (difficult "dṛś") = true ∧
    issue extension .yuc (difficult "duh") = false := by
  decide

/-! ## 3.3.113

This rule concerns **what a kṛt formation can denote**. The earlier
restriction to action or a nonagent name has ended. The Kāśikā
includes other kṛts through bahulam, e.g. agentive ṇvul used of
an object. The Nyāsa distinguishes ordinary assignments from less
frequent ones and makes praskandana and prapatana sources. We follow
that reading in the examples below.

The affix must already be morphologically available on this base,
abstracting from the new role. We preserve its other conditions.
A regular sense has its own rule and obtains no *additional* licence
here. For ordinary kṛtya see 3.4.70. Lyuṭ ordinarily expresses
action (115), means or locus (117). We compare semantic categories,
leaving the gender conditions on ordinary derivation to their own
rules. Agentive ṇvul is that of 3.1.133 and 3.4.67. Further kṛts
carry their own primary denotation(s) and exposed segment. Additional
readings already established by other rules are included in the
prior analysis. None of these inputs supplies the new assignment.

The proposed output is the preserved formation with a positive new
assignment. All arguments in the paraphrase remain distinct. An
instrumental complement accompanying a verb need not be what the
verbal noun denotes.
-/

inductive Krtya where
  | tavya | tavyat | aniyar | yat | kyap | nyat
  deriving DecidableEq

inductive Designation where
  | krtya (k : Krtya)
  | lyut
  | nvul
  | further (id : Nat)
  deriving DecidableEq

inductive Prior where
  | krtya (k : Krtya)
  | lyut
  | nvul
  | further (id : Nat) (exponent : String) (primary : Sense) (also : List Sense)

def Prior.affix : Prior → Designation
  | .krtya k => .krtya k
  | .lyut => .lyut
  | .nvul => .nvul
  | .further i _ _ _ => .further i

def Prior.exponent : Prior → String
  | .krtya .aniyar => "anīya"
  | .krtya .tavya | .krtya .tavyat => "tavya"
  | .krtya _ => "ya"
  | .lyut => "ana"
  | .nvul => "aka"
  | .further _ p _ _ => p

def primary (x : Input) : Prior → List Sense
  | .krtya _ => [if x.transitive then .object else .action]
  | .lyut => [.action,.means,.locus]
  | .nvul => [.agent]
  | .further _ _ first rest => first :: rest

def OrdinarySense (x : Input) : Prior → Prop
  | .krtya _ => KhalSense x
  | .lyut => x.sense = .means ∨ x.sense = .locus ∨ x.sense = .action
  | .nvul => x.sense = .agent
  | .further _ _ first rest => x.sense = first ∨ x.sense ∈ rest

theorem primary_iff (x : Input) (p : Prior) :
    x.sense ∈ primary x p ↔ OrdinarySense x p := by
  cases p with
  | krtya k => cases h : x.transitive <;> simp [primary,OrdinarySense,KhalSense,h]
  | _ => simp [primary,OrdinarySense,or_comm,or_assoc,or_left_comm]

structure Assignment where
  context : Context
  host : String
  suffix : Designation
  denotes : Sense
  deriving DecidableEq

structure Interpretation where
  analysis : Input
  rule : Prior
  additional : List Sense
  source : Evidence
  proposed : Assignment

def extendRole (q : Interpretation) : Option Assignment :=
  let x := q.analysis
  let old := primary x q.rule ++ q.additional
  if old.contains x.sense then none
  else if attested q.source x q.rule.exponent then
    some ⟨x.left,x.sounds,q.rule.affix,x.sense⟩
  else none

def exceptional (q : Interpretation) :=
  extendRole q == some q.proposed

def NewReading (q : Interpretation) :=
  let x := q.analysis
  ¬ OrdinarySense x q.rule ∧ x.sense ∉ q.additional ∧
    Cited q.source x q.rule.exponent ∧
    q.proposed.context = x.left ∧ q.proposed.host = x.sounds ∧
    q.proposed.suffix = q.rule.affix ∧ q.proposed.denotes = x.sense

private def commentaryExample (x : Input) (p : Prior) (radical word gloss : String)
    (roles : List (Sense × Nat)) : Interpretation :=
  let c : Citation :=
    {key := ⟨x.key,x.history,x.left,x.gender,x.transitive,x.name,false,gloss⟩,
     word,head := 1,links := roles}
  ⟨x,p,[],⟨gloss,radical,[c]⟩,⟨x.left,x.sounds,p.affix,x.sense⟩⟩

/-- The long vowel of snānīya and dānīya is resolved into the
two original vowels at the comparison boundary. -/
private def powder :=
  commentaryExample {key := "snā",sounds := "snā",gender := .neut,sense := .means}
    (.krtya .aniyar) "snā" "snāanīya" "cūrṇam" [(.agent,2),(.means,1)]

private def recipient :=
  commentaryExample {key := "dā",sounds := "dā",sense := .recipient,transitive := true}
    (.krtya .aniyar) "dā" "dāanīya" "brāhmaṇaḥ" [(.recipient,1),(.object,3)]

private def pour :=
  commentaryExample
    {key := "sic",sounds := "sic",left.chain := [.apa],transitive := true,
     gender := .neut,sense := .object}
    .lyut "apasec" "apasecana" "liquid removed" [(.object,1),(.means,4)]

private def jumpingOff :=
  commentaryExample
    {key := "skand",sounds := "skand",left.chain := [.pra],gender := .neut,sense := .source}
    .lyut "praskand" "praskandana" "point of departure" [(.agent,3),(.source,1)]

private def carried :=
  commentaryExample
    {key := "hṛ",sounds := "hṛ",left.companion := .noun "pāda" .means,
     transitive := true,sense := .object}
    .nvul "pādahār" "pādahāraka" "carried with the feet" [(.means,2),(.object,1)]

-- coverage: 3.3.113 | exactNewRole | Assign a further attested denotation to a kṛtya, lyuṭ or other kṛt formation outside its ordinary assignments.
-- reading: 3.3.113 | exactNewRole | Kāśikā and Nyāsa on bahulam extending to other kṛts, with the special contribution confined to changes in what is denoted. | Prior kṛt and base analysis, ordinary role assignments, candidate sense, independently normalized nominal citations linked to participants in their paraphrases and proposed formation. | https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.113.htm
theorem exactNewRole : RuleExact "3.3.113" exceptional NewReading := by
  refine ⟨?_,⟨powder,by decide⟩,⟨{powder with analysis.sense := .action},by decide⟩⟩
  intro q
  have e (a : Assignment) (x : Input) (k : Designation) :
      Assignment.mk x.left x.sounds k x.sense = a ↔
      a.context = x.left ∧ a.host = x.sounds ∧ a.suffix = k ∧ a.denotes = x.sense := by
    cases a
    simp [eq_comm]
  simp only [exceptional,beq_iff_eq,extendRole,NewReading]
  split
  · next h =>
    simp only [List.contains_iff_mem,List.mem_append,primary_iff] at h
    rcases h with h|h <;> simp [h]
  · next h =>
    simp only [List.contains_iff_mem,List.mem_append,primary_iff] at h
    obtain ⟨h₁,h₂⟩ := not_or.mp h
    split
    · next hw => simp [h₁,h₂,(attested_iff _ _ _ _).mp hw,e]
    · next hw => simp [h₁,h₂,mt (attested_iff _ _ _ _).mpr hw]

theorem readings :
    exceptional recipient ∧ exceptional pour ∧ exceptional jumpingOff ∧ exceptional carried ∧
    exceptional {powder with additional := [.means]} = false ∧
    exceptional {pour with source.readings := []} = false ∧
    exceptional {carried with proposed.suffix := .lyut} = false ∧
    exceptional {recipient with analysis.sense := .object,proposed.denotes := .object} = false := by
  decide

/-! ## 3.3.104

We take the **Puṣpā Kāśikā** inventory, including tārā, both lekhā and
rekhā and the item mṛjā before kṛpā. The Nyāsa and Padamañjarī explain
that the gaṇa lists nominal words. One extracts their verbal bases,
since an affix under dhātoḥ cannot be attached to those already
completed nouns. The test is for **the marked affix**, not for an
extra aṅ attached to an ā-stem. In the independent lexical analysis,
a dictionary citation gives the actual feminine headword, its meaning,
the source root and its participants. The spelling here is the full
feminine stem. No affix or derivation rule is annotated on the citation.
The process checks the association against the inventory. The ṣit
branch is wholly productive and does not need any lexical citation.

For the gaṇa, a headword's conventional interpretation is relevant,
not merely identity of a sound sequence. The explicit sense controls
include the gaṇa glosses on kārā and tārā. A falling stream includes
milk as well as water. A mountain in the gloss on guhā denotes its
cavity. Spellings for root keys distinguish vid in knowing, the two
kṣi entries, vas in dwelling, mṛj in cleaning, and curādi cud and pīḍ.
The latter keys identify the curādi formations at this step. The
compounds śraddhā and godhā have śrad and go respectively in the
independent analysis. Both use the same dhā. We implement the explicit
saṃprasāraṇa on krap at attachment. Further grading, stipulations of
the lexical list and the feminine ending can be seen in the cited
words, and are distinct from this affix operation.

* [Nyāsa on extraction and conventional senses](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.104.htm)
* [Padamañjarī on the roots underlying the group](https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/तृतीयः_पादः)
* [Gaṇapāṭha on kārā and tārā](https://jainqq.org/explore/006151/652)
* [Go and dhā in godhā](https://kosha.sanskrit.today/word/sa/गोधा)
* [AVG on the saṃprasāraṇa and ṭāp](https://avg-sanskrit.org/documents/सूत्र-सूचिः-part-iii/)
-/

structure Article where
  word : String
  bases : List String
  glosses : List String := []

/-- These entries control independently supplied dictionary citations.
An empty gloss list means that the gaṇa adds no sense control to
the particular conventional word. -/
def inventory : List Article :=
  [⟨"bhidā",["bhid"],["tearing"]⟩,⟨"chidā",["chid"],["division in two"]⟩,
   ⟨"vidā",["vid knowledge"],[]⟩,⟨"kṣipā",["kṣip"],[]⟩,
   ⟨"guhā",["guh"],["mountain cave","herb"]⟩,
   ⟨"śraddhā",["dhā"],[]⟩,⟨"medhā",["midh","medh"],[]⟩,⟨"godhā",["dhā"],[]⟩,
   ⟨"ārā",["ṛ"],["sharp tool"]⟩,⟨"hārā",["hṛ"],[]⟩,
   ⟨"kārā",["kṛ"],["confinement"]⟩,⟨"kṣiyā",["kṣi decay","kṣi dwell"],[]⟩,
   ⟨"tārā",["tṝ"],["luminary"]⟩,⟨"dhārā",["dhṛ"],["falling stream"]⟩,
   ⟨"lekhā",["likh"],[]⟩,⟨"rekhā",["likh"],[]⟩,
   ⟨"cūḍā",["cud X"],[]⟩,⟨"pīḍā",["pīḍ X"],[]⟩,
   ⟨"vapā",["vap"],[]⟩,⟨"vasā",["vas dwell"],[]⟩,
   ⟨"mṛjā",["mṛj clean"],[]⟩,⟨"kṛpā",["krap"],[]⟩]

def inBook (w k s : String) :=
  inventory.any fun a => a.word == w && a.bases.contains k &&
    (a.glosses.isEmpty || a.glosses.contains s)

def Bhida (w k s : String) :=
  (w = "bhidā" ∧ k = "bhid" ∧ s = "tearing") ∨
  (w = "chidā" ∧ k = "chid" ∧ s = "division in two") ∨
  (w = "vidā" ∧ k = "vid knowledge") ∨ (w = "kṣipā" ∧ k = "kṣip") ∨
  (w = "guhā" ∧ k = "guh" ∧ (s = "mountain cave" ∨ s = "herb")) ∨
  (w = "śraddhā" ∧ k = "dhā") ∨ (w = "medhā" ∧ (k = "midh" ∨ k = "medh")) ∨
  (w = "godhā" ∧ k = "dhā") ∨ (w = "ārā" ∧ k = "ṛ" ∧ s = "sharp tool") ∨
  (w = "hārā" ∧ k = "hṛ") ∨ (w = "kārā" ∧ k = "kṛ" ∧ s = "confinement") ∨
  (w = "kṣiyā" ∧ (k = "kṣi decay" ∨ k = "kṣi dwell")) ∨
  (w = "tārā" ∧ k = "tṝ" ∧ s = "luminary") ∨
  (w = "dhārā" ∧ k = "dhṛ" ∧ s = "falling stream") ∨
  (w = "lekhā" ∧ k = "likh") ∨ (w = "rekhā" ∧ k = "likh") ∨
  (w = "cūḍā" ∧ k = "cud X") ∨ (w = "pīḍā" ∧ k = "pīḍ X") ∨
  (w = "vapā" ∧ k = "vap") ∨ (w = "vasā" ∧ k = "vas dwell") ∨
  (w = "mṛjā" ∧ k = "mṛj clean") ∨
  (w = "kṛpā" ∧ k = "krap")

theorem inBook_iff (w k s : String) : inBook w k s = true ↔ Bhida w k s := by
  simp [inBook,inventory,Bhida,eq_comm (b := w),and_assoc]

/-- Check which members belong to the dictionary headword. External
words compounded with the resulting noun are not part of this input. -/
def companions (w : String) (c : Context) :=
  c.adverb == .none &&
    if w == "śraddhā" then c.chain == [.shrad] && c.companion == .none
    else if w == "godhā" then c.chain.isEmpty &&
      match c.companion with
      | .noun k _ => k == "go"
      | _ => false
    else c.chain.isEmpty && c.companion == .none

def Companions (w : String) (c : Context) :=
  c.adverb = .none ∧
    ((w = "śraddhā" ∧ c.chain = [.shrad] ∧ c.companion = .none) ∨
     (w = "godhā" ∧ c.chain = [] ∧ ∃ r, c.companion = .noun "go" r) ∨
     (w ≠ "śraddhā" ∧ w ≠ "godhā" ∧ c.chain = [] ∧ c.companion = .none))

theorem companions_iff (w : String) (c : Context) :
    companions w c = true ↔ Companions w c := by
  by_cases s : w = "śraddhā"
  · simp [companions,Companions,s]
  by_cases g : w = "godhā"
  · cases h : c.companion <;> simp [companions,Companions,g,h]
  simp [companions,Companions,s,g]

def documented (e : Evidence) (x : Input) :=
  e.readings.any fun c => c.key == keyFor x e && c.links.contains (x.sense,c.head) &&
    companions c.word x.left && inBook c.word x.key e.interpretation

def Documented (e : Evidence) (x : Input) :=
  ∃ c ∈ e.readings, c.key = keyFor x e ∧ (x.sense,c.head) ∈ c.links ∧
    Companions c.word x.left ∧ Bhida c.word x.key e.interpretation

theorem documented_iff (e : Evidence) (x : Input) :
    documented e x = true ↔ Documented e x := by
  simp [documented,Documented,List.any_eq_true,inBook_iff,companions_iff,and_assoc]

/-- At the lexical krap site the consonantal r and following a
yield ṛ. The independent dictionary key is krap, never kṛpā. -/
def adjusted (x : Input) :=
  if x.key == "krap" then "kṛp" else x.sounds

def ang (r : Request) :=
  let entries := fun (x : Input) =>
    (if x.marks.contains "ṣ" then [(x.sounds,add .ang)] else []) ++
    (if documented r.source x then [(adjusted x,add .ang)] else [])
  assemble feminine entries r.proposal

def AngReading (r : Request) :=
  let q := r.proposal
  Feminine q.x ∧
    (("ṣ" ∈ q.x.marks ∧ Gives q .ang) ∨
      (Documented r.source q.x ∧
        ((q.x.key = "krap" ∧ Result q "kṛp" (add .ang)) ∨
         (q.x.key ≠ "krap" ∧ Gives q .ang))))

private def age : Request :=
  let x : Input := {key := "jṝ",sounds := "jṝ",gender := .fem,marks := ["ṣ"]}
  ⟨ask x .ang,⟨"age","",[]⟩⟩

private def lexical (k form sense host : String) : Request :=
  let x : Input := {key := k,sounds := k,gender := .fem}
  let c : Citation :=
    {key := ⟨k,[],{},.fem,false,false,false,sense⟩,
     word := form,head := 1,links := [(.action,1)]}
  ⟨⟨x,x.left,host,add .ang⟩,⟨sense,"",[c]⟩⟩

private def compassion := lexical "krap" "kṛpā" "compassion" "kṛp"

-- coverage: 3.3.104 | exactAng | Attach feminine aṅ to ṣit roots and the bases of the twenty-two bhidādi words with their lexical controls, applying saṃprasāraṇa to krap.
-- reading: 3.3.104 | exactAng | Puṣpā Kāśikā inventory and Nyāsa on extracting bases from attested feminine words in the conventional meanings. The lexical list includes the gaṇa glosses on confinement and stars. | Verbal base and markers, gender and role, independently parsed conventional feminine headwords with root and paraphrase links, sense and proposed result. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
theorem exactAng : RuleExact "3.3.104" ang AngReading := by
  refine ⟨?_,⟨compassion,by decide⟩,⟨{compassion with proposal.y.host := "krap"},by decide⟩⟩
  intro r
  by_cases h : r.proposal.x.key = "krap" <;>
    simp [ang,assemble_iff,fem_iff,AngReading,documented_iff,adjusted,h,
      List.mem_ite_nil_right,or_and_right,exists_or,Gives,add,and_assoc]

theorem lexicalChecks :
    ang age = true ∧ ang {age with proposal.x.marks := []} = false ∧
    ang {age with proposal.x.gender := .masc} = false ∧
    ang (lexical "bhid" "bhidā" "tearing" "bhid") = true ∧
    ang (lexical "bhid" "bhidā" "wall" "bhid") = false ∧
    ang (lexical "chid" "chidā" "division in two" "chid") = true ∧
    ang (lexical "chid" "chidā" "hole" "chid") = false ∧
    ang (lexical "krap" "kṛpā" "compassion" "krap") = false := by
  decide

theorem lexicalCount :
    inventory.length = 22 ∧ (inventory.map Article.word).Nodup := by decide

theorem frontMembers :
    companions "śraddhā" {chain := [.shrad]} ∧
    companions "śraddhā" {} = false ∧
    companions "godhā" {companion := .noun "go" .other} ∧
    companions "godhā" {chain := [.shrad]} = false ∧
    companions "dhārā" {chain := [.aa]} = false := by decide

end Panini.Certified.NominalUsage
