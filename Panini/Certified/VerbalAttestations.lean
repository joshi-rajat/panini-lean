import Panini.Certified.RecurringActs
import Panini.Certified.StemElisions

/-!
# Five distributions of kṛt affixes in III.2

We ask whether a particular *extension* has positive support. A source
is an open collection of independently lemmatized words in their uses.
Each record has a lexical and semantic analysis and the observed word,
normalized as a list of members. A preverb counts as one member. The
last member is the **entire** derivative, with no affix label, boundary
or markers. Inflection, subsequent feminine formation, accent, sandhi
and final consonant changes are undone. Thus mātṛhā and mātṛghātaḥ give
[mātṛ, han] and [mātṛ, ghāta]. Similarly prātaritvā gives [prātar, itvan].
This is a comparison at the stem level, not a parser of unanalysed verses.

A second collection gives the possible spellings from genuinely rival
analyses in the same context, worked out independently of the proposed
grant. E.g. a different zero affix can leave a homophone. It excludes
the affixes being tested as a family here, whose internal ambiguities
are checked separately. Neither collection reports which member of
the family to select. A match that can equally be explained by a rival
does not by itself establish the technical suffix. The analysis must
match the queried lexical and semantic context. Exactness here
is relative to the input analyses and evidence. To recover the whole
distribution one needs complete evidence distinguishing the analyses.
No evidence, or ambiguous evidence, is not a grammatical prohibition.
A competing *different* word does not cancel a positive witness.

See Kāśikā at
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
and Padamañjarī at
https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/द्वितीयः_पादः .
The frame conventions, including the distinction of lexical homonyms
and of 'kind' from 'particular', follow RecurringActs. Frame indices
are normalized within each context. A gloss can distinguish further
senses of the same terms. Normalization of upstream root allomorphs
is specified separately for each family.
-/

namespace Panini.Certified.VerbalAttestations

open RecurringActs
open Batch.B043 (Companion Role Register)

abbrev Word := List String

structure Record (α : Type) where
  analysis : α
  word : Word
  deriving DecidableEq

structure Corpus (α : Type) where
  citations : List (Record α)
  rivals : List (Record α) := []

variable {α : Type}

def support [DecidableEq α] (u : Corpus α) (x : α) (w : Word) :=
  let c := Record.mk x w
  u.citations.contains c && !u.rivals.contains c

def Evidence (u : Corpus α) (x : α) (w : Word) :=
  (∃ c ∈ u.citations, c.analysis = x ∧ c.word = w) ∧
    ∀ d ∈ u.rivals, d.analysis = x → d.word ≠ w

theorem support_iff [DecidableEq α] (u : Corpus α) (x : α) (w : Word) :
    support u x w = true ↔ Evidence u x w := by
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  simp only [support,Bool.and_eq_true,neg,List.contains_iff,Evidence]
  constructor
  · rintro ⟨h,k⟩
    refine ⟨⟨_,h,rfl,rfl⟩,?_⟩
    rintro ⟨y,v⟩ hv (rfl : y = x) (rfl : v = w)
    exact k hv
  · rintro ⟨⟨⟨y,v⟩,hv,(rfl : y = x),(rfl : v = w)⟩,k⟩
    exact ⟨hv,fun h => k ⟨y,v⟩ h rfl rfl⟩

def members (f : Frame) : Word :=
  (match f.u with
   | .bare => []
   | .nominal w .. | .preverb w => [w]) ++ f.intervening

structure Use where
  frame : Frame
  gloss : String
  deriving DecidableEq

def supported (u : Corpus Use) (s : String) (f : Frame) (head : String) :=
  support u ⟨f,s⟩ (members f ++ [head])

def Seen (u : Corpus Use) (s : String) (f : Frame) (head : String) :=
  Evidence u ⟨f,s⟩ (members f ++ [head])

theorem supported_iff (u : Corpus Use) (s : String) (f : Frame) (head : String) :
    supported u s f head ↔ Seen u s f head := support_iff ..

/-! ## The four extensions of 3.2.74

Kāśikā and Nyāsa on 3.2.75 distinguish a regular Vedic grant for the
ā-final with upapada from following usage. Api permits failure of the
qualifications, explicitly including a missing companion (dhīvā, pīvā).
Chandas no longer restricts this step. We ask for the additional cases,
so at least one of final ā, chandas and a companion must be absent.
We retain agent semantics and apply the explicit upa-yaj restriction
of 3.2.73 to vic alone.

https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.75.htm

The upstream aṅga series gives the actual host in each ordinary
morphological environment, before tuk and before joining a suffix.
In particular the p-marked non-kit series includes ā for the final
nasal under 6.4.41. The weak series can instead preserve the short
vowel protected from guṇa. For i these contrast as e and i. For jan
the diagnostic contrast is jā and jan. The two -van endings are
audibly identical. We require the **whole derivative** to distinguish
them, also comparing against manin and vic. The zero of vic is the
result of 6.1.67. The short vowel test for tuk follows 6.1.71 in the
pinned numbering.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
-/

structure Series where
  plain : String
  weak : String
  nasalAdjusted : String

def van (s : String) :=
  match s.toList.reverse with
  | 'i' :: 'a' :: _ | 'u' :: 'a' :: _ => s ++ "van"  -- IAST diphthongs
  | c :: _ => if ['a','i','u','ṛ','ḷ'].contains c then s ++ "tvan" else s ++ "van"
  | [] => "van"

def four (v : Series) : List (String × String) :=
  [("manin",v.plain ++ "man"),("kvanip",van v.weak),
   ("vanip",van v.nasalAdjusted),("vic",v.plain)]

def Reflex (v : Series) (a w : String) :=
  (a = "manin" ∧ w = v.plain ++ "man") ∨
  (a = "kvanip" ∧ w = van v.weak) ∨
  (a = "vanip" ∧ w = van v.nasalAdjusted) ∨
  (a = "vic" ∧ w = v.plain)

theorem four_iff (v : Series) (a w : String) :
    (a,w) ∈ four v ↔ Reflex v a w := by simp [four,Reflex]

structure FourInput where
  q : Query
  gloss : String
  series : Series
  sources : Corpus Use

def enough (v : Series) (a w : String) :=
  (four v).all fun p => p.2 != w || p.1 == a

theorem enough_iff (v : Series) (a w : String) :
    enough v a w ↔ ∀ b, Reflex v b w → b = a := by
  simp only [enough,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · intro h b hb
    exact (h (b,w) ((four_iff ..).2 hb)).resolve_left (fun h' => h' rfl)
  · rintro h ⟨b,u⟩ hb
    by_cases hu : u = w
    · subst u
      exact Or.inr (h b ((four_iff ..).1 hb))
    · exact Or.inl hu

def additional (x : FourInput) :=
  let f := x.q.f
  agent f && !(vedic f && companion f && f.last == "ā") &&
    (four x.series).any fun p =>
      !(p.1 == "vic" && f.root == "yaj" && f.u == .preverb "upa" && !vedic f) &&
      enough x.series p.1 p.2 && supported x.sources x.gloss f p.2 &&
      offer x.q true [p.1]

def Additional (x : FourInput) :=
  let f := x.q.f
  Agent f ∧ (¬Vedic f ∨ ¬CompanionSet f ∨ f.last ≠ "ā") ∧
  ∃ a w, Reflex x.series a w ∧
    (a = "vic" → f.root = "yaj" → f.u = .preverb "upa" → Vedic f) ∧
    (∀ b, Reflex x.series b w → b = a) ∧
    Seen x.sources x.gloss f w ∧ Takes x.q a

private def dawn : Frame :=
  {root := "i", last := "i", register := .mantra, u := .nominal "prātar" .other .particular}

private def early : FourInput :=
  ⟨attach dawn "kvanip","going early",⟨"e","i","e"⟩,
    {citations := [⟨⟨dawn,"going early"⟩,["prātar","itvan"]⟩]}⟩

-- coverage: 3.2.75 | exactFour | Extend manin, kvanip, vanip and vic by diagnostic usage outside the regular ā-final Vedic case, retaining the upa-yaj limit.
-- reading: 3.2.75 | exactFour | Kāśikā, Nyāsa and Padamañjarī on api as failure of qualifications and dṛś as conformity to usage, including the bare root. | Frame with root, current final, register and companion, ordinary host grades, independent words and rival spellings in context, proposed marked derivative. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactFour : RuleExact "3.2.75" additional Additional := by
  refine ⟨?_,⟨early,by decide⟩,⟨{early with q := attach dawn "vanip"},by decide⟩⟩
  intro x
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  simp only [additional,Additional,Bool.and_eq_true,neg,agent_iff,vedic_iff,companion_iff,
    beq_iff_eq,List.any_eq_true,Prod.exists,four_iff,enough_iff,supported_iff,offer_iff,
    List.mem_singleton, true_and,exists_eq_left]
  have excl (P Q R : Prop) : (¬((P ∧ Q) ∧ R)) ↔ ¬P ∨ ¬Q ∨ ¬R := by
    by_cases p : P <;> by_cases q : Q <;> simp [p,q]
  have req (P Q R S : Prop) : (¬(((P ∧ Q) ∧ R) ∧ ¬S)) ↔ (P → Q → R → S) := by
    by_cases s : S <;> simp [s,not_and]
  simp only [req,excl]
  simp only [and_assoc]

private def good : Frame := {root := "śṛ",last := "ṛ",u := .preverb "su"}
private def emerge : Frame := {root := "jan",last := "n",u := .preverb "vi",register := .mantra}
private def hurt : Frame := {root := "riṣ",last := "ṣ",register := .mantra}
private def offerUpa : Frame := {root := "yaj",last := "j",u := .preverb "upa"}
private def bareDrink : Frame := {root := "pā",last := "ā",register := .mantra}

private def fourSources : Corpus Use :=
  {citations := [⟨⟨good,"well"⟩,["su","śarman"]⟩,⟨⟨emerge,"born"⟩,["vi","jāvan"]⟩,
    ⟨⟨hurt,"injure"⟩,["reṣ"]⟩,⟨⟨bareDrink,"drink"⟩,["pīvan"]⟩]}

/-- Control spellings of the four suffixes. Even a hypothetical report
of the right sounds in the wrong register cannot undo 3.2.73. -/
theorem fourControls :
    additional ⟨attach good "manin","well",⟨"śar","śṛ","śar"⟩,fourSources⟩ ∧
    additional ⟨attach emerge "vanip","born",⟨"jan","jan","jā"⟩,fourSources⟩ ∧
    additional ⟨attach hurt "vic","injure",⟨"reṣ","riṣ","reṣ"⟩,fourSources⟩ ∧
    additional ⟨attach bareDrink "kvanip","drink",⟨"pā","pī","pā"⟩,fourSources⟩ ∧
    ¬ additional ⟨attach emerge "kvanip","born",⟨"jan","jan","jā"⟩,fourSources⟩ ∧
    ¬ additional ⟨attach offerUpa "vic","offer",⟨"yaj","ij","yaj"⟩,
      {citations := [⟨⟨offerUpa,"offer"⟩,["upa","yaj"]⟩]}⟩ := by decide

theorem ambiguity :
    ¬ additional {early with sources := {citations := []}} ∧
    ¬ additional {early with sources := {citations := early.sources.citations,
                                         rivals := early.sources.citations}} ∧
    ¬ additional {early with series := ⟨"e","i","i"⟩} ∧
    ¬ additional {early with gloss := "depart"} ∧
    ¬ additional {early with q := attach {dawn with u := .bare} "kvanip"} := by decide

/-! ## An act performed again and again

Kāśikā, Nyāsa and Padamañjarī at 3.2.81 take ābhīkṣṇya to be
recurrence as the point of the description, for instance drinking for
health or through lack of another drink. The intended predication is
distinct from ascribing an inherent habit (3.2.78). A class term is
possible here. The nominal must still be a subanta, not just a preverb.
We take bahulam as a positive usage condition and enforce the express
kulmāṣa-khād exception. The nominal's denotation does not affect that
exception. An aṇ noun like kulmāṣakhāda is not a positive witness.
The ṇit-conditioned host before yuk is an ordinary phonological input.
We add y after ā (7.3.33), then the surviving in, before retroflexion.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.81.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.33.htm
-/

inductive Predication where
  | recurrence | habit | single | other
  deriving DecidableEq

structure Repeated where
  q : Query
  focus : Predication
  gloss : String
  host : String
  sources : Corpus (Use × Predication)

def frequent (x : Repeated) :=
  let f := x.q.f
  let w := if (x.host.toList.getLast? == some 'ā') then x.host ++ "yin" else x.host ++ "in"
  let barred := f.root == "khād" && f.word == "kulmāṣa" && linked f .object &&
    f.intervening.isEmpty
  offer x.q (agent f && nominal f && x.focus == .recurrence && !barred &&
    support x.sources (⟨f,x.gloss⟩,x.focus) (members f ++ [w])) ["ṇini"]

def Meal (f : Frame) :=
  f.root = "khād" ∧ f.intervening = [] ∧
    ∃ d, f.u = .nominal "kulmāṣa" .object d

def Frequent (x : Repeated) :=
  let f := x.q.f
  Agent f ∧ Nominal f ∧ x.focus = .recurrence ∧ ¬ Meal f ∧ Takes x.q "ṇini" ∧
    ∃ h, (((x.host.toList.getLast? == some 'ā') ∧ h = x.host ++ "y") ∨
          (¬(x.host.toList.getLast? == some 'ā') ∧ h = x.host)) ∧
      Evidence x.sources (⟨f,x.gloss⟩,.recurrence) (members f ++ [h ++ "in"])

private def milk : Frame := {root := "pā",last := "ā",u := .nominal "kṣīra" .object .kind}
private def eater : Frame := {root := "khād",last := "d",u := .nominal "kulmāṣa" .object .kind}
private def uses : Corpus (Use × Predication) :=
  {citations := [⟨(⟨milk,"drink"⟩,.recurrence),["kṣīra","pāyin"]⟩,
                 ⟨(⟨eater,"eat"⟩,.recurrence),["kulmāṣa","khāda"]⟩]}
private def drink : Repeated := ⟨attach milk "ṇini",.recurrence,"drink","pā",uses⟩
private def eat : Repeated := ⟨attach eater "ṇini",.recurrence,"eat","khād",uses⟩

-- coverage: 3.2.81 | exactFrequent | Grant attested ṇini with a nominal including a kind term for recurrence, enforcing the kulmāṣa-khād exception.
-- reading: 3.2.81 | exactFrequent | Kāśikā and Nyāsa on repetition distinct from the habitual predication. Bahulam is usage sensitive. | Agent frame, intended predication and gloss, ordinary ṇit host before yuk, independent stem citations and rival forms, proposed formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactFrequent : RuleExact "3.2.81" frequent Frequent := by
  refine ⟨?_,⟨drink,by decide⟩,⟨eat,by decide⟩⟩
  intro x
  have meal (f : Frame) :
      (f.root == "khād" && f.word == "kulmāṣa" && linked f .object && f.intervening.isEmpty) =
        true ↔ Meal f := by
    cases hu : f.u <;> simp [hu,Meal,Frame.word,linked,and_assoc,and_left_comm,and_comm]
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  cases h : x.focus <;> cases g : (x.host.toList.getLast? == some 'ā') <;>
    simp only [frequent,Frequent,offer_iff,Bool.and_eq_true,neg,meal,agent_iff,nominal_iff,
      support_iff,h,g] <;> simp [String.append_assoc,and_assoc,and_left_comm,and_comm]

theorem drinkControls :
    ¬ frequent {drink with focus := .habit} ∧
    ¬ frequent {drink with q := attach milk "aṇ"} ∧
    ¬ frequent {drink with sources := {citations := [⟨(⟨milk,"drink"⟩,.habit),["kṣīra","pāyin"]⟩]}} ∧
    ¬ frequent {drink with sources := {citations := [⟨(⟨milk,"drink"⟩,.recurrence),["kṣīra","pāin"]⟩]}} ∧
    ¬ frequent {eat with sources := {citations := [⟨(⟨eater,"eat"⟩,.recurrence),["kulmāṣa","khādin"]⟩]}} :=
  by decide

/-! ## Past han

We consider the exceptional grant of kvip in the compound, not the
other derivatives of han. 3.2.87 has already supplied the three named
objects, and 3.2.88 relaxes just the object inventory in Vedic usage.
In particular the upapada must still be the object of a past action
whose agent is denoted. A token of mātṛghātaḥ or pitṛghātaḥ is not
a token of that grant, even where the -han word is also attested.
Compare Kāśikā on the four limits at 3.2.87 and the two contrasting
formations for the same parents at 3.2.88.
-/

structure Slaying where
  q : Query
  gloss : String
  sources : Corpus Use

def slaying (x : Slaying) :=
  let f := x.q.f
  offer x.q (vedic f && agent f && f.time == .past && f.root == "han" &&
    linked f .object && !["brahman","bhrūṇa","vṛtra"].contains f.word &&
    supported x.sources x.gloss f "han") ["kvip"]

def SlayingSpec (x : Slaying) :=
  let f := x.q.f
  Vedic f ∧ Agent f ∧ f.time = .past ∧ f.root = "han" ∧
    (∃ k d, f.u = .nominal k .object d ∧ k ≠ "brahman" ∧ k ≠ "bhrūṇa" ∧ k ≠ "vṛtra") ∧
    Seen x.sources x.gloss f "han" ∧ Takes x.q "kvip"

private def kill (s : String) : Frame :=
  {root := "han", last := "n", time := .past, register := .brahmana,
   u := .nominal s .object .particular}

private def killed : Corpus Use :=
  {citations := [⟨⟨kill "mātṛ","slew"⟩,["mātṛ","ghāta"]⟩,
                 ⟨⟨kill "mātṛ","slew"⟩,["mātṛ","han"]⟩,
                 ⟨⟨kill "pitṛ","slew"⟩,["pitṛ","han"]⟩]}

private def slain : Slaying := ⟨attach (kill "mātṛ") "kvip","slew",killed⟩
private def alternative : Slaying :=
  {slain with sources := {citations := [⟨⟨kill "mātṛ","slew"⟩,["mātṛ","ghāta"]⟩]}}

-- coverage: 3.2.88 | exactKiller | Add Vedic kvip to past agentive han compounds on diagnostic usage with objects beyond the three in 3.2.87.
-- reading: 3.2.88 | exactKiller | Kāśikā on restoring a blocked grant with another upapada, retaining karmaṇi and bhūte. Only the positive event is tested. | Lexical and role analysis, time, register, independently lemmatized word evidence and rival forms, proposed compound. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactKiller : RuleExact "3.2.88" slaying SlayingSpec := by
  refine ⟨?_,⟨slain,by decide⟩,⟨alternative,by decide⟩⟩
  intro x
  have h (f : Frame) :
      (linked f .object && !["brahman","bhrūṇa","vṛtra"].contains f.word) ↔
      ∃ k d, f.u = .nominal k .object d ∧ k ≠ "brahman" ∧ k ≠ "bhrūṇa" ∧ k ≠ "vṛtra" := by
    cases hu : f.u <;> simp [hu,linked,Frame.word,and_assoc]
  simp only [slaying,SlayingSpec,offer_iff,Bool.and_assoc]
  rw [← h]
  simp [vedic_iff,agent_iff,supported_iff,and_assoc]

private def purported (f : Frame) : Slaying :=
  ⟨attach f "kvip","slew",{citations := [⟨⟨f,"slew"⟩,members f ++ ["han"]⟩]}⟩

theorem exclusions :
    slaying ⟨attach (kill "pitṛ") "kvip","slew",killed⟩ ∧
    ¬ slaying {slain with q := attach (kill "mātṛ") "aṇ"} ∧
    ¬ slaying (purported {kill "mātṛ" with register := .bhasa}) ∧
    ¬ slaying (purported {kill "mātṛ" with time := .present}) ∧
    ¬ slaying (purported {kill "mātṛ" with u := .nominal "mātṛ" .instrument .particular}) ∧
    ¬ slaying (purported (kill "vṛtra")) := by decide

/-! ## The extension of ḍa

Kāśikā and the Nyāsa give more than a relaxation of locative case.
The extension includes another root (khan), another kāraka (the object
in parikhā), an ablative jāti word, non-names with preverbs and anu
without an object. Bālamanoramā explicitly allows departure also from
past time. We compute **additional** grants beyond the union of
3.2.97 through 3.2.100, not a second grant in the ordinary cases.
The denotation still belongs to a participant in the action.

The phonemic fields in this section use SLP1, as in StemElisions.
The proposal includes both the marked attachment and the head before
feminization: pari + kha, not pari + khā. We invert the head, verify
the a of ḍa and use the proved 6.4.143 operation on the actual dhātu
allomorph. A citation must also establish that complete stem with the
right context. We do not assume a list of sites at which ḍa applies.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.101.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.143.htm
-/

namespace Birth

inductive Case where | locative | ablative | other
  deriving DecidableEq

inductive Term where
  | nominal (key : String) (ending : Case) (role : Role) (denotation : Batch.B043.Denotation)
  | preverb (s : String)
  | particle (s : String)
  deriving DecidableEq

def Term.text : Term → String
  | .nominal s .. | .preverb s | .particle s => s

def Term.upasarga : Term → Option String
  | .preverb s => some s
  | _ => none

inductive Sense where
  | agent | object | recipient | instrument | source | locus | event
  deriving DecidableEq

structure Site where
  root : String
  body : String
  /-- Compound order, from the first member towards the dhātu. Thus
  the last upasarga in the list is the one nearest to jan in 3.2.100. -/
  terms : List Term
  sense : Sense := .agent
  time : Time := .past
  name : Bool := false
  register : Register := .bhasa
  gloss : String
  deriving DecidableEq

def ordinary (x : Site) :=
  let p := x.terms.filterMap Term.upasarga
  x.root == "jan" && x.sense == .agent && x.time == .past &&
    ((x.name && !p.isEmpty) ||
     x.terms.any (fun t => match t with
       | .nominal _ e r d => e == .locative || (e == .ablative && d == .particular) ||
           (p.getLast? == some "anu" && r == .object)
       | _ => false))

def Ordinary (x : Site) :=
  x.root = "jan" ∧ x.sense = .agent ∧ x.time = .past ∧
  ((∃ s r d, Term.nominal s .locative r d ∈ x.terms) ∨
   (∃ s r, Term.nominal s .ablative r .particular ∈ x.terms) ∨
   (x.name = true ∧ ∃ p, Term.preverb p ∈ x.terms) ∨
   ((∃ ps, x.terms.filterMap Term.upasarga = ps ++ ["anu"]) ∧
    ∃ s e d, Term.nominal s e .object d ∈ x.terms))

private theorem hasPrefix (ts : List Term) :
    (ts.filterMap Term.upasarga ≠ []) ↔ ∃ p, Term.preverb p ∈ ts := by
  have hn (xs : List String) : xs ≠ [] ↔ ∃ z, z ∈ xs := by
    cases xs <;> simp
  rw [hn]
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨p,t,h,k⟩
    cases t <;> simp [Term.upasarga] at k
    case preverb s => exact ⟨s,h⟩
  · rintro ⟨s,h⟩
    exact ⟨s,.preverb s,h,rfl⟩

theorem ordinary_iff (x : Site) : ordinary x ↔ Ordinary x := by
  have nearest : (x.terms.filterMap Term.upasarga).getLast? = some "anu" ↔
      ∃ ps, x.terms.filterMap Term.upasarga = ps ++ ["anu"] :=
    List.getLast?_eq_some_iff
  simp only [ordinary,Ordinary,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    List.any_eq_true, and_assoc]
  simp only [Bool.not_eq_true',List.isEmpty_eq_false_iff,hasPrefix]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro (h | ⟨t,ht,k⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    cases t with
    | nominal s e r d =>
      simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,nearest] at k
      rcases k with ((rfl | ⟨rfl,rfl⟩) | ⟨h,rfl⟩)
      · exact Or.inl ⟨s,r,d,ht⟩
      · exact Or.inr (Or.inl ⟨s,r,ht⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h,s,e,d,ht⟩))
    | _ => contradiction
  · rintro (⟨s,r,d,h⟩|⟨s,r,h⟩|h|⟨p,s,e,d,h⟩)
    · exact Or.inr ⟨_,h,by simp⟩
    · exact Or.inr ⟨_,h,by simp⟩
    · exact Or.inl h
    · exact Or.inr ⟨_,h,by simp [nearest.mpr p]⟩

inductive Piece where
  | member (t : Term)
  | root (r : String)
  | affix (a : String)
  deriving DecidableEq

structure Trial where
  site : Site
  sources : Corpus Site
  parts : List Piece
  heard : List Char

def cut (x : Site) (p : List Char) : StemElisions.Bha :=
  {prior := [], part := .other, body := x.body.toList, bha := false,
   following := {sounds := ['a'],marks := ['q']},out := p}

def checkHead (x : Site) (w : List Char) :=
  match w.reverse with
  | 'a' :: p => StemElisions.tiDrop (cut x p.reverse)
  | _ => false

def Head (x : Site) (w : List Char) :=
  ∃ p c t, x.body.toList = p ++ c :: t ∧ c ∈ StemElisions.vowels ∧
    (∀ d ∈ t, d ∉ StemElisions.vowels) ∧ w = p ++ ['a']

theorem head_iff (x : Site) (w : List Char) : checkHead x w ↔ Head x w := by
  constructor
  · unfold checkHead
    split
    · next p eq =>
        intro h
        have a := StemElisions.exactTiDrop.iff_spec _ |>.mp h
        simp only [StemElisions.TiDrop,cut,List.nil_append] at a
        rcases a with ⟨_,c,t,hc,hv,ht⟩
        exact ⟨p.reverse,c,t,hc,hv,ht,by simpa using congrArg List.reverse eq⟩
    · simp
  · rintro ⟨p,c,t,e,hc,ht,rfl⟩
    simp only [checkHead,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,List.reverse_reverse]
    exact (StemElisions.exactTiDrop.iff_spec _).mpr ⟨by simp [cut],c,t,e,hc,ht⟩

def extend (q : Trial) :=
  let x := q.site
  x.sense != .event && !ordinary x && checkHead x q.heard &&
    support q.sources x (x.terms.map Term.text ++ [String.mk q.heard]) &&
    q.parts == x.terms.map Piece.member ++ [.root x.root,.affix "ḍa"]

def Extend (q : Trial) :=
  let x := q.site
  x.sense ≠ .event ∧ ¬Ordinary x ∧ Head x q.heard ∧
    Evidence q.sources x (x.terms.map Term.text ++ [String.mk q.heard]) ∧
    q.parts.reverse = .affix "ḍa" :: .root x.root :: x.terms.reverse.map Piece.member

private def born : Site :=
  {root := "jan",body := "jan",terms := [.nominal "brAhmaRa" .ablative .other .kind],
   gloss := "dharma originating from a brahmin"}

private def ditch : Site :=
  {root := "khan",body := "Kan",terms := [.preverb "pari"],sense := .object,
   gloss := "what was dug around"}

private def custom : Trial :=
  ⟨born,{citations := [⟨born,["brAhmaRa","ja"]⟩]},
   [.member (.nominal "brAhmaRa" .ablative .other .kind),.root "jan",.affix "ḍa"],"ja".toList⟩

private def moat : Trial :=
  ⟨ditch,{citations := [⟨ditch,["pari","Ka"]⟩]},
   [.member (.preverb "pari"),.root "khan",.affix "ḍa"],"Ka".toList⟩

private def unborn : Site :=
  {root := "jan",body := "jan",terms := [.particle "naY"],time := .present,gloss := "not born"}
private def hair : Site :=
  {root := "jan",body := "jan",terms := [.preverb "pari"],gloss := "hair grown around"}
private def younger : Site :=
  {root := "jan",body := "jan",terms := [.preverb "anu"],gloss := "born later"}
private def more : Corpus Site :=
  {citations := [⟨unborn,["naY","ja"]⟩,⟨hair,["pari","ja"]⟩,⟨younger,["anu","ja"]⟩]}

theorem otherReadings :
    extend moat ∧
    extend ⟨unborn,more,[.member (.particle "naY"),.root "jan",.affix "ḍa"],"ja".toList⟩ ∧
    extend ⟨hair,more,[.member (.preverb "pari"),.root "jan",.affix "ḍa"],"ja".toList⟩ ∧
    extend ⟨younger,more,[.member (.preverb "anu"),.root "jan",.affix "ḍa"],"ja".toList⟩ ∧
    ¬ extend {moat with sources := more} ∧
    ¬ extend {moat with heard := "KaA".toList} ∧
    ¬ extend {custom with parts := [.root "jan",.affix "ḍa"]} := by decide

private def sameWord (x : Site) : Trial :=
  ⟨x,{citations := [⟨x,x.terms.map Term.text ++ ["ja"]⟩]},
   x.terms.map Piece.member ++ [.root x.root,.affix "ḍa"],"ja".toList⟩

/-- A regular context is not an *additional* grant even if the
spelling and proposed suffix are exactly right. -/
theorem regularControls :
    ¬ extend (sameWord {born with terms := [.nominal "mandurA" .locative .other .particular]}) ∧
    ¬ extend (sameWord {born with terms := [.nominal "brAhmaRa" .ablative .other .particular]}) ∧
    ¬ extend (sameWord {hair with name := true}) ∧
    ¬ extend (sameWord {younger with terms := [.nominal "puMs" .other .object .particular,
                                              .preverb "anu"]}) := by decide

private def stack (a b : String) : Site :=
  {younger with terms := [.nominal "puMs" .other .object .particular,
                          .preverb a,.preverb b]}

/-- Synthetic controls with matching evidence in both orders. Only
pra-anu-jan with an object is covered by 3.2.100. The converse order
still needs the actual citation to gain any additional sanction. -/
theorem nearestControls :
    ordinary (stack "pra" "anu") ∧
    ¬ extend (sameWord (stack "pra" "anu")) ∧
    ¬ ordinary (stack "anu" "pra") ∧
    extend (sameWord (stack "anu" "pra")) ∧
    ¬ extend {sameWord (stack "anu" "pra") with
        sources := (sameWord (stack "pra" "anu")).sources} := by decide

end Birth

-- coverage: 3.2.101 | exactFurtherDa | Add ḍa outside the regular jan contexts on matching usage, checking deletion from the last vowel and the full marked formation.
-- reading: 3.2.101 | exactFurtherDa | Kāśikā with Nyāsa and Bālamanoramā on api. Root, participant, companion, time and naming restrictions can all vary. | Dhātu and current SLP1 form, ordered preverbs and terms with case, denotation and roles, meaning, time, register, evidence, rival forms and proposed attachment with stem. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactFurtherDa : RuleExact "3.2.101" Birth.extend Birth.Extend := by
  refine ⟨?_,⟨Birth.custom,by decide⟩,
    ⟨{Birth.custom with heard := "jana".toList},by decide⟩⟩
  intro q
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  have formation : q.parts.reverse =
        .affix "ḍa" :: .root q.site.root :: q.site.terms.reverse.map Birth.Piece.member ↔
      q.parts = q.site.terms.map Birth.Piece.member ++ [.root q.site.root,.affix "ḍa"] := by
    constructor
    · intro h
      simpa using congrArg List.reverse h
    · intro h
      simp [h]
  simp only [Birth.extend,Birth.Extend,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,neg,
    Birth.ordinary_iff,Birth.head_iff,support_iff,formation,and_assoc]

/-! ## Characteristic kvip

We take the Kāśikā, Nyāsa and Bālamanoramā reading of 3.2.178,
including the force of dṛś in collecting other operations. The three
agent readings of 3.2.134 apply here by the commentary on this very
rule. This is not inferred from the endpoint of a mechanical scope
scan. We test the witnessed extension in the present. For ordinary
'other' dhātus (yuj, chid, bhid, ...) the evidence is at the regular
stem boundary: the zero reflex of kvip after undoing independent
phonology. With the enumerated supplementary operations we instead
keep their effects, including the reduced repeated syllable and its
consequences. So we compare yuj before final devoicing, vāc before
final velarization, but didyut rather than dyut. The marked output
likewise keeps that stem and the technical kvip even though the latter
has no separate sound. For its technical identity a mere zero is
insufficient in the presence of a rival.

For 3.2.177 we use the same root keys and split as RecurringActs.
The ordinary grant there is not counted again, especially jū
(explicitly redundant in Kāśikā). The doubled dyut is additional.
The named edits are those collected by the commentary. Prevent
saṃprasāraṇa in vac and pracch, lengthen the vowel there and in the
other specified roots, reduce the copy in the four doubled forms,
and allow saṃprasāraṇa in dhyai. The short ṛ in dadṛt follows the
Kāśikā's dṝ of fear, without adding alternative lexical derivations.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.178.htm
* https://avg-sanskrit.org/documents/सूत्र-सूचिः-part-iii/
-/

inductive Edit where
  | plain | long | longNoContraction | doubled | doubledLong | doubledShort | contract
  deriving DecidableEq

abbrev Adjusted := Edit × String

private def paint (b : Bool) (e : Edit) (w : String) : List Adjusted :=
  if b then [(e,w)] else []

private theorem paint_iff (b : Bool) (e g : Edit) (w v : String) :
    (g,v) ∈ paint b e w ↔ b = true ∧ g = e ∧ v = w := by cases b <;> simp [paint]

private def stretch (w : String) :=
  String.mk (w.toList.map fun c => match c with
    | 'a' => 'ā'
    | 'u' => 'ū'
    | 'i' => 'ī'
    | z => z)

private def lengthened (f : Frame) : List Adjusted :=
  let r := f.root
  let stem := if r == "ṣṭuñ" then "stu" else r
  paint (["vac","pracch"].contains r) .longNoContraction (stretch r) ++
  paint (r == "śri" || (linked f .object &&
    ((r == "ṣṭuñ" && f.word == "āyata") || (r == "pru" && f.word == "kaṭa"))))
    .long (stretch stem)

def Long (f : Frame) (e : Edit) (w : String) :=
  (f.root = "vac" ∧ e = .longNoContraction ∧ w = "vāc") ∨
  (f.root = "pracch" ∧ e = .longNoContraction ∧ w = "prācch") ∨
  (f.root = "śri" ∧ e = .long ∧ w = "śrī") ∨
  (f.root = "ṣṭuñ" ∧ (∃ d, f.u = .nominal "āyata" .object d) ∧ e = .long ∧ w = "stū") ∨
  (f.root = "pru" ∧ (∃ d, f.u = .nominal "kaṭa" .object d) ∧ e = .long ∧ w = "prū")

private theorem lengthened_iff (f : Frame) (e : Edit) (w : String) :
    (e,w) ∈ lengthened f ↔ Long f e w := by
  have object (s : String) : (linked f .object ∧ f.word = s) ↔
      ∃ d, f.u = .nominal s .object d := by
    cases hu : f.u <;> simp [Frame.word,linked,hu,and_comm]
  simp only [lengthened,List.mem_append,paint_iff,List.contains_iff,List.mem_cons,
    List.not_mem_nil,or_false,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Long,
    ← object]
  by_cases h : f.root = "vac"
  · simp [h,show stretch "vac" = "vāc" by decide]
  by_cases j : f.root = "pracch"
  · simp [j,show stretch "pracch" = "prācch" by decide]
  by_cases k : f.root = "śri"
  · simp [k,show stretch "śri" = "śrī" by decide]
  by_cases l : f.root = "ṣṭuñ"
  · simp [l,show stretch "stu" = "stū" by decide]
  by_cases m : f.root = "pru"
  · simp [m,show stretch "pru" = "prū" by decide]
  simp [h,j,k,l,m]

/-- Reduced copies di, ja, ju and da. In jagat, m disappears before
tuk (6.4.40, 6.1.71). The short ṛ also takes tuk. For dhyai the
contraction gives i, subsequently long after a consonant (6.4.2). -/
private def repeatedOrContracted (r : String) : List Adjusted :=
  paint (r == "dyut") .doubled ("di" ++ r) ++
  paint (r == "gam") .doubled ("ja" ++ r.dropRight 1 ++ "t") ++
  paint (r == "hu") .doubledLong ("ju" ++ stretch r) ++
  paint (r == "dṝ") .doubledShort ("da" ++ r.dropRight 1 ++ "ṛt") ++
  paint (r == "dhyai") .contract (stretch (r.dropRight 3 ++ "i"))

def Further (r : String) (e : Edit) (w : String) :=
  (r = "dyut" ∧ e = .doubled ∧ w = "didyut") ∨
  (r = "gam" ∧ e = .doubled ∧ w = "jagat") ∨
  (r = "hu" ∧ e = .doubledLong ∧ w = "juhū") ∨
  (r = "dṝ" ∧ e = .doubledShort ∧ w = "dadṛt") ∨
  (r = "dhyai" ∧ e = .contract ∧ w = "dhī")

private theorem repeated_iff (r : String) (e : Edit) (w : String) :
    (e,w) ∈ repeatedOrContracted r ↔ Further r e w := by
  have tail (a b : String) (E : Edit) (v : String → String) (h : v a = b) :
      (r = a ∧ e = E ∧ w = v r) ↔ (r = a ∧ e = E ∧ w = b) := by
    by_cases eq : r = a <;> simp [eq,h]
  simp only [repeatedOrContracted,List.mem_append,paint_iff,beq_iff_eq,Further,or_assoc]
  refine or_congr (tail _ _ _ (fun s => "di" ++ s) ?_) ?_
  · decide
  refine or_congr (tail _ _ _ (fun s => "ja" ++ s.dropRight 1 ++ "t") ?_) ?_
  · decide
  refine or_congr (tail _ _ _ (fun s => "ju" ++ stretch s) ?_) ?_
  · decide
  exact or_congr (tail _ _ _ (fun s => "da" ++ s.dropRight 1 ++ "ṛt") (by decide))
    (tail _ _ _ (fun s => stretch (s.dropRight 3 ++ "i")) (by decide))


def special (f : Frame) := lengthened f ++ repeatedOrContracted f.root

def Special (f : Frame) (e : Edit) (w : String) := Long f e w ∨ Further f.root e w

theorem special_iff (f : Frame) (e : Edit) (w : String) :
    (e,w) ∈ special f ↔ Special f e w := by
  simp only [special,Special,List.mem_append,repeated_iff,lengthened_iff]

def priorTrial (f : Frame) :=
  attachAs f (if f.root == "ju" then "jū" else f.root) "kvip"

def plainStem (f : Frame) := if f.root == "ṣṭuñ" then "stu" else f.root

def stems (f : Frame) :=
  let forms := special f
  if forms.isEmpty && !shine (priorTrial f) then [(.plain,plainStem f)] else forms

def Stem (f : Frame) (e : Edit) (w : String) :=
  Special f e w ∨ (¬ShineSpec (priorTrial f) ∧ (∀ g v, ¬ Special f g v) ∧
    e = .plain ∧ w = plainStem f)

theorem stems_iff (f : Frame) (e : Edit) (w : String) :
    (e,w) ∈ stems f ↔ Stem f e w := by
  have hn : (∀ g v, ¬ Special f g v) ↔ special f = [] := by
    simp only [← special_iff]
    cases h : special f with
    | nil => simp
    | cons p ps =>
      rcases p with ⟨g,v⟩
      exact iff_of_false (fun a => a g v (by simp)) (by simp)
  unfold Stem
  rw [hn]
  simp only [stems,← special_iff,← exactShine.iff_spec]
  by_cases h : special f = []
  · simp [h,and_assoc]
  · simp [h]

structure Character where
  q : Query
  gloss : String
  sources : Corpus Use
  edit : Edit

def extendKvip (x : Character) :=
  let f := x.q.f
  characteristic f && (stems f).any fun p =>
    x.edit == p.1 && supported x.sources x.gloss f p.2 &&
    offerAs x.q true p.2 ["kvip"]

def ExtendKvip (x : Character) :=
  let f := x.q.f
  Characteristic f ∧ ∃ w, Stem f x.edit w ∧
    Seen x.sources x.gloss f w ∧ TakesAs x.q w "kvip"

private def connect : Frame :=
  {root := "yuj",traits := [.habit]}
private def move : Frame :=
  {root := "gam",traits := [.customary]}
private def call : Frame :=
  {root := "vac",traits := [.excellent]}
private def flash : Frame :=
  {root := "dyut",traits := [.habit]}
private def praise : Frame :=
  {root := "ṣṭuñ",u := .nominal "āyata" .object .particular,traits := [.habit]}

private def actionWords : Corpus Use :=
  {citations := [⟨⟨connect,"yoke"⟩,["yuj"]⟩,⟨⟨move,"go"⟩,["jagat"]⟩,
                 ⟨⟨call,"speak"⟩,["vāc"]⟩,⟨⟨flash,"shine"⟩,["didyut"]⟩,
                 ⟨⟨praise,"praise"⟩,["āyata","stū"]⟩]}

private def moving : Character :=
  ⟨attachAs move "jagat" "kvip","go",actionWords,.doubled⟩

-- coverage: 3.2.178 | exactCharacteristic | Extend characteristic kvip by positive usage, preserving distinct marked stems under lengthening, doubling, shortening, saṃprasāraṇa and its suppression.
-- reading: 3.2.178 | exactCharacteristic | Kāśikā and Nyāsa on the supplementary changes collected by dṛś. Present agent readings follow Bālamanoramā. Avoid recounting unaltered 3.2.177 grants. | Lexical root and object analysis, intended meaning, register and time, independent normalized words and rival forms, proposed operation and complete formation. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/
theorem exactCharacteristic : RuleExact "3.2.178" extendKvip ExtendKvip := by
  refine ⟨?_,⟨moving,by decide⟩,⟨{moving with edit := .plain},by decide⟩⟩
  intro x
  simp only [extendKvip,ExtendKvip,Bool.and_eq_true,List.any_eq_true,Prod.exists,
    stems_iff,characteristic_iff,supported_iff,offerAs_iff,beq_iff_eq,
    List.mem_singleton,exists_eq_left,true_and,and_assoc]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨e,w,h,rfl,hv,hq⟩
    exact ⟨w,h,hv,hq⟩
  · rintro ⟨w,h,hv,hq⟩
    exact ⟨_,w,h,rfl,hv,hq⟩

theorem usageControls :
    extendKvip ⟨attach connect "kvip","yoke",actionWords,.plain⟩ ∧
    extendKvip ⟨attachAs call "vāc" "kvip","speak",actionWords,.longNoContraction⟩ ∧
    extendKvip ⟨attachAs praise "stū" "kvip","praise",actionWords,.long⟩ ∧
    extendKvip ⟨attachAs flash "didyut" "kvip","shine",actionWords,.doubled⟩ ∧
    ¬ extendKvip {moving with q := attachAs move "jagat" "vic"} ∧
    ¬ extendKvip {moving with q := attach move "kvip"} ∧
    ¬ extendKvip {moving with sources := {citations := [⟨⟨move,"go"⟩,["gam"]⟩]}} := by decide

theorem shiftControls :
    stems {root := "hu",traits := [.habit]} = [(.doubledLong,"juhū")] ∧
    stems {root := "dṝ",traits := [.habit]} = [(.doubledShort,"dadṛt")] ∧
    stems {root := "dhyai",traits := [.habit]} = [(.contract,"dhī")] ∧
    stems {root := "pru",u := .nominal "kaṭa" .object .particular} = [(.long,"prū")] ∧
    stems {root := "pru"} = [(.plain,"pru")] ∧
    stems {root := "ju",traits := [.habit]} = [] ∧
    stems {praise with u := .nominal "grāvan" .object .kind} = [] := by decide

private def reportedYuj (f : Frame) : Character :=
  ⟨attach f "kvip","yoke",{citations := [⟨⟨f,"yoke"⟩,["yuj"]⟩]},.plain⟩

theorem agentControls :
    ¬ extendKvip (reportedYuj {connect with traits := []}) ∧
    ¬ extendKvip (reportedYuj {connect with meaning := .object}) ∧
    ¬ extendKvip (reportedYuj {connect with time := .past}) ∧
    ¬ extendKvip {reportedYuj connect with sources :=
       {citations := actionWords.citations,rivals := [⟨⟨connect,"yoke"⟩,["yuj"]⟩]}} := by decide

end Panini.Certified.VerbalAttestations
