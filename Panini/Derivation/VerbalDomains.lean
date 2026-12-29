import Panini.Derivation.ItAugment
import Panini.Derivation.Krtya
import Panini.Derivation.Upapada
import Panini.Grammar.Paradigm
import Panini.Batch.B034
import Panini.Batch.B035
import Panini.Batch.B057
import Panini.Batch.B061
import Panini.Batch.B152
import Panini.Batch.B156
import Panini.Batch.B174
import Panini.Batch.B178

/-!
# Distinct domains for verbal operations

Three local studies. The sārvadhātuka designation can license a special
Vedic marker. Object-like operations on a former patient have their own
exceptions. A root under the next dhātoḥ heading can take several
different kinds of endings, each with different effects on the words
of the clause. We keep derivations apart even when their spellings agree.
The lexical readings, identity of event participants and intended senses
are inputs. We omit accent and sandhi between independent words.

Readings and examples from the Kāśikā and Nyāsa
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.87.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.88.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.89.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.90.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.91.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.92.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.93.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.94.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.95.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.96.htm
-/

namespace Panini.Derivation.VerbalDomains
open Batch Grammar

/-!
## First person Vedic prayer

Only the aṅ derivations of four cited examples. Gam has the plural,
vid, śak and ā + ruh the singular. No claim that other numbers are
excluded elsewhere. We ask specifically for liṅ, projecting away loṭ.
The B168 constructor called optative implements the operations of
sārvadhātuka liṅ. We select it by designation, retaining the actual
benedictive marking from B062. The ordinary ārdhadhātuka benedictive
does not participate.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.79.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.80.htm
-/

inductive Prayer where
  | gam | vid | shak | ascend
  deriving DecidableEq, Repr

def Prayer.root : Prayer → String
  | .gam => "gam" | .vid => "vid" | .shak => "Sak" | .ascend => "ruh"

def Prayer.left : Prayer → String
  | .shak => "śak" | .ascend => "āruh" | r => r.root

def firstPerson (r : Prayer) : B063.Affix :=
  B063.personal .others (.ling .blessing)
    ⟨.parasmai,.first, if r = .gam then .pl else .sg⟩

def afterAng (r : Prayer) : List String :=
  let n := if r = .gam then B062.Number.pl else .sg
  let ending := (B062.ling .benediction .para .uttama n).sounds.map ItAugment.code
  let stage := B168.processEnding (r.root.toList ++ ['a']) .optative ending
  match stage with
  | 'i' :: 'y' :: x :: xs =>
    let after : B126.Form := if x = 'm' then [.p .m] else [.p .a]
    let y := if B126.glideResidue (.p .y) after = [] then "" else "y"
    B127.realize r.left (.internal .short) (.plain .i) (y ++ String.mk (x :: xs))
  | _ => []

def prayer (r : Prayer) (reg : B063.Register) (wanted attained : List Nat) (goal : Nat) :
    List String :=
  if .finite .ling ∈ B057.benediction wanted attained goal .clause then
    (B063.classes reg (firstPerson r)).flatMap fun cl =>
      let e : B036.Environment :=
        ⟨true, cl == .sarvadhatuka, reg == .vedic, .ling, true⟩
      if B036.blessingMarker e r.root.toList = some .ang then afterAng r else []
  else []

def Prayer.word : Prayer → String
  | .gam => "gamema" | .vid => "videyam" | .shak => "śakeyam" | .ascend => "āruheyam"

-- connects: Panini.Batch.B057 | Panini.Batch.B036 | prayer_iff | The intention and attainment test licenses the special aṅ construction only for an unmet goal.
-- connects: Panini.Batch.B063 | Panini.Batch.B168 | prayer_iff | Only the Vedic sārvadhātuka designation in this blessing series feeds loss of s and replacement of yā.
-- coverage: 3.1.86 | prayer_iff | Four first-person Vedic aṅ examples with the sārvadhātuka reading of clausal benedictive liṅ.
theorem prayer_iff (r : Prayer) (reg : B063.Register) (wanted attained : List Nat)
    (goal : Nat) (w : String) :
    w ∈ prayer r reg wanted attained goal ↔
      goal ∈ wanted ∧ goal ∉ attained ∧ reg = .vedic ∧ w = r.word := by
  have h : ((B063.classes reg (firstPerson r)).flatMap fun cl =>
      if B036.blessingMarker ⟨true,cl == .sarvadhatuka, reg == .vedic, .ling, true⟩
        r.root.toList = some .ang then afterAng r else []) =
      if reg = .vedic then [r.word] else [] := by
    cases r <;> cases reg <;> rfl
  rw [prayer, h]
  by_cases hz : goal ∈ wanted ∧ goal ∉ attained <;>
    cases reg <;> simp [B057.benediction, hz, ← and_assoc]

/-!
## The participant becomes an agent

Present and augmented luṅ, third singular. The inherited proposal is
subject to later restrictions. In particular, 89 removes the inherited
ciṇ, while 63 independently authorizes ciṇ for duh. Both ksa outcomes
of 7.3.73 are kept on the other branch. We include the ordinary passive
of bhid and duh for comparison. The sense of tap is the observance of
austerities. For snu we take the pra example. The user supplies the
lexical reading and a comparison of the sort described in B036.

For the three roots where the inherited marker is blocked, use the
Kāśikā examples and the Nyāsa's śap analysis of the present. We supply
the śap loss after duh and snu, the pre-ciṇ grades and the dhukṣa
allomorph on the retained ksa branch. B187 computes the dental contact
for both the present and the aorist without ksa. The ordinary lopa in
rañj is tested using kit yak and śyan treated as ṅit.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.66.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.104.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.73.htm
-/

open B036 (Verb Comparison Slot)

inductive Use where
  | passive
  | agent (c : Comparison)

abbrev Operation := Option B036.Inherited × B036.Pada

def proposals (r : Verb) (u : Use) (s : Slot) : List Operation :=
  match u with
  | .passive => if r = .duh ∨ r = .bhid then [(some (B036.ordinary s),.atmane)] else []
  | .agent c =>
    let localities := if r ∈ B036.easternPair ∧ s = .present then [false,true] else [false]
    localities.filterMap (fun east => B036.operations r c s east)

def root : Verb → String
  | .bhid => "bhid" | .duh => "duh" | .snu => "snu" | .nam => "nam"
  | .kus => "kuṣ" | .ranj => "rañj" | .tap => "tap"

def duhDental (ending : String) : List String :=
  (B187.forms (B187.verb "duh") ⟨['d','u'],'h',ending.toList⟩).filterMap fun result =>
    match result with
    | 'd' :: 'u' :: 'G' :: 'D' :: rest =>
      if B200.before .velar true true .dh = .g then some ("dugdh" ++ String.mk rest)
      else none
    | _ => none

def yaStem (r : Verb) (a : B035.Affix) : List String :=
  let trace := if a = .yak then B152.Mark.kit else .ngit
  let stems := if r = .ranj then B152.stems "ranj" (.other 'y' trace) else [root r]
  stems.map (· ++ B035.body a)

def presentWords (r : Verb) (o : Operation) : List String :=
  let ending := match o.2 with
    | .atmane => (B061.middle .lat .praSg).text
    | .parasmai => (B061.basic .parasmai .praSg).text
  match o.1 with
  | some .yak => (yaStem r .yak).map (· ++ ending)
  | some .syan => (yaStem r .shyan).map (· ++ ending)
  | none =>
    match r with
    | .nam => [root r ++ B035.body .shap ++ ending]
    | .snu => ["pra" ++ root r ++ ending]
    | .duh => duhDental ending
    | _ => []
  | _ => []

def grade : Verb → Option String
  | .bhid => some "bhed" | .duh => some "doh"
  | .kus => some "koṣ" | .ranj => some "rañj"
  | _ => none

def otherDuh (ta : String) : List String :=
  if B034.initialReplacement (.plain [.d,.u,.h] false) = .ksa then
    (B174.ksa "duh" ⟨.atmane,ta⟩).flatMap fun ks =>
      if ks = "" then (duhDental ta).map ("a" ++ ·) else ["adhukṣa" ++ ta]
  else []

def aoristWords (r : Verb) (u : Use) (o : Operation) : List String :=
  let use := match u with | .passive => B035.PastUse.karma | .agent _ => .karmaKartari
  if o.2 ≠ .atmane then [] else
    (grade r).toList.flatMap fun b =>
      (B035.cli (root r) .ordinary (.lungTa use)).flatMap fun step =>
        let ta := (B062.secondary .atma .prathama .sg).map ItAugment.code
        match step, ta with
        | .cin, ['t','a'] =>
          if o.1 = some .cin ∨ r = .duh then
            B156.derive (.cin ("a" ++ b)) ⟨'t',"a",.ngit,true⟩
          else []
        | .other, _ => if r = .duh then otherDuh (String.mk ta) else []
        | _, _ => []

def words (r : Verb) (u : Use) (s : Slot) : List String :=
  (proposals r u s).flatMap fun op => match s with
    | .present => presentWords r op
    | .aoristThirdSingular => aoristWords r u op

def supported (r : Verb) (s : Slot) : Bool :=
  s == .present || (grade r).isSome

def account (r : Verb) (s : Slot) : List String :=
  match s, r with
  | .present, .bhid => ["bhidyate"]
  | .present, .duh => ["dugdhe"]
  | .present, .snu => ["prasnute"]
  | .present, .nam => ["namate"]
  | .present, .tap => ["tapyate"]
  | .present, .kus => ["kuṣyate","kuṣyati"]
  | .present, .ranj => ["rajyate","rajyati"]
  | .aoristThirdSingular, .bhid => ["abhedi"]
  | .aoristThirdSingular, .duh => ["adohi","adhukṣata","adugdha"]
  | .aoristThirdSingular, .kus => ["akoṣi"]
  | .aoristThirdSingular, .ranj => ["arañji"]
  | _, _ => []

-- connects: Panini.Batch.B036 | Panini.Batch.B061 | agent_words | Both eastern present alternatives are preserved and each personal ending stays with the appropriate marker.
-- connects: Panini.Batch.B036 | Panini.Batch.B152 | agent_words | On rañj the present variants converge on the same nasal-less stem before divergent endings.
-- connects: Panini.Batch.B035 | Panini.Batch.B156 | agent_words | In this aorist sample ciṇ deletes ta, while a surviving alternate analysis keeps ta.
-- coverage: 3.1.87 | agent_words | The matching former patient of bhid receives present yak and aorist ciṇ, both with middle morphology.
-- coverage: 3.1.88 | agent_words | Tap uses the direct object tapas instead of the matched-event test and gives tapyate.
-- coverage: 3.1.89 | agent_words | Duh, pra-snu and nam retain middle present forms without inherited yak. Duh also has a separate aorist option.
-- coverage: 3.1.90 | agent_words | Kuṣ and rañj have two present alternatives but no corresponding eastern aorist.
theorem agent_words (r : Verb) (c : Comparison) (s : Slot) :
    words r (.agent c) s = if B036.transfer r c then account r s else [] := by
  cases ht : B036.transfer r c <;>
    simp only [words, proposals, B036.operations, ht, ↓reduceIte] <;>
    cases r <;> cases s <;> rfl

def license (r : Verb) (c : Comparison) : Prop :=
  if r = .tap then c.directObject = some .tapas
  else c.priorRole = .patient ∧ c.prior.participant = c.now.participant ∧
    c.prior.effect = c.now.effect

theorem transfer_iff (r : Verb) (c : Comparison) :
    B036.transfer r c = true ↔ license r c := by
  obtain ⟨role,⟨x,i⟩,⟨y,j⟩,o⟩ := c
  by_cases h : r = .tap <;> simp [B036.transfer, h, license]

theorem offers_iff (r : Verb) (c : Comparison) (s : Slot) :
    words r (.agent c) s ≠ [] ↔ license r c ∧ supported r s = true := by
  rw [agent_words, ← transfer_iff]
  cases B036.transfer r c <;> cases r <;> cases s <;> decide

theorem two_iff (r : Verb) (c : Comparison) (s : Slot) :
    (words r (.agent c) s).length = 2 ↔
      license r c ∧ s = .present ∧ (r = .kus ∨ r = .ranj) := by
  rw [agent_words, ← transfer_iff]
  cases B036.transfer r c <;> cases r <;> cases s <;> decide

-- connects: Panini.Batch.B036 | Panini.Batch.B035 | independent_cin | Removal of inherited ciṇ does not remove the separate optional prescription for duh.
-- connects: Panini.Batch.B174 | Panini.Batch.B187 | independent_cin | Ksa loss on the other branch exposes the dental ta to the same final h as in the present.
-- coverage: 3.1.63 | independent_cin | Karma-kartṛ duh has an independent ciṇ alternative, compared with obligatory ciṇ in the ordinary passive.
-- coverage: 7.3.73 | independent_cin | Both ksa retention and loss are realized before middle ta in the non-ciṇ path of duh.
theorem independent_cin (c : Comparison) (h : license .duh c) :
    proposals .duh (.agent c) .aoristThirdSingular = [(none,.atmane)] ∧
    words .duh (.agent c) .aoristThirdSingular = ["adohi","adhukṣata","adugdha"] ∧
    words .duh .passive .aoristThirdSingular = ["adohi"] ∧
    words .duh (.agent c) .present = ["dugdhe"] ∧
    words .duh .passive .present = ["duhyate"] := by
  have ht := (transfer_iff ..).mpr h
  rw [agent_words, agent_words, if_pos ht, if_pos ht]
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  simp [proposals, B036.operations, ht, B036.blocked]

/-- A surface word alone can be inconclusive. The only independent
passives sampled are bhid and duh. -/
theorem ambiguous_iff (r : Verb) (s : Slot) (c : Comparison) (w : String) :
    w ∈ words r .passive s ∧ w ∈ words r (.agent c) s ↔ license r c ∧
      ((r = .bhid ∧ w = (if s = .present then "bhidyate" else "abhedi")) ∨
       (r = .duh ∧ s = .aoristThirdSingular ∧ w = "adohi")) := by
  rw [agent_words, ← transfer_iff]
  have direct : words r .passive s =
      if r = .bhid then account r s else if r = .duh then
        [if s = .present then "duhyate" else "adohi"] else [] := by
    cases r <;> cases s <;> rfl
  rw [direct]
  cases B036.transfer r c <;> cases s <;> cases r <;> simp [account] <;>
    intro hw <;> simp [hw]

example (x : Nat) :
    words .bhid (.agent ⟨.tool, ⟨x,.split⟩, ⟨x,.split⟩, none⟩) .present = [] ∧
    words .tap (.agent ⟨.patient, ⟨x,.pain⟩, ⟨x,.attain⟩,some .tapas⟩) .present =
      ["tapyate"] ∧
    words .tap (.agent ⟨.patient, ⟨x,.heat⟩, ⟨x,.heat⟩,some .gold⟩) .present = [] := by
  simp [agent_words, B036.transfer, account]

/-!
## One pot, one maker

We compare unprefixed kṛ with a created object kumbha, in the ordinary
maker reading of Upapada. The active has an understood third singular
agent with the result for another. The passive also has one pot. In the
kṛtya construction the expressed object controls nominative masculine
singular agreement. The maker is a masculine singular noun, not a
finite predicate. We display an independent phrase or a compound, not
a syntax tree for a complete sentence. Each construction represents
a possible choice of what is to be conveyed about the same event.

The recorded paraphrase case belongs to the prior analysis. We calculate
anew the surface case of the participant in each output. The action has
one event identifier, and the participant has its own governor identifier.
Only the role in this event licenses the maker compound. A locative
surface case can never create a link missing from the input.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.79.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.28.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.120.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.124.htm
-/

open B036 (Affix)

structure Pot where
  event : Nat
  governor : Nat
  relation : B036.Role
  paraphrase : B036.CaseForm
  deriving Repr

def Pot.noun (q : Pot) : Upapada.Participant :=
  let n := match q.relation with
    | .patient => B039.Nominal.object "kumbha" .created
    | .tool => .instrument "kumbha" | .location => .place "kumbha"
  ⟨q.governor,n,q.paraphrase⟩

def Pot.request (q : Pot) : Upapada.Query := ⟨q.event,.maker {},.derived⟩

def linked (q : Pot) : Prop := q.event = q.governor ∧ q.relation = .patient

instance (q : Pot) : Decidable (linked q) := by unfold linked; infer_instance

def inflect (stem : String) (c : B063.Case) : List String :=
  ((Paradigm.derive? stem .masc c 1).getD [])

def maker (q : Pot) : List String :=
  (Upapada.generate q.request q.noun).flatMap fun c =>
    if c.offer.choice = .defaultAn then
      c.offer.stem.toList.flatMap fun w => inflect w .nom
    else []

-- connects: Panini.Derivation.Upapada | Panini.Grammar.Paradigm | maker_eq | Event matching and the actual upapada feed the nominative of the resulting aṇ compound.
-- coverage: 3.1.92 | maker_eq | Only the pot as object of this event gives kumbhakāraḥ. The paraphrase case cannot supply the missing relation.
theorem maker_eq (q : Pot) : maker q = if linked q then ["kumbhakāraḥ"] else [] := by
  have he : Upapada.eligible q.request q.noun ↔ linked q := by
    obtain ⟨e,g,r,c⟩ := q
    cases r <;> simp [Upapada.eligible, linked, Pot.request, Pot.noun, Upapada.roleOf]
  rw [maker, Upapada.generate_eq]
  by_cases h : linked q
  · rw [if_pos (he.mpr h), if_pos h]
    obtain ⟨e,g,r,c⟩ := q
    obtain ⟨_,hr⟩ := h
    change r = .patient at hr
    subst r
    rfl
  · rw [if_neg (mt he.mp h), if_neg h]
    rfl

def strong : String := "k" ++ B174.guna 'ṛ'

def finiteHead (a : Affix) : List String :=
  let use := if a = .tip then B035.StemUse.kartari else .karma
  (B035.vikarana .tanadi "kṛ" none .ordinary (.sarva use)).filterMap fun t =>
    match a,t.sign with
    | .tip,.u => some (strong ++ B174.guna 'u' ++ (B061.basic .parasmai .praSg).text)
    | .ta,.yak => some (B178.rStem ["k"] .yak ++ B035.body .yak ++
        (B061.middle .lat .praSg).text)
    | _,_ => none

/-- Distinguish the two marker histories even though the word is
unaccented. Anīyar undergoes ṇatva inside the same pada. For the two
surviving ya formations use the marker-sensitive stems from Krtya. -/
def obligationStem (a : Affix) : Option String :=
  match a with
  | .tavyat | .tavya => some (strong ++ a.residue)
  | .aniyar =>
    let left := strong ++ "a"
    some (left ++ (if Integration.Retroflex.nasalAfter left = 'R' then "ṇ" else "n") ++ "īya")
  | _ => (Krtya.asYa a).map (Krtya.finish .kr)

def obligation (b : B036.Base) (a : Affix) : List String :=
  if a ∈ Krtya.menu b .kr then
    (obligationStem a).toList.flatMap fun stem =>
      if .object ∈ B061.readings ⟨"kṛ",some 0,.other,false⟩ (.krtya stem) then
        inflect stem .nom
      else []
  else []

abbrev Phrase := List String

def paired (c : B063.Case) (hs : List String) : List Phrase :=
  (inflect "kumbha" c).flatMap fun w => hs.map fun h => [w,h]

/-- Non-tiṅ and kṛtya classifications govern which later decisions can
be made. The plain aṇ branch goes to the compound procedure. -/
def phrases (b : B036.Base) (q : Pot) (a : Affix) : List Phrase :=
  if B036.attach b a = some (Krtya.code .kr,a) then
    if B036.krtya b a then
      if linked q then paired .nom (obligation b a) else []
    else if B036.krt b a then
      if a = .an then (maker q).map (fun w => [w]) else []
    else if linked q then paired (if a = .tip then .acc else .nom) (finiteHead a)
    else []
  else []

def reading : Affix → List Phrase
  | .tip => [["kumbham","karoti"]]
  | .ta => [["kumbhaḥ","kriyate"]]
  | .an => [["kumbhakāraḥ"]]
  | .tavyat | .tavya => [["kumbhaḥ","kartavyaḥ"]]
  | .aniyar => [["kumbhaḥ","karaṇīyaḥ"]]
  | .kyap => [["kumbhaḥ","kṛtyaḥ"]]
  | .nyat => [["kumbhaḥ","kāryaḥ"]]
  | _ => []

-- connects: Panini.Batch.B036 | Panini.Batch.B035 | readings_eq | The finite branch selects agent u or passive yak while the nominal branches go through separate kṛt procedures.
-- connects: Panini.Derivation.Krtya | Panini.Batch.B061 | readings_eq | The surviving kṛtyas take the object reading and agree with the same masculine singular kumbha.
-- connects: Panini.Derivation.Krtya | Panini.Derivation.Upapada | readings_eq | With a single shared root and pot analysis the procedure distinguishes agreement, independent finite government and obligatory composition.
-- coverage: 3.1.91 | readings_eq | The whole pot-making family requires an actual dhātu input matching kṛ.
-- coverage: 3.1.93 | readings_eq | Tiṅ tip and ta permit finite clauses, while non-tiṅ kṛt directs aṇ and the kṛtyas to nominal branches.
-- coverage: 3.1.94 | readings_eq | Outside striyām the unlike tavya and anīyar residues coexist with the later ya forms. The provisional yat is blocked.
-- coverage: 3.1.95 | readings_eq | Kṛtya designation enables object agreement for the retained kṛtyas, excluding the agentive aṇ construction.
-- coverage: 3.1.96 | readings_eq | Tavyat, tavya and anīyar give two different unaccented masculine singular predicates.
theorem readings_eq (b : B036.Base) (q : Pot) (a : Affix) :
    phrases b q a = if b = Krtya.base .kr ∧ linked q then reading a else [] := by
  by_cases hb : b = Krtya.base .kr
  · subst b
    by_cases h : linked q
    · simp only [phrases, maker_eq, h, ↓reduceIte, and_true]
      cases a <;> rfl
    · simp [phrases, maker_eq, h]
  · have bad : B036.attach b a ≠ some (Krtya.code .kr,a) :=
      fun ha => hb ((B036.attach_iff ..).mp ha).1
    simp [phrases, bad, hb]

def choices : List Affix :=
  [.sap,.tavyat,.tavya,.aniyar,.yat,.kyap,.nyat,.nvul,.trc,.an,.tip,.ta]

def recover (b : B036.Base) (q : Pot) (p : Phrase) : List Affix :=
  choices.filter fun a => decide (p ∈ phrases b q a)

/-- The search tests the entire B036.Affix inventory. Absence from this
particular set of constructions says nothing about ṇvul or tṛc in other
agent-noun derivations. -/
theorem recover_iff (b : B036.Base) (q : Pot) (p : Phrase) (a : Affix) :
    a ∈ recover b q p ↔ b = Krtya.base .kr ∧ linked q ∧ p ∈ reading a := by
  have ha : a ∈ choices := by cases a <;> decide
  simp [recover, ha, readings_eq, ← and_assoc]

def alternatives (a : Affix) : List Affix :=
  if a = .tavyat ∨ a = .tavya then [.tavyat,.tavya] else [a]

private theorem inventory (a : Affix) :
    ∀ p ∈ reading a, (choices.filter fun x => decide (p ∈ reading x)) = alternatives a := by
  cases a <;> simp only [reading, List.mem_singleton, List.not_mem_nil, forall_eq,
    false_implies, implies_true] <;> decide

/-- Reanalysis of any generated phrase returns its precise technical
sources. The two tavya citations are the only ambiguity in this family. -/
theorem recover_exact {b : B036.Base} {q : Pot} {a : Affix} {p : Phrase}
    (h : p ∈ phrases b q a) : recover b q p = alternatives a := by
  rw [readings_eq] at h
  split at h
  · rename_i good
    unfold recover
    simp only [readings_eq, good, ↓reduceIte]
    exact inventory a p h
  · contradiction

theorem size_two_iff (b : B036.Base) (q : Pot) (p : Phrase) :
    (recover b q p).length = 2 ↔
      b = Krtya.base .kr ∧ linked q ∧ p = ["kumbhaḥ","kartavyaḥ"] := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil (l := recover b q p)
      (by intro he; simp [he] at h)
    have hh := (List.mem_filter.mp ha).2
    rw [decide_eq_true_eq] at hh
    rw [recover_exact hh, alternatives] at h
    obtain ⟨e,l,x⟩ := (recover_iff ..).mp ha
    refine ⟨e,l,?_⟩
    split at h
    · rename_i ha
      rcases ha with rfl | rfl <;> exact List.mem_singleton.mp x
    · simp at h
  · rintro ⟨rfl,l,rfl⟩
    have good : ["kumbhaḥ","kartavyaḥ"] ∈ phrases (Krtya.base .kr) q .tavya := by
      rw [readings_eq, if_pos ⟨rfl,l⟩]
      exact List.mem_cons_self
    rw [recover_exact good]
    rfl

example : recover (Krtya.base .kr) ⟨1,1,.patient,.accusative⟩ ["kumbhakāraḥ"] = [.an] ∧
    recover (Krtya.base .kr) ⟨1,1,.location,.locative⟩ ["kumbhakāraḥ"] = [] ∧
    recover (Krtya.base .kr) ⟨1,2,.patient,.locative⟩ ["kumbhakāraḥ"] = [] ∧
    recover (.nominal (Krtya.code .kr)) ⟨1,1,.patient,.accusative⟩ ["kumbham","karoti"] = [] := by
  decide

example : recover (Krtya.base .kr) ⟨1,1,.patient,.accusative⟩ ["kumbhaḥ","karoti"] = [] ∧
    recover (Krtya.base .kr) ⟨1,1,.patient,.accusative⟩ ["kumbham","kriyate"] = [] ∧
    recover (Krtya.base .kr) ⟨1,1,.patient,.accusative⟩ ["kumbhaḥ","kāryaḥ"] = [.nyat] ∧
    recover (Krtya.base .kr) ⟨1,1,.patient,.accusative⟩ ["kumbhaḥ","kartavyaḥ"] =
      [.tavyat,.tavya] := by decide

end Panini.Derivation.VerbalDomains
