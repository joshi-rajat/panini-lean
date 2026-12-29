import Panini.RuleExact

/-!
# For the sake of the dvidaṇḍi forms, 5.4.128

The text of the rule admits an ablative parsing, as in the project's
pada index. We follow the dative of purpose in the Kāśikā and Nyāsa.
The listed words are already the results. No second ic is to be added
to them. The rule picks out conventional uses of the whole words.
This is why dvi plus daṇḍa describing a hall fails, even though the
same two members describing a blow succeed.

* Catalogue and illustrations in the Puṣpā Kāśikā
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
* Nyāsa, Bālamanoramā and Tattvabodhinī
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.128.htm
* Padamañjarī on the construction and the point of recognizing ic
  https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/पञ्चमोऽध्यायः/चतुर्थः_पादः

The input is a compound analysis before the exceptional ayac choice and
the sound changes of these fixed words. The two members are lexemes,
so the last constructor of each type covers every other lexeme.
The outer context must be empty. We take the bahuvrīhi section with
the two mayūravyaṃsakādi tatpuruṣas identified by the commentary.
The output records ic as the samāsānta, the unaccented catalogue word,
its avyayībhāva designation and whether ic disappears. Pratyayalakṣaṇa
preserves the designation even in the two bāhu cases. This designation
follows here from the special nipātana discussion. No reciprocal action
or repetition of a noun is imported from 5.4.127.
-/

namespace Panini.Certified.FinalMembers

inductive First where
  | dvi | ubha | eka | prohya | adhya | samana | nikucya | samhata | other
  deriving DecidableEq

inductive Last where
  | danda | musala | anjali | karna | danta | hasta | pani | bahu
  | pada | shortPada | puccha | other
  deriving DecidableEq

inductive Kind where
  | bahuvrihi | mayuraTatpurusa | otherTatpurusa | other
  deriving DecidableEq

structure Pair where
  left : First
  right : Last
  deriving DecidableEq

inductive Designation where
  | avyayibhava | bahuvrihi | tatpurusa | other
  deriving DecidableEq

structure Product where
  form : String
  suffix : String
  lopa : Bool
  ayac : Bool
  designation : Designation
  deriving DecidableEq

/-- The named list used in the specification. The associated class
belongs to the input. In particular an arbitrary tatpuruṣa cannot use an
entry solely because it has the right last member. -/
structure Entry where
  pair : Pair
  kind : Kind
  result : Product
  deriving DecidableEq

def item (a : First) (b : Last) (w : String) (ayac := false)
    (lopa := false) (k := Kind.bahuvrihi) : Entry :=
  ⟨⟨a,b⟩, k, ⟨w,"ic",lopa,ayac,.avyayibhava⟩⟩

def catalogue : List Entry :=
  [item .dvi .danda "dvidaṇḍi",
   item .dvi .musala "dvimusali",
   item .ubha .anjali "ubhāñjali",
   item .ubha .anjali "ubhayāñjali" true,
   item .ubha .karna "ubhākarṇi",
   item .ubha .karna "ubhayākarṇi" true,
   item .ubha .danta "ubhādanti",
   item .ubha .danta "ubhayādanti" true,
   item .ubha .hasta "ubhāhasti",
   item .ubha .hasta "ubhayāhasti" true,
   item .ubha .pani "ubhāpāṇi",
   item .ubha .pani "ubhayāpāṇi" true,
   item .ubha .bahu "ubhābāhu" false true,
   item .ubha .bahu "ubhayābāhu" true true,
   item .eka .pada "ekapadi",
   item .prohya .pada "prohyapadi" (k := .mayuraTatpurusa),
   item .adhya .shortPada "āḍhyapadi",
   item .samana .pada "sapadi",
   item .nikucya .karna "nikucyakarṇi" (k := .mayuraTatpurusa),
   item .samhata .puccha "saṃhatapucchi"]

/-! ## Constructing the words from their members -/

def front : First → String
  | .dvi => "dvi" | .ubha => "ubha" | .eka => "eka" | .prohya => "prohya"
  | .adhya => "āḍhya" | .samana => "samāna" | .nikucya => "nikucya"
  | .samhata => "saṃhata" | .other => ""

def back : Last → String
  | .danda => "daṇḍa" | .musala => "musala" | .anjali => "añjali"
  | .karna => "karṇa" | .danta => "danta" | .hasta => "hasta"
  | .pani => "pāṇi" | .bahu => "bāhu" | .pada => "pāda"
  | .shortPada => "pada" | .puccha => "puccha" | .other => ""

def firstPart (f : First) (ayac : Bool) :=
  match f with
  | .ubha => (front f).dropRight 1 ++ (if ayac then "ayā" else "ā")
  | .samana => "sa"
  | _ => front f

/-- Only the junctions of this list. Long ā contracts with the a
of añjali. Final a or i gives way to the visible i. In the short
catalogue spellings pāda contributes pad. -/
def realize (p : Pair) (ayac : Bool) : Product :=
  let stem := match p.right with
    | .pada => "pada"
    | .anjali => (back p.right).drop 1
    | _ => back p.right
  let lost := p.right == .bahu
  let right := if lost then stem else stem.dropRight 1 ++ "i"
  ⟨firstPart p.left ayac ++ right,"ic",lost,ayac,.avyayibhava⟩

def channel (p : Pair) : Kind :=
  if p.left == .prohya || p.left == .nikucya then .mayuraTatpurusa else .bahuvrihi

def build (p : Pair) : List Product :=
  let allowed := match p.left with
    | .dvi => [.danda,.musala].contains p.right
    | .ubha => [.anjali,.karna,.danta,.hasta,.pani,.bahu].contains p.right
    | .eka | .prohya | .samana => p.right == .pada
    | .adhya => p.right == .shortPada
    | .nikucya => p.right == .karna
    | .samhata => p.right == .puccha
    | .other => false
  if !allowed then []
  else if p.left == .ubha then [realize p false,realize p true]
  else [realize p false]

/-- The independent inventory checks every member and every other pairing,
including the pre-suffix compound analysis, the two ayac branches, ic
elision, the designation and the actual spelling. -/
theorem rebuild (p : Pair) :
    (build p).map (fun r => Entry.mk p (channel p) r) =
      catalogue.filter (fun e => e.pair == p) := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide


theorem catalogue_iff (p : Pair) (k : Kind) (r : Product) :
    Entry.mk p k r ∈ catalogue ↔ k = channel p ∧ r ∈ build p := by
  have h := congrArg (fun xs => Entry.mk p k r ∈ xs) (rebuild p)
  change (Entry.mk p k r ∈ (build p).map (fun t => Entry.mk p (channel p) t)) =
    (Entry.mk p k r ∈ catalogue.filter (fun e => e.pair == p)) at h
  simp [eq_comm (a := channel p)] at h
  exact h.symm.trans and_comm


/-! ## Interpreting a traditional use

The Kāśikā's restriction to a familiar sense is an additional test on
the *combination* of adverb, manner and action. The example sentences
in the commentaries do not purport to exhaust the verbs one can use.
We therefore check independent usage, retaining the explicit structural
requirements even in the presence of a matching string. A citation
consists of ordinary words, with an independent analysis of the parts
involved in the event. It supplies neither a segmentation into compound
members nor a suffix, class, choice of ayac or judgment of grammaticality.

Both query and observations give the predicate in the same normalized
citation form. The units of the clause are the manner adverb followed
by its predicate group, with sandhi undone, irrelevant participants and
inflectional variation abstracted away. For example all ordinary blows
here have normalized predicate praharati. Use the relevant contextual
sense, including objects when these distinguish the use. The source
must supply actual examples, not sentences generated by this program.
Additional evidence can only extend the observed uses of the closed list.
Completeness for a speech community depends on complete evidence for the
sense in question. With no positive evidence one gets a separate answer
from structural exclusion.
-/

inductive Manner where
  | means (part : Last) (count : Nat)
  | prior (action : String) (part : Last) (count : Nat)
  | level (part : Last) (count : Nat)
  | posture (part : Last)
  | drawnIn (part : Last)
  | property (bearer : String)
  | time
  | other
  deriving DecidableEq

structure Citation where
  utterance : List String
  reading : Manner

structure Input where
  pair : Pair
  kind : Kind
  earlier : List String
  manner : Manner
  predicate : List String
  additional : List Citation

/-- In dvi the two implements participate in the blow. In the two
exceptional tatpuruṣas there is an anterior act involving the named
parts. The remaining relations distinguish acting with both parts, use
of one foot, movement with level feet, a posture and a contracted tail
from simply possessing the things named. -/
def framed (x : Input) : Bool :=
  let b := x.pair.right
  match x.pair.left with
  | .dvi => x.manner == .means b 2 && x.predicate == ["praharati"]
  | .ubha => x.manner == .means b 2 ||
      (b == .anjali && x.manner == .prior "baddhvā" b 2)
  | .eka => x.manner == .means b 1
  | .prohya => x.manner == .prior "prohya" b 2 || x.manner == .prior "prohya" b 1
  | .nikucya => x.manner == .prior "nikucya" b 2
  | .samana => x.manner == .level b 2
  | .adhya => x.manner == .posture b
  | .samhata => x.manner == .drawnIn b
  | .other => false

def Interpretation (x : Input) : Prop :=
  let b := x.pair.right
  (x.manner = .means b 2 ∧
    (x.pair.left = .ubha ∨ (x.pair.left = .dvi ∧ x.predicate = ["praharati"]))) ∨
  (x.manner = .means b 1 ∧ x.pair.left = .eka) ∨
  (x.pair.left = .ubha ∧ b = .anjali ∧ x.manner = .prior "baddhvā" b 2) ∨
  (x.manner = .prior "nikucya" b 2 ∧ x.pair.left = .nikucya) ∨
  ((x.manner = .prior "prohya" b 2 ∨ x.manner = .prior "prohya" b 1) ∧
    x.pair.left = .prohya) ∨
  (x.manner = .level b 2 ∧ x.pair.left = .samana) ∨
  (x.manner = .posture b ∧ x.pair.left = .adhya) ∨
  (x.manner = .drawnIn b ∧ x.pair.left = .samhata)

theorem framed_iff (x : Input) : framed x = true ↔ Interpretation x := by
  cases h : x.pair.left <;> simp [framed,Interpretation,h]

/-!
### Evidence and textual choices

* The first four examples are the Kāśikā's. Its catalogue says prohyapadi
  while its elephant example reads prohyapādi. We accept that quotation
  as evidence for the entry, preserving the short catalogue output. This
  is an editorial correspondence, not optional lengthening in speech.
  We retain sapadi over the sapati of the Sanskrit Documents transcription.
* Bālamanoramā gives the striking use of hasta and explains why the
  alternate forms of ubha are possible, even though the usual ayac
  would be necessary. Prasāda supplies the drinking and hearing uses
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/prakriyA-kaumudI/prasAdaH/03/
* Further attestations for the paired organs, standing, the seated uses
  and the dog running come from Nārāyaṇa Bhaṭṭa's Prakriyāsarvasva
  at https://akshara.ru/sutraani/5/4/128 under प्रक्रियासर्वस्व.
  In the speaking example the añjali gesture is made twice. In the
  seated prohya example one foot is raised, in contrast to the pair
  in the elephant example. We normalize āḍhaca with āste to the
  catalogue's āḍhya, comparing the same corruption in Prasāda.
  We use the Petersburg dictionary's pada analysis for that entry
  https://akshara.ru/kosha/w/AQyapadi . Nothing here asserts a
  particular physical interpretation beyond the conventional seated
  posture. The quoted ācyapadi variant has a different analysis.
* For ekapadi and sapadi with a verb of going we use the explicit
  paraphrases in the Ḍhuṇḍikā on the parallel Haima group
  https://www.jainqq.org/pagetext/Siddha_Hemchandra_Shabdanushasane_Agyat_kartuka_Dhundika_Part_07/004232/248 .
  These are evidence of the uses, not a replacement for the Kāśikā's
  catalogue. Temporal 'immediately' by itself is no evidence of this
  particular construction. Compare Pañcagranthī on the same words
  https://jainqq.org/pagetext/Panchgranthi_Vyakaranam/004311/174 .
* The alternate list in the English translation at the Akshara link
  includes antevāsi. Other lists give proṣṭhapadi, and Prasāda has
  saṃhitapucchi with multiple tails. We do not merge these with the
  twenty forms of the selected text.
-/

def attestations : List Citation :=
  [⟨["dvidaṇḍi","praharati"],.means .danda 2⟩,
   ⟨["dvimusali","praharati"],.means .musala 2⟩,
   ⟨["nikucyakarṇi","dhāvati"],.prior "nikucya" .karna 2⟩,
   ⟨["prohyapādi","hastinaṃ","vāhayati"],.prior "prohya" .pada 2⟩,
   ⟨["ubhāhasti","praharati"],.means .hasta 2⟩,
   ⟨["ubhāñjali","pibati"],.means .anjali 2⟩,
   ⟨["ubhākarṇi","śṛṇoti"],.means .karna 2⟩,
   ⟨["ubhāñjali","vadanti"],.prior "baddhvā" .anjali 2⟩,
   ⟨["ubhāpāṇi","gṛhṇāti"],.means .pani 2⟩,
   ⟨["ubhāhasti","dadāti"],.means .hasta 2⟩,
   ⟨["ubhādanti","hanti","dantī"],.means .danta 2⟩,
   ⟨["ubhābāhu","yudhyante"],.means .bahu 2⟩,
   ⟨["ubhayābāhu","yudhyante"],.means .bahu 2⟩,
   ⟨["saṃhatapucchi","dhāvati","śvā"],.drawnIn .puccha⟩,
   ⟨["ekapadi","tiṣṭhati"],.means .pada 1⟩,
   ⟨["āḍhacapadi","āste"],.posture .shortPada⟩,
   ⟨["prohyapadi","āste"],.prior "prohya" .pada 1⟩,
   ⟨["ekapadi","gacchati"],.means .pada 1⟩,
   ⟨["sapadi","gacchati"],.level .pada 2⟩]


/-- Only the two actual quotations have special spellings. -/
def occurrence (words : List String) (p : List String) (form : String) : Bool :=
  words == form :: p ||
    (words == ["prohyapādi","hastinaṃ","vāhayati"] &&
      p == ["hastinaṃ","vāhayati"] && form == "prohyapadi") ||
    (words == ["āḍhacapadi","āste"] && p == ["āste"] && form == "āḍhyapadi")

def quotedAs (observed printed : String) (p : List String) : Prop :=
  observed = printed ∨
  (observed = "prohyapādi" ∧ p = ["hastinaṃ","vāhayati"] ∧ printed = "prohyapadi") ∨
  (observed = "āḍhacapadi" ∧ p = ["āste"] ∧ printed = "āḍhyapadi")

theorem occurrence_iff (words p : List String) (form : String) :
    occurrence words p form = true ↔
    ∃ w, words = w :: p ∧ quotedAs w form p := by
  cases words with
  | nil => simp [occurrence]
  | cons w rest =>
    by_cases e : rest = p
    · subst rest
      simp [occurrence,quotedAs,or_assoc,and_assoc]
    · simp [occurrence, e]
      constructor <;> exact fun _ a b _ => e (a.trans b.symm)

/-- A conventional example in either realization of ubha warrants
the underlying use. The independently optional ayac then yields both
forms for that use. -/
def observed (x : Input) : Bool :=
  (attestations ++ x.additional).any fun c =>
    c.reading == x.manner && (build x.pair).any fun r =>
      occurrence c.utterance x.predicate r.form

def Warrant (x : Input) : Prop :=
  ∃ c ∈ attestations ++ x.additional, c.reading = x.manner ∧
    ∃ r, Entry.mk x.pair x.kind r ∈ catalogue ∧
      ∃ w, c.utterance = w :: x.predicate ∧ quotedAs w r.form x.predicate

theorem observed_iff (x : Input) (h : x.kind = channel x.pair) :
    observed x = true ↔ Warrant x := by
  simp only [observed, Warrant, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    occurrence_iff, catalogue_iff, h, true_and]

def inScope (x : Input) :=
  x.earlier.isEmpty && x.kind == channel x.pair && !x.predicate.isEmpty &&
    framed x && !(build x.pair).isEmpty

inductive Verdict where
  | excluded
  | unattested
  | alternatives (forms : List Product)
  deriving DecidableEq

def assess (x : Input) : Verdict :=
  if inScope x then
    if observed x then .alternatives (build x.pair) else .unattested
  else .excluded

structure Query where
  input : Input
  proposed : Product

def run (q : Query) : Bool :=
  match assess q.input with
  | .alternatives forms => forms.contains q.proposed
  | _ => false

def Rule (q : Query) : Prop :=
  let x := q.input
  x.earlier = [] ∧ x.predicate ≠ [] ∧ Interpretation x ∧
    Entry.mk x.pair x.kind q.proposed ∈ catalogue ∧ Warrant x

theorem accepts_iff (q : Query) :
    run q = true ↔ inScope q.input = true ∧ observed q.input = true ∧
      q.proposed ∈ build q.input.pair := by
  cases a : inScope q.input <;> cases b : observed q.input <;>
    simp [run,assess,a,b]

theorem noCitation (x : Input) :
    assess x = .unattested ↔ inScope x = true ∧ ¬Warrant x := by
  by_cases h : inScope x = true
  · have k : x.kind = channel x.pair := by
      unfold inScope at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact h.1.1.1.2
    simp [assess, h, ← observed_iff x k]
  · simp [assess,h]

def blow : Input :=
  ⟨⟨.dvi,.danda⟩,.bahuvrihi,[],.means .danda 2,["praharati"],[]⟩

def hall : Input := {blow with manner := .property "śālā", predicate := ["śālā"]}

def twoSticks : Product := ⟨"dvidaṇḍi","ic",false,false,.avyayibhava⟩

-- coverage: 5.4.128 | exactDvidandi | Produce the twenty Puṣpā dvidaṇḍi forms in their witnessed adverbial uses, including the two tatpuruṣas, optional ayac and bāhu elision.
-- reading: 5.4.128 | exactDvidandi | Kāśikā and Nyāsa on conventional whole words, Bālamanoramā on lengthening and ayac. The short catalogue entry represents the long prohyapādi quotation. | Compound type and members before ayac, action and roles, normalized conventional citations including the stated editorial realignments, proposed form and affix history. | https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/04/
theorem exactDvidandi : RuleExact "5.4.128" run Rule := by
  refine ⟨?_, ⟨⟨blow,twoSticks⟩,by decide⟩, ⟨⟨hall,twoSticks⟩,by decide⟩⟩
  intro q
  rw [accepts_iff]
  by_cases k : q.input.kind = channel q.input.pair
  · cases h : build q.input.pair <;>
      simp [inScope, Rule, catalogue_iff, framed_iff, observed_iff q.input k, k, h,
        and_assoc, and_left_comm, and_comm]
  · simp [inScope, Rule, catalogue_iff, k]


/-! ## Checks on the entire inventory and on near misses -/

def exercise (e : Entry) (c : Citation) : Query :=
  ⟨⟨e.pair,e.kind,[],c.reading,c.utterance.tail,[]⟩,e.result⟩

/-- Every listed output, including both ayac outcomes for each of the six
parts, has an actual application with the built-in evidence alone. -/
theorem everyForm : ∀ e ∈ catalogue, ∃ c ∈ attestations, run (exercise e c) = true := by
  have h : catalogue.all (fun e => attestations.any (fun c => run (exercise e c))) =
      true := by decide
  simpa only [List.all_eq_true, List.any_eq_true] using h

/-- Elision never removes the suffix history or the resulting designation. -/
theorem provenance (q : Query) (h : run q = true) :
    q.proposed.suffix = "ic" ∧ q.proposed.designation = .avyayibhava ∧
      q.proposed.lopa = (q.input.pair.right == .bahu) := by
  have inv : catalogue.all (fun e => e.result.suffix == "ic" &&
      e.result.designation == .avyayibhava &&
      e.result.lopa == (e.pair.right == .bahu)) = true := by decide
  have mem := ((exactDvidandi.iff_spec q).mp h).2.2.2.1
  have t := List.all_eq_true.mp inv _ mem
  simpa only [Bool.and_eq_true, beq_iff_eq, and_assoc] using t

def elephant : Input :=
  ⟨⟨.prohya,.pada⟩,.mayuraTatpurusa,[],.prior "prohya" .pada 2,
   ["hastinaṃ","vāhayati"],[]⟩

def wrestling : Input :=
  ⟨⟨.ubha,.bahu⟩,.bahuvrihi,[],.means .bahu 2,["yudhyante"],[]⟩

theorem fixedReadings :
    assess elephant = .alternatives [⟨"prohyapadi","ic",false,false,.avyayibhava⟩] ∧
    assess {elephant with kind := .bahuvrihi} = .excluded ∧
    assess {elephant with kind := .otherTatpurusa} = .excluded ∧
    assess wrestling = .alternatives [⟨"ubhābāhu","ic",true,false,.avyayibhava⟩,
      ⟨"ubhayābāhu","ic",true,true,.avyayibhava⟩] ∧
    run ⟨wrestling,⟨"ubhābāhu","ic",false,false,.avyayibhava⟩⟩ = false ∧
    run ⟨wrestling,⟨"ubhābāhu","ic",true,false,.bahuvrihi⟩⟩ = false := by decide

theorem exclusions :
    assess {hall with additional := [⟨["dvidaṇḍi","śālā"],.property "śālā"⟩]} = .excluded ∧
    assess {blow with earlier := ["mahā"]} = .excluded ∧
    assess {blow with manner := .means .danda 1} = .excluded ∧
    assess {blow with pair := ⟨.dvi,.hasta⟩, manner := .means .hasta 2} = .excluded ∧
    assess ⟨⟨.samana,.pada⟩,.bahuvrihi,[],.time,["gacchati"],[]⟩ = .excluded ∧
    run ⟨blow,{twoSticks with form := "dvidaṇḍii"}⟩ = false := by decide

/-- An additional example from the Haima tradition
https://jainqq.org/booktext/Siddh_Hemhandranushasanam_Part_03/034257 .
The use of hasta for drinking is absent from our initial witnesses.
A different interpretation of the same string would not suffice. -/
def drinking : Input :=
  ⟨⟨.ubha,.hasta⟩,.bahuvrihi,[],.means .hasta 2,["pibati"],[]⟩

theorem evidenceMatters :
    assess drinking = .unattested ∧
    assess {drinking with additional := [⟨["ubhāhasti","pibati"],.means .hasta 1⟩]} =
      .unattested ∧
    assess {drinking with additional := [⟨["ubhāhasti","pibati"],.means .hasta 2⟩]} =
      .alternatives [⟨"ubhāhasti","ic",false,false,.avyayibhava⟩,
        ⟨"ubhayāhasti","ic",false,true,.avyayibhava⟩] := by decide

end Panini.Certified.FinalMembers
