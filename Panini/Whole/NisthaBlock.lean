import Panini.Whole.Pass
import Panini.Certified.Tense
import Panini.Certified.ActionRelations
import Panini.Certified.AugmentBans
import Panini.Certified.AugmentChoices
import Panini.Certified.Retention
import Panini.Certified.VerbAlternation
import Panini.Certified.FinalConsonants
import Panini.Certified.Consonants
import Panini.Grammar.Phonemes

/-!
# The niṣṭhā boundary through grade and consonant contact

A closed set of ordinary-language readings. The input proposes an already
analysed kta or ktavatu with its normal ārdhadhātuka status, k marker and
marker-free exponent. We check temporal admission, or the distinct neuter
action construction, before resolving iṭ. Lexical entries, intended sense
and preverb are fixed together below. The beginning reading is the past
first moment signalled by pra. For the denotational contrasts of 19 and
22 we restrict to kta. Other role and agreement tests are upstream. Output
is an unaccented stem before inflection. No prediction for homonyms, other
prefixes, fixed forms of 18, 20–21, 23–24 or the Śaunāga extensions of 17.

Kāśikā and Nyāsa, especially the two prior grounds for 19, and the
connection of the two alternatives for mid to kit suppression in 1.2.19
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.17.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.22.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.19.htm
The general grant, grade, the intervening vowel at d and direct ṣ + t
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.86.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.42.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.41.htm
-/

namespace Panini.Whole.NisthaBlock
open Batch Certified
open B188 (Nistha)

inductive Root where
  | dip | mid | dhrs | sas | kas
  deriving DecidableEq

inductive Reading where
  | shine
  | moisten | action | beginning
  | impudentDhrs | force
  | impudentSas | hurt
  | pain | causePain | dense | scrape
  deriving DecidableEq

def root : Reading → Root
  | .shine => .dip
  | .moisten | .action | .beginning => .mid
  | .impudentDhrs | .force => .dhrs
  | .impudentSas | .hurt => .sas
  | .pain | .causePain | .dense | .scrape => .kas

def left : Reading → List String
  | .beginning => ["pra"]
  | .impudentSas | .hurt => ["vi"]
  | _ => []

def facts : Reading → List AugmentBans.Feature
  | .action => [.action]
  | .beginning => [.initialStage]
  | .impudentDhrs | .impudentSas => [.impudence]
  | .pain => [.painful]
  | .causePain => [.causesPain]
  | .dense => [.impenetrable]
  | _ => []

def host : Root → String
  | .dip => "dīp"
  | .mid => "mid"
  | .dhrs => "dhṛṣ"
  | .sas => "śas"
  | .kas => "kaṣ"

def entry : Root → AugmentBans.Base
  | .sas => .lex "śasu.hurt"
  | .dhrs => .lex "dhṛṣā"
  | r => .lex (host r)

def marks : Root → List String
  | .dip => ["ī"]
  | .mid | .dhrs => ["ñi","ā"]
  | .sas => ["u"]
  | .kas => []

def key : Root → String
  | .dip => "dIp"
  | .mid => "mid"
  | .dhrs => "Dfz"
  | .sas => "Sas"
  | .kas => "kaz"

structure Request where
  reading : Reading
  ending : Nistha
  time : Tense.Calendar
  gender : ActionRelations.Gender := .masc

def sign : Nistha → Tense.Sign
  | .kta => .kta
  | .ktavatu => .ktavatu

def nominal (x : Request) : ActionRelations.Query :=
  let h := host (root x.reading)
  ⟨{key := h, sounds := h, gender := x.gender}, {}, h, .add .kta .ordinary⟩

def admit (x : Request) : Bool :=
  if x.reading = .action then
    x.ending == .kta &&
      ActionRelations.applyOne ActionRelations.neuterKtaTest .kta .ordinary (nominal x)
  else
    (x.ending == .kta || [Root.dip,.mid].contains (root x.reading)) &&
      Tense.nistha {time := x.time, result := .give (sign x.ending)}

def Domain (x : Request) : Prop :=
  if x.reading = .action then x.ending = .kta ∧ x.gender = .neut
  else (x.ending = .kta ∨ root x.reading = .dip ∨ root x.reading = .mid) ∧ Tense.Past x.time

theorem admit_iff (x : Request) : admit x = true ↔ Domain x := by
  by_cases h : x.reading = .action
  · simp [admit,Domain,h,ActionRelations.exactNeuterKta.iff_spec,
      ActionRelations.NeuterKtaReading,ActionRelations.NeuterAction,ActionRelations.Gives,
      ActionRelations.Result,nominal]
  · cases e : x.ending <;>
      simp [admit,Domain,h,e,Tense.exactNistha.iff_spec,Tense.NisthaLaw,sign]

/-! The independent unprefixed ktvā site of śasu in harming. Its u is
a marker. Both proposals are generated before any other changes to śas.
No preverb is a condition on this entry in 7.2.56. -/

def gerund (b : Bool) : AugmentChoices.Query :=
  {root := key .sas, onset := 't', tail := ['v','A'], affix := .ktva,
   markers := ['u'], out := if b then "itvA".toList else "tvA".toList}

def evidence : AugmentBans.Trace :=
  {source := entry .sas, governor := none, host := host .sas, suffix := "tvā",
   proposals := ([false,true].filter fun b => AugmentChoices.uditRun (gerund b)).map fun b =>
    (host .sas).toList ++
      ((Grammar.Phonemes.slpToIAST? (String.mk (gerund b).out)).getD "").toList}

theorem both_gerunds : evidence.proposals = ["śastvā".toList, "śasitvā".toList] := by
  have ok (b : Bool) : AugmentChoices.uditRun (gerund b) = true := by
    rw [AugmentChoices.exactUdit.iff_spec]
    refine ⟨⟨rfl,rfl,by unfold AugmentChoices.Val; cases b <;> decide⟩,rfl,by simp [gerund],?_⟩
    cases b
    · exact .inl rfl
    · exact .inr rfl
  simp only [evidence,List.filter_cons,ok,if_true]
  rfl

def boundary (v : Reading) (e : B188.Nistha) : AugmentBans.Input :=
  {root := entry (root v), host := host (root v), preverbs := left v,
   affix := .krt (if e = .kta then "kta" else "ktavatu"), suffix := "t" ++ e.tail,
   kit := true, markers := marks (root v), features := facts v,
   traces := if root v = .sas then [evidence] else []}

def offer (v : Reading) (e : B188.Nistha) : AugmentChoices.Query :=
  {root := key (root v), onset := 't', tail := e.tail.toList,
   affix := if e = .kta then .kta else .ktavatu,
   out := AugmentBans.affixText (boundary v e) true}

open AugmentBans in
def banAt (v : Reading) (e : B188.Nistha) : Bool :=
  let q := trial (boundary v e)
  run bright q || run variableIt q || run adit q || run hard q

open AugmentBans in
theorem variable_iff (v : Reading) (e : B188.Nistha) :
    run variableIt (trial (boundary v e)) = true ↔ root v = .sas := by
  rw [exactVariableIt.iff_spec,VariableIt]
  have n : AugmentBans.Nistha (boundary v e) := by
    cases e
    · exact .inl rfl
    · exact .inr rfl
  have b : Bare (trial (boundary v e)) := (bare_iff _).mp rfl
  simp only [b, and_true]
  simp only [trial, n, true_and]
  by_cases h : root v = .sas
  · refine iff_of_true ⟨evidence,by simp [boundary,h],?_,?_,?_,?_⟩ h
    · simp [evidence,boundary,h]
    · simp [evidence]
    · rw [both_gerunds]
      exact .head _
    · rw [both_gerunds]
      exact .tail _ (.head _)
  · simp [boundary,h]

open AugmentBans in
theorem ban_iff (v : Reading) (e : B188.Nistha) :
    banAt v e = true ↔ v ≠ .scrape := by
  have n : AugmentBans.Nistha (boundary v e) := by
    cases e
    · exact .inl rfl
    · exact .inr rfl
  have b : Bare (trial (boundary v e)) := (bare_iff _).mp rfl
  simp only [banAt,Bool.or_eq_true,variable_iff,exactBright.iff_spec,exactAdit.iff_spec,
    exactHard.iff_spec,Bright,Adit,Hard,b,n,and_true,true_and]
  simp only [trial,n,true_and]
  cases v <;> simp [boundary,root,entry,host,marks,facts]

open AugmentBans in
theorem positive_iff (v : Reading) (e : B188.Nistha) :
    run bold (trial (boundary v e) true) = true ↔ v = .force ∨ v = .hurt := by
  have n : AugmentBans.Nistha (boundary v e) := by
    cases e
    · exact .inl rfl
    · exact .inr rfl
  have a : Added (trial (boundary v e) true) := (added_iff _).mp rfl
  have b : ¬ Bare (trial (boundary v e) true) := fun h => Bool.false_ne_true h.2.1.symm
  simp only [exactBold.iff_spec,Bold,n,a,b,true_and,and_true,and_false,false_or]
  simp only [trial,n,true_and]
  cases v <;> simp [boundary,root,entry,host,facts]

open AugmentBans in
theorem optional_iff (v : Reading) (e : B188.Nistha) :
    run onsetAction (trial (boundary v e) true) = true ↔ v = .action ∨ v = .beginning := by
  have n : AugmentBans.Nistha (boundary v e) := by
    cases e
    · exact .inl rfl
    · exact .inr rfl
  have a : Added (trial (boundary v e) true) := (added_iff _).mp rfl
  simp only [exactOnsetAction.iff_spec,OnsetAction,n,a,or_true,true_and,and_true]
  simp only [trial,n,true_and]
  cases v <;> simp [boundary,root,marks,facts]

/- A positive niyama removes the earlier ban. The action option restores
the positive branch without removing the bare one. -/
open AugmentBans in
def select (v : Reading) (e : B188.Nistha) (b : Bool) :=
  let q := trial (boundary v e) true
  let stops := banAt v e && !run bold q
  if b then AugmentChoices.defaultRun (offer v e) && (!stops || run onsetAction q)
  else stops

def Permitted (v : Reading) (b : Bool) : Prop :=
  match v with
  | .action | .beginning => True
  | .force | .hurt | .scrape => b = true
  | _ => b = false

theorem select_iff (v : Reading) (e : B188.Nistha) (b : Bool) :
    select v e b = true ↔ Permitted v b := by
  have a : AugmentChoices.defaultRun (offer v e) = true := by
    rw [AugmentChoices.exactDefault.iff_spec]
    exact ⟨⟨rfl,rfl,show AugmentChoices.Val 't' by unfold AugmentChoices.Val; decide⟩,by cases e <;> rfl⟩
  cases b <;>
    simp only [select,a,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      ban_iff,positive_iff,optional_iff,Bool.false_eq_true,if_false,if_true] <;>
    cases v <;> simp [Permitted]

/-! ## Handoff of the entire exponent

The right member is ASCII in *both* IAST and SLP1 here. Remove exactly
the IAST host from the certified proposal. Keep the iṭ tag separately. -/

structure Cell where
  r : Root
  preverbs : List String
  e : Nistha
  it : Bool
  text : List Char
  deriving DecidableEq

def extract (x : Request) (b : Bool) : Cell :=
  let i := boundary x.reading x.ending
  let y := AugmentBans.result i b
  ⟨root x.reading, y.preverbs, x.ending, y.augmented, y.body.drop i.host.toList.length⟩

def exponent (e : Nistha) (b : Bool) :=
  (if b then ['i'] else []) ++ 't' :: e.tail.toList

def expected (x : Request) (b : Bool) : Cell :=
  ⟨root x.reading, left x.reading, x.ending, b, exponent x.ending b⟩

theorem extracted (x : Request) (b : Bool) : extract x b = expected x b := by
  cases b <;> simp [extract,AugmentBans.result,AugmentBans.attach,AugmentBans.affixText,
    expected,exponent,boundary]

def choices (x : Request) :=
  if admit x then [false,true].filter (select x.reading x.ending) else []

theorem choices_iff (x : Request) (b : Bool) :
    b ∈ choices x ↔ Domain x ∧ Permitted x.reading b := by
  cases b <;> simp [choices,List.mem_ite_nil_right,admit_iff,select_iff]

def first : Pass Request Bool Cell where
  accepts := Domain
  allows x b c := (Domain x ∧ Permitted x.reading b) ∧ c = expected x b
  run x := (choices x).map fun b => (b,extract x b)
  checked x b c := by
    cases b <;> simp [List.mem_map,choices_iff,extracted,eq_comm (a := c)]
  progress x := by
    constructor
    · intro h
      have p : ∃ b, Permitted x.reading b := by
        cases x.reading <;> first | exact ⟨false, by trivial⟩ | exact ⟨true, by trivial⟩
      obtain ⟨b,hb⟩ := p
      exact ⟨b,_,⟨h,hb⟩,rfl⟩
    · rintro ⟨_,_,⟨h,_⟩,_⟩
      exact h

/-! ## Effect on the very same host

All roots in this lexicon have three segments. The antecedent root
identity, unlike the string at the grade site, persists through guṇa. -/

def underlying : Root → Retention.Root
  | .dip => {entry := .other, first := .d, rest := [.i,.p]}
  | .mid => {entry := .mid, first := .m, rest := [.i,.d]}
  | .dhrs => {entry := .dhrs, first := .dh, rest := [.«ṛ»,.«ṣ»]}
  | .sas => {entry := .other, first := .«ś», rest := [.a,.s]}
  | .kas => {entry := .other, first := .k, rest := [.a,.«ṣ»]}

def marker (c : Cell) : Retention.Request :=
  {left := [some (underlying c.r)], result := .suppressK, markers := [.k],
   suffix := if c.e = .kta then .kta else .ktavatu,
   front := if c.it then .itAugment else .ordinary .t}

def lost (c : Cell) := Retention.nistha (marker c)

def Loses (c : Cell) := c.it = true ∧ (c.r = .mid ∨ c.r = .dhrs)

theorem lost_iff (c : Cell) : lost c = true ↔ Loses c := by
  have after (p : Retention.Root → Prop) :
      Retention.After (marker c) p ↔ p (underlying c.r) := by
    constructor
    · rintro ⟨l,r,e,h⟩
      have u := congrArg List.getLast? e
      simp [marker] at u
      subst r
      exact h
    · exact fun h => ⟨[],_,rfl,h⟩
  rw [lost,Retention.exactNistha.iff_spec,Retention.nisthaSpec,after]
  cases r : c.r <;> cases e : c.e <;> cases b : c.it <;>
    simp [marker,
      underlying,Loses,r,e,b]

def grading (c : Cell) : VerbAlternation.Site :=
  let a := (key c.r).toList
  let l := a.take 1
  let v := a[1]?.getD '?'
  let r := a.drop 2
  {left := l, trial := v, right := r,
   a := {cls := .ardha, text := c.text, marks := if lost c then [] else [.k]},
   out := l ++ B175.guna v ++ r}

def hasGrade (c : Cell) := VerbAlternation.internalRun (grading c)
def current (c : Cell) :=
  if hasGrade c then (grading c).out else (key c.r).toList

def stem (c : Cell) : String :=
  if c.it then
    match c.r with
    | .mid => "med"
    | .dhrs => "Darz"
    | r => key r
  else key c.r

theorem grade_iff (c : Cell) : hasGrade c = true ↔ Loses c := by
  rw [hasGrade,VerbAlternation.exactInternal.iff_spec,VerbAlternation.Internal]
  by_cases h : Loses c
  · obtain ⟨_,r|r⟩ := h
    all_goals
      have k : lost c = true := (lost_iff c).mpr (by unfold Loses; simp_all)
      refine iff_of_true ⟨?_,.inl ?_,?_⟩ ((lost_iff c).mp k)
      · simp [VerbAlternation.Free,VerbAlternation.Verbal,grading,k]
      · rw [← VerbAlternation.light_iff]
        simp only [grading,r,key]
        rfl
      · rw [← VerbAlternation.applyGrade_iff]
        simp only [grading,r,key]
        rfl
  · refine iff_of_false (fun g => ?_) h
    have k := g.1.2.1
    simp [grading,lost_iff,h] at k

theorem current_eq (c : Cell) : current c = (stem c).toList := by
  simp only [current,grade_iff,Loses]
  cases r : c.r <;> cases b : c.it <;> simp [stem,r,b,grading,key]
  all_goals rfl

def frame (c : Cell) : FinalConsonants.Frame :=
  {key := key c.r, lead := (current c).dropLast, last := (current c).getLast?.getD '?',
   ending := if c.e = .kta then .kta else .ktavatu,
   intervening := c.text.takeWhile (· != 't'), preverbs := c.preverbs}

def nasalForm (c : Cell) := FinalConsonants.realize (frame c) c.e 'n'
def nasal (c : Cell) :=
  FinalConsonants.test (FinalConsonants.operations .contact) ⟨frame c,nasalForm c⟩

/-- Inspect the actual neighbor of the first suffix segment. After iṭ,
that segment is i and the original t has no direct contact with ṣ. -/
def contact (c : Cell) : Consonants.Contact :=
  {target := (c.text.head?.bind Grammar.Phonemes.readSound?).getD .a,
   neighbor := ((current c).getLast?.bind Grammar.Phonemes.readSound?).getD .a,
   afterNeighbor := true, joint := .internal, expanded := false, result := .«ṭ»}

def retro (c : Cell) := Consonants.runRetro (contact c)

def Valid (c : Cell) := c.text = exponent c.e c.it

theorem nasal_iff {c : Cell} (h : Valid c) :
    nasal c = true ↔ c.it = false ∧ c.r = .mid := by
  rw [nasal,FinalConsonants.exactContact.iff_spec]
  unfold Valid at h
  simp only [FinalConsonants.prescription,FinalConsonants.authorized,nasalForm,
    FinalConsonants.contactForm,FinalConsonants.realize,frame,current_eq,h]
  cases r : c.r <;> cases b : c.it <;> cases e : c.e <;>
    simp [stem,exponent,b,r,key,B188.Nistha.tail]

theorem retro_iff {c : Cell} (h : Valid c) :
    retro c = true ↔ c.it = false ∧ (c.r = .dhrs ∨ c.r = .kas) := by
  let edge : Root → Sound
    | .dip => .p
    | .mid => .d
    | .sas => .s
    | .dhrs | .kas => .«ṣ»
  have actual : contact c =
      ⟨if c.it then .i else .t,edge c.r,true,.internal,false,.«ṭ»⟩ := by
    unfold Valid at h
    simp only [contact,current_eq,h]
    cases r : c.r <;> cases b : c.it <;> cases e : c.e <;>
      simp only [stem,b,r,key] <;> rfl
  rw [retro,Consonants.exactRetroflex.iff_spec,actual]
  cases r : c.r <;> cases b : c.it <;>
    simp [Consonants.retroSpec,Consonants.veto42,Consonants.veto43,
      Consonants.matchesRow,List.zip,edge]

inductive Junction where
  | doubleN | retroflex | unchanged
  deriving DecidableEq

structure History where
  losesK : Bool
  base : List Char
  junction : Junction
  deriving DecidableEq

def finish (c : Cell) : History × String :=
  let (j,w) :=
    if nasal c then (Junction.doubleN, nasalForm c)
    else if retro c then (.retroflex, current c ++ 'w' :: c.text.tail)
    else (.unchanged, current c ++ c.text)
  (⟨lost c,current c,j⟩,String.join c.preverbs ++
    (Grammar.Phonemes.slpToIAST? (String.mk w)).getD "")

/-- Independent spelling at the contact, up to and including the
initial consonant of ta or tavat. The following tail stays intact. -/
def junction (c : Cell) : Junction :=
  if c.it then .unchanged else
    match c.r with
    | .mid => .doubleN
    | .dhrs | .kas => .retroflex
    | _ => .unchanged

def beforeTail : Root → Bool → String
  | .mid, true => "medit"
  | .dhrs, true => "dharṣit"
  | .mid, false => "minn"
  | .dhrs, false => "dhṛṣṭ"
  | .kas, false => "kaṣṭ"
  | r, true => host r ++ "it"
  | r, false => host r ++ "t"

def history (c : Cell) : History :=
  ⟨c.it && [Root.mid,.dhrs].contains c.r, (stem c).toList, junction c⟩

def word (c : Cell) := String.join c.preverbs ++ (beforeTail c.r c.it ++ c.e.tail)

theorem finish_eq {c : Cell} (h : Valid c) :
    finish c = (history c,word c) := by
  have l : lost c = (c.it && [Root.mid,.dhrs].contains c.r) := by
    apply Bool.eq_iff_iff.mpr
    simp [lost_iff,Loses]
  simp only [finish,history,word,l,nasal_iff h,retro_iff h,nasalForm,
    FinalConsonants.realize,frame,current_eq,show c.text = _ from h]
  cases r : c.r <;> cases b : c.it <;> cases e : c.e <;>
    simp only [stem,r,b,junction,beforeTail,key,host,exponent,B188.Nistha.tail]
  all_goals rfl

def last : Pass Cell History String where
  accepts := Valid
  allows c t w := Valid c ∧ t = history c ∧ w = word c
  run c := if c.text = exponent c.e c.it then [finish c] else []
  checked c t w := by
    by_cases h : Valid c
    · rw [finish_eq h]
      unfold Valid at *
      simp [h]
    · unfold Valid at *
      simp [h]
  progress c := ⟨fun h => ⟨_,_,h,rfl,rfl⟩, by rintro ⟨_,_,h,_,_⟩; exact h⟩

theorem safe : first.Feeds last := by
  rintro x b c ⟨_,rfl⟩
  rfl

def grammar := first.chain last safe

def Derives (x : Request) (b : Bool) (c : Cell) (t : History) (w : String) :=
  Domain x ∧ Permitted x.reading b ∧ c = expected x b ∧ t = history c ∧ w = word c

-- connects: Panini.Certified.Tense | Panini.Certified.ActionRelations | sound_complete | Distinguish past niṣṭhā from independent neuter kta before choosing the exponent.
-- connects: Panini.Certified.AugmentChoices | Panini.Certified.AugmentBans | sound_complete | An independent ktvā trace and root markers can block iṭ, subject to the sense restriction and the mid option.
-- connects: Panini.Certified.Retention | Panini.Certified.VerbAlternation | sound_complete | Feed the actual augment to kit suppression and then to guṇa of mid and dhṛṣ.
-- connects: Panini.Certified.FinalConsonants | Panini.Certified.Consonants | sound_complete | Use the surviving contact to distinguish double n, retroflexion and preservation.
theorem sound_complete (x : Request) (b : Bool) (c : Cell) (t : History) (w : String) :
    ((b,c,t),w) ∈ grammar.run x ↔ Derives x b c t w := by
  rw [grammar.checked]
  constructor
  · rintro ⟨⟨⟨d,p⟩,m⟩,_,k,h⟩
    exact ⟨d,p,m,k,h⟩
  · rintro ⟨d,p,m,k,h⟩
    exact ⟨⟨⟨d,p⟩,m⟩,safe x b c ⟨⟨d,p⟩,m⟩,k,h⟩

theorem words (x : Request) (w : String) :
    w ∈ grammar.outputs x ↔ Domain x ∧ ∃ b, Permitted x.reading b ∧
      w = String.join (left x.reading) ++ (beforeTail (root x.reading) b ++ x.ending.tail) := by
  simp only [Pass.outputs,List.mem_map,Prod.exists,sound_complete,Derives]
  constructor
  · rintro ⟨b,_,_,_,⟨d,p,rfl,_,rfl⟩,rfl⟩
    exact ⟨d,b,p,rfl⟩
  · rintro ⟨d,b,p,rfl⟩
    exact ⟨b,expected x b,_,_,⟨d,p,rfl,rfl,rfl⟩,rfl⟩

theorem progress (x : Request) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem continues (x : Request) (d : Domain x) (b : Bool) (p : Permitted x.reading b) :
    ∃ t w, ((b,expected x b,t),w) ∈ grammar.run x :=
  first.continues last safe ((first.checked x _ _).mpr ⟨⟨d,p⟩,rfl⟩)

/-- The only variable-length search scans the finite calendar. Each of
the two decisions has exactly one downstream realization if admitted. -/
theorem count (x : Request) : (grammar.run x).length = (choices x).length := by
  change (((choices x).map fun b => (b,extract x b)).flatMap fun (b,c) =>
    (last.run c).map fun (t,w) => ((b,c,t),w)).length = _
  simp only [List.flatMap_map,Function.comp_def,extracted,last,expected,if_true]
  simp
  generalize choices x = l
  induction l <;> simp_all [Nat.add_comm]

theorem bound (x : Request) : (grammar.run x).length ≤ 2 := by
  rw [count,choices]
  split
  · exact List.length_filter_le _ _
  · decide

theorem split_iff (x : Request) :
    (grammar.run x).length = 2 ↔ Domain x ∧
      (x.reading = .action ∨ x.reading = .beginning) := by
  rw [count,choices]
  by_cases h : Domain x
  · rw [if_pos ((admit_iff x).mpr h)]
    have both (f : Bool → Bool) :
        ([false,true].filter f).length = 2 ↔ f false = true ∧ f true = true := by
      simp only [List.filter_cons,List.filter_nil]
      cases f false <;> cases f true <;> decide
    rw [both,select_iff,select_iff]
    cases x.reading <;> simp [Permitted,h]
  · simp [admit_iff,h]

def past : Tense.Calendar := ⟨10,7,4,⟨5,some 2⟩,[]⟩
def ongoing : Tense.Calendar := {past with more := [⟨8,none⟩]}
def proposal (v : Reading) (e : Nistha := .kta) : Request :=
  {reading := v, ending := e, time := past}

def action : Request := {proposal .action with time := ongoing, gender := .neut}

theorem examples :
    grammar.outputs (proposal .shine .ktavatu) = ["dīptavat"] ∧
    grammar.outputs (proposal .moisten) = ["minna"] ∧
    grammar.outputs action = ["minna","medita"] ∧
    grammar.outputs (proposal .beginning .ktavatu) = ["praminnavat","prameditavat"] ∧
    grammar.outputs (proposal .impudentDhrs) = ["dhṛṣṭa"] ∧
    grammar.outputs (proposal .force) = ["dharṣita"] ∧
    grammar.outputs (proposal .impudentSas) = ["viśasta"] ∧
    grammar.outputs (proposal .hurt) = ["viśasita"] ∧
    grammar.outputs (proposal .dense) = ["kaṣṭa"] ∧
    grammar.outputs (proposal .scrape) = ["kaṣita"] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    grammar.outputs {proposal .moisten with time := ongoing} = [] ∧
    grammar.outputs {action with gender := .masc} = [] ∧
    grammar.outputs {action with ending := .ktavatu} = [] ∧
    "dhṛṣita" ∉ grammar.outputs (proposal .force) ∧
    "pramedinna" ∉ grammar.outputs (proposal .beginning) ∧
    "viśasita" ∉ grammar.outputs (proposal .impudentSas) ∧
    last.outputs {expected action true with text := "ta".toList} = [] := by
  decide

end Panini.Whole.NisthaBlock
