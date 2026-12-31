import Panini.Whole.Pass
import Panini.Whole.SatChoice
import Panini.Certified.AccentRemainders
import Panini.Derivation.Markers

/-!
# Recovering two histories of indhāna from their accents

The two stems of 6.1.215 illustrate different kinds of competition.
For lexical veṇu a naming comparison forces 6.1.204. We also accept
other supplied disyllabic standards on that same naming reading.
The lexical entry is the effective SLP1 stem, with no derivation
requested here. This leaves the uṇādi analysis of veṇu upstream.

For unprefixed indh we accept a present agent frame with possible
characteristic readings and a context for laṭ replacement. These
are two possible analyses of the one request. A licensing test for
one never licenses the other. We use the ātmanepada of indh (7.11)
and the surviving segment inD as lexical data. The two affixes are
parsed separately even though both leave Ana. In the śānac history
we take as given the low it of indh and loss of an acute at this
attachment, as in the Nyāsa. We compute lowering and transfer. We
do not derive the root's vikaraṇa changes, or infer a deletion
merely from the spelling. No other root, affix, independently
competing prescription, inflection or dependent svarita is included.

Kāśikā on 6.1.204 and 215, including the three positions on indhāna
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
Nyāsa on 215 for 3.2.129 vs 124, 6.1.186 followed by 161 and priority of 204
https://sa.wikisource.org/wiki/काशिकाविवरणपञ्जिका/षष्ठोऽध्यायः/प्रथमः_पादः
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.129.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.124.htm
https://sanskritdocuments.org/doc_z_misc_major_works/Dhatupatha-dhatu-Index-CorrAug14.pdf
-/

namespace Panini.Whole.LastTone
open Batch Certified Derivation
open KrtQualifications (HostUse Relation Referent PresentUse)
open B132 (Pattern)
open B133 (IndhanaSuffix)

structure Frame where
  time : Tense.Calendar
  actor : Nat
  act : Nat
  target : HostUse
  links : List (Nat × Relation × Referent) := []
  senses : List Habitual.Reading := []

inductive Request where
  | noun (stem : String) (named comparison : Bool)
  | kindle (event : Frame)

inductive History where
  | lexical (stem : String) (named comparison : Bool)
  | affixed (suffix : IndhanaSuffix)
  deriving DecidableEq

def Characteristic (e : Frame) :=
  .disposition ∈ e.senses ∨ .lifeStage ∈ e.senses ∨ .ability ∈ e.senses

def Context (e : Frame) :=
  e.target = .nominalSuffix ∨ e.target = .firstMember ∨
  (∃ c, e.target = .agrees e.actor c) ∨
  ∃ b, e.act ≠ b ∧ ((e.act,.sign,.action b) ∈ e.links ∨ (e.act,.cause,.action b) ∈ e.links)

def Lexical (b : String) (n c : Bool) :=
  B132.nuclei b = 2 ∧ (b = "veRu" ∨ n = true ∧ c = true)

def Domain : Request → Prop
  | .noun b n c => Lexical b n c
  | .kindle e => Tense.Present e.time ∧ (Characteristic e ∨ Context e)

def Origin : Request → History → Prop
  | .noun b n c,h => Lexical b n c ∧ h = .lexical b n c
  | .kindle e,h => Tense.Present e.time ∧
      ((Characteristic e ∧ h = .affixed .canash) ∨ (Context e ∧ h = .affixed .shanac))

def direct (e : Frame) : Habitual.Query :=
  {stem := .root "indh", present := Tense.going e.time, readings := e.senses,
   result := .give [.base (.root "indh"),.krt "cānaś"]}

def host (e : Frame) : PresentUse :=
  {beforeStep := .lat, pada := .atmane, participant := e.actor, act := e.act,
   target := e.target, links := e.links, afterStep := .shanac}

def substitute (e : Frame) :=
  Tense.ongoing {time := e.time, result := .give (host e).beforeStep} &&
    (Participle.options (host e)).contains .shanac

theorem direct_iff (e : Frame) :
    Habitual.character (direct e) = true ↔ Tense.Present e.time ∧ Characteristic e := by
  rw [Habitual.exactCharacter.iff_spec]
  simp [Habitual.Character,Habitual.Direct,Habitual.Actor,← Habitual.takes_iff,
    direct,Habitual.attach,Habitual.assemble,Tense.going_iff,Characteristic,and_comm]

-- connects: Panini.Certified.Tense | Panini.Whole.SatChoice | substitute_iff | A present-time laṭ must actually admit the middle participle in this frame.
theorem substitute_iff (e : Frame) :
    substitute e = true ↔ Tense.Present e.time ∧ Context e := by
  simp [substitute,Tense.exactPresent.iff_spec,Tense.OngoingLaw,Participle.options_iff,
    Participle.Replaces,Participle.satSign,Participle.General,Participle.Forced,
    KrtQualifications.Pointing,KrtQualifications.participle,host,Context,or_assoc]

def histories : Request → List History
  | .noun b n c =>
      if (AccentBases.seats b).length == 2 && (b == "veRu" || n && c)
      then [.lexical b n c] else []
  | .kindle e =>
      (if Habitual.character (direct e) then [.affixed .canash] else []) ++
      (if substitute e then [.affixed .shanac] else [])

theorem histories_iff (x : Request) (h : History) : h ∈ histories x ↔ Origin x h := by
  cases x with
  | noun b n c =>
    simp [histories,Origin,Lexical,AccentBases.lengthSeats,List.mem_ite_nil_right]
  | kindle e =>
    simp [histories,List.mem_ite_nil_right,direct_iff,substitute_iff,Origin,and_assoc,and_or_left]

/-! The final and initial markers exchange positions. Both histories
recover the same vowels, but only one changes an l-affix. -/

open B008 (Phone oral)

def teaching : IndhanaSuffix → List Phone
  | .canash => [.c (.stop .palatal .voiceless),oral .aa,.c (.stop .dental .nasal),oral .a,.c .sh]
  | .shanac => [.c .sh,oral .aa,.c (.stop .dental .nasal),oral .a,.c (.stop .palatal .voiceless)]

def log (s : IndhanaSuffix) := Markers.parse (.affix false false) (teaching s)

/-- Restricted transliteration for the phones encountered on these two paths. -/
def letter : Phone → Char
  | .v .aa .. => 'A'
  | .v .a .. => 'a'
  | .c (.stop .dental .nasal) => 'n'
  | .c (.stop .palatal .voiceless) => 'c'
  | .c .sh => 'S'
  | _ => '?'

def suffixText (s : IndhanaSuffix) := String.mk ((Markers.audible (log s)).map letter)

def tags (s : IndhanaSuffix) := (Markers.deleted (log s)).map letter

def stem : History → String
  | .lexical b _ _ => b
  | .affixed s => "inD" ++ suffixText s

theorem homograph (s : IndhanaSuffix) :
    Markers.source (log s) = teaching s ∧
    tags s = (if s = .canash then ['c','S'] else ['S','c']) ∧
    suffixText s = "Ana" ∧ stem (.affixed s) = "inDAna" := by
  refine ⟨(Markers.accounting _ _).1,?_⟩
  cases s <;> exact ⟨rfl,rfl,rfl⟩

open AccentBases (Ask Peak Initial size)
open AccentRemainders (Choice)

def lead : B132.Lead := {body := "inD",lowIt := true}

def ending (s : IndhanaSuffix) : B132.Ending :=
  {sound := suffixText s,fromL := s == .shanac}

def low (s : IndhanaSuffix) :=
  B132.lower lead (ending s) [.low,.udatta]

def loss (s : IndhanaSuffix) (p : Pattern) : AccentRemainders.Loss :=
  ⟨⟨{base := "inD",ending := suffixText s,priorEnding := low s},p⟩,0,[(0,.udatta)]⟩

def inherited (s : IndhanaSuffix) (p : Pattern) :=
  if (ending s).fromL then AccentRemainders.transfer (loss s p)
  else AccentBases.cit ⟨{base := "inD",ending := suffixText s,markers := tags s},p⟩

theorem lowering (s : IndhanaSuffix) :
    AccentBases.LowerEnding ⟨lead,ending s,[.low,.udatta],low s⟩ ↔ s = .shanac := by
  rw [← AccentBases.exactLower.iff_spec]
  cases s <;> decide

def first : Pattern := [.udatta,.low,.low]
def middle : Pattern := [.low,.udatta,.low]
def last : Pattern := [.low,.low,.udatta]

-- connects: Panini.Certified.AccentBases | Panini.Certified.AccentRemainders | inherited_iff | Only the lowered substitute accepts the transferred middle peak. The direct affix retains the c-marked final peak.
theorem inherited_iff (s : IndhanaSuffix) (p : Pattern) :
    inherited s p = true ↔ (s = .canash ∧ p = last) ∨ (s = .shanac ∧ p = middle) := by
  cases s with
  | canash =>
    rw [inherited,if_neg (by decide),AccentBases.exactCit.iff_spec]
    simp only [AccentBases.Cit,AccentBases.Ult,Peak,show tags .canash = ['c','S'] from rfl,
      show suffixText .canash = "Ana" from rfl,size,show B132.nuclei "inD" = 1 from rfl,
      show B132.nuclei "Ana" = 2 from rfl]
    simp
    rfl
  | shanac =>
    have lowered := (lowering .shanac).mpr rfl
    have count : (low .shanac).length = B132.nuclei (suffixText .shanac) :=
      lowered.2.2.2.2.1.trans lowered.2.2.2.1
    have silent : ∀ t ∈ low .shanac, t = .low := lowered.2.2.2.2.2
    rw [inherited,if_pos (by decide),AccentRemainders.exactTransfer.iff_spec]
    simp only [AccentRemainders.Transfer,loss,and_iff_right count,and_iff_right silent]
    simp [Peak,size,show B132.nuclei "inD" = 1 from rfl,
      show B132.nuclei (suffixText .shanac) = 2 from rfl]
    rfl

/-- The suffix field of the local test is ignored for lexical veṇu. -/
def reading (h : History) (p : Pattern) : Choice :=
  match h with
  | .lexical b n c =>
      ⟨⟨{base := b,name := n,meaning := if c then .comparisonStandard else .other},p⟩,.canash⟩
  | .affixed s => ⟨⟨{base := stem (.affixed s)},p⟩,s⟩

def permit (h : History) (p : Pattern) :=
  let q := reading h p
  match h with
  | .lexical b _ _ =>
      AccentBases.standard q.q || (b == "veRu" && AccentRemainders.twoStems q)
  | .affixed s => AccentBases.put q.q 0 || inherited s p

def ToneLaw : History → Pattern → Prop
  | .lexical b n c,p =>
      p = [.udatta,.low] ∨ (b = "veRu" ∧ ¬ (n = true ∧ c = true) ∧ p = [.low,.udatta])
  | .affixed s,p =>
      p = first ∨ (s = .canash ∧ p = last) ∨ (s = .shanac ∧ p = middle)

def Usable : History → Prop
  | .lexical b n c => Lexical b n c
  | .affixed _ => True

theorem permitted (h : History) (p : Pattern) (a : Usable h) :
    permit h p = true ↔ ToneLaw h p := by
  cases h with
  | lexical b n c =>
    obtain ⟨v,yes⟩ : Lexical b n c := a
    have other : b ≠ "inDAna" := by
      rintro rfl
      exact (by decide : B132.nuclei "inDAna" ≠ 2) v
    cases n <;> cases c <;>
      simp [permit,reading,AccentBases.exactStandard.iff_spec,AccentBases.Standard,
        AccentRemainders.exactTwoStems.iff_spec,AccentRemainders.TwoStems,Initial,Peak,
        size,v,other,show B132.nuclei "" = 0 from rfl,ToneLaw,
        show B132.acute 0 1 = [.udatta,.low] from rfl,
        show B132.acute 1 0 = [.low,.udatta] from rfl] at yes ⊢ <;>
      simp_all
  | affixed s =>
    simp [permit,reading,AccentBases.put_iff,inherited_iff,Peak,size,ToneLaw,
      (homograph s).2.2.2,show B132.nuclei "inDAna" = 3 from rfl,
      show B132.nuclei "" = 0 from rfl,show B132.acute 0 2 = first from rfl]

/-- Compare the independently computed inherited peak and initial option
against 215, including every malformed proposed contour. -/
theorem matches215 (s : IndhanaSuffix) (p : Pattern) :
    permit (.affixed s) p = AccentRemainders.twoStems (reading (.affixed s) p) := by
  apply Bool.eq_iff_iff.mpr
  rw [permitted (.affixed s) p trivial,AccentRemainders.exactTwoStems.iff_spec]
  simp [ToneLaw,AccentRemainders.TwoStems,reading,(homograph s).2.2.2,Initial,Peak,size,
    show B132.nuclei "inDAna" = 3 from rfl,show B132.nuclei "" = 0 from rfl,
    show B132.acute 0 2 = first from rfl,show B132.acute 1 1 = middle from rfl,
    show B132.acute 2 0 = last from rfl]

def paint (b : String) (i : Nat) :=
  (B130.place .acute i (AccentBases.seats b)).map AccentBases.readTone

def contours (h : History) :=
  ((List.range (AccentBases.seats (stem h)).length).map (paint (stem h))).filter (permit h)

theorem generated (h : History) (p : Pattern) (a : Usable h) :
    p ∈ contours h ↔ ToneLaw h p := by
  rw [contours,List.mem_filter,permitted h p a]
  refine and_iff_right_of_imp ?_
  intro hp
  cases h with
  | lexical b n c =>
    have v : (AccentBases.seats b).length = 2 := (AccentBases.lengthSeats b).trans a.1
    have initial : paint b 0 = [.udatta,.low] := by
      rw [paint,AccentBases.acutePattern _ _ (by omega),v]
      rfl
    have final : paint b 1 = [.low,.udatta] := by
      rw [paint,AccentBases.acutePattern _ _ (by omega),v]
      rfl
    simp only [stem,v,show List.range 2 = [0,1] from rfl,List.map_cons,List.map_nil,
      initial,final]
    rcases hp with rfl | ⟨_,_,rfl⟩ <;> simp
  | affixed s =>
    rw [(homograph s).2.2.2]
    rcases hp with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide

abbrev Word := String × Pattern

/-- The reference relation specifies spelling independently of marker
removal, and states the exact contrasts on the resulting vowel tier. -/
def Spelled : History → String → Prop
  | .lexical b _ _,w => w = b
  | .affixed _,w => w = "inDAna"

def Path (x : Request) (h : History) (w : Word) :=
  Origin x h ∧ Spelled h w.1 ∧ ToneLaw h w.2

def run (x : Request) : List (History × Word) :=
  (histories x).flatMap fun h => (contours h).map fun p => (h,stem h,p)

theorem feeds (x : Request) (h : History) (a : Origin x h) : Usable h := by
  cases x with
  | noun b n c =>
    obtain ⟨v,rfl⟩ := a
    exact v
  | kindle e =>
    rcases a with ⟨_,⟨_,rfl⟩ | ⟨_,rfl⟩⟩ <;> trivial

theorem spelling (h : History) (w : String) : stem h = w ↔ Spelled h w := by
  cases h with
  | lexical b n c => exact eq_comm
  | affixed s => rw [(homograph s).2.2.2]; exact eq_comm

-- connects: Panini.Certified.Habitual | Panini.Certified.AccentRemainders | run_iff | Relate the licensed marked history, its actual residue and every emitted contour to time, meaning and agreement.
theorem run_iff (x : Request) (h : History) (w : Word) :
    (h,w) ∈ run x ↔ Path x h w := by
  obtain ⟨b,p⟩ := w
  simp only [run,List.mem_flatMap,List.mem_map,Prod.mk.injEq,histories_iff,Path]
  constructor
  · rintro ⟨k,a,q,t,rfl,rfl,rfl⟩
    exact ⟨a,(spelling _ _).mp rfl,(generated k q (feeds x k a)).mp t⟩
  · rintro ⟨a,bv,tp⟩
    exact ⟨h,a,p,(generated h p (feeds x h a)).mpr tp,rfl,(spelling h b).mpr bv,rfl⟩

def witness : History → Pattern
  | .lexical .. => [.udatta,.low]
  | .affixed _ => first

theorem continues (x : Request) (h : History) (a : Origin x h) :
    (h,stem h,witness h) ∈ run x := by
  apply (run_iff ..).mpr
  exact ⟨a,(spelling _ _).mp rfl,by cases h <;> exact .inl rfl⟩

theorem admitted (x : Request) : Domain x ↔ ∃ h, Origin x h := by
  cases x with
  | noun b n c => simp [Origin,Domain]
  | kindle e =>
    constructor
    · rintro ⟨v,d|r⟩
      · exact ⟨.affixed .canash,v,.inl ⟨d,rfl⟩⟩
      · exact ⟨.affixed .shanac,v,.inr ⟨r,rfl⟩⟩
    · rintro ⟨h,v,⟨d,_⟩|⟨r,_⟩⟩
      · exact ⟨v,.inl d⟩
      · exact ⟨v,.inr r⟩

def grammar : Pass Request History Word where
  accepts := Domain
  allows := Path
  run := run
  checked := run_iff
  progress := by
    intro x
    rw [admitted]
    constructor
    · rintro ⟨h,a⟩
      exact ⟨h,_,(run_iff ..).mp (continues x h a)⟩
    · exact fun ⟨h,_,a,_,_⟩ => ⟨h,a⟩

theorem progress (x : Request) : Domain x ↔ run x ≠ [] :=
  grammar.productive x

private theorem contour_bound (h : History) (a : Usable h) : (contours h).length ≤ 2 := by
  cases h with
  | lexical b n c =>
    refine Nat.le_trans (List.length_filter_le ..) ?_
    simp [stem,AccentBases.lengthSeats,a.1]
  | affixed s => cases s <;> decide

/-- All scans are on finite input or fixed teaching forms. The two
stages have no backward edge and yield at most four traced results. -/
theorem bound (x : Request) : (run x).length ≤ 4 := by
  have width : (histories x).length ≤ 2 := by
    cases x with
    | noun b n c =>
      simp only [histories]
      split <;> simp
    | kindle e =>
      simp only [histories]
      split <;> split <;> simp
  suffices aux : ∀ l : List History, (∀ h ∈ l, Usable h) →
      (l.flatMap fun h => (contours h).map fun p => (h,stem h,p)).length ≤ 2 * l.length by
    have k := aux (histories x) fun h a => feeds x h ((histories_iff x h).mp a)
    exact Nat.le_trans k (by omega)
  intro l a
  induction l with
  | nil => simp
  | cons h t ih =>
    have b := contour_bound h (a h (by simp))
    have d := ih (fun k m => a k (by simp [m]))
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
    omega

/-- Inverse reading of the published word. With both analyses available,
the initial accent is ambiguous while the other two recover the affix. -/
-- connects: Panini.Whole.SatChoice | Panini.Certified.AccentRemainders | recover | Precisely characterize which semantic histories can share one accented spelling, with no suffix supplied in the request.
theorem recover (e : Frame) (p : Pattern) :
    ("inDAna",p) ∈ grammar.outputs (.kindle e) ↔
    Tense.Present e.time ∧
      ((Characteristic e ∧ (p = first ∨ p = last)) ∨
       (Context e ∧ (p = first ∨ p = middle))) := by
  rw [grammar.realizes]
  change (∃ h, Path (.kindle e) h ("inDAna",p)) ↔ _
  constructor
  · rintro ⟨h,⟨t,⟨d,rfl⟩ | ⟨k,rfl⟩⟩,_,tone⟩
    · exact ⟨t,.inl ⟨d,by simpa [ToneLaw] using tone⟩⟩
    · exact ⟨t,.inr ⟨k,by simpa [ToneLaw] using tone⟩⟩
  · rintro ⟨t,⟨d,tone⟩ | ⟨k,tone⟩⟩
    · exact ⟨.affixed .canash,⟨t,.inl ⟨d,rfl⟩⟩,rfl,by simpa [ToneLaw] using tone⟩
    · exact ⟨.affixed .shanac,⟨t,.inr ⟨k,rfl⟩⟩,rfl,by simpa [ToneLaw] using tone⟩

theorem ambiguity (e : Frame) (w : Word) :
    ((.affixed .canash,w) ∈ run (.kindle e) ∧ (.affixed .shanac,w) ∈ run (.kindle e)) ↔
    Tense.Present e.time ∧ Characteristic e ∧ Context e ∧ w = ("inDAna",first) := by
  obtain ⟨b,p⟩ := w
  simp [run_iff,Path,Origin,Spelled,ToneLaw]
  have distinct : last ≠ middle := by decide
  constructor
  · rintro ⟨⟨⟨t,d⟩,u,l⟩,⟨⟨_,k⟩,_,r⟩⟩
    refine ⟨t,d,k,u,?_⟩
    rcases l with f|x
    · exact f
    rcases r with f|y
    · exact f
    exact (distinct (x.symm.trans y)).elim
  · rintro ⟨t,d,k,u,r⟩
    exact ⟨⟨⟨t,d⟩,u,.inl r⟩,⟨⟨t,k⟩,u,.inl r⟩⟩

private def demo : Frame :=
  {time := ⟨10,7,5,⟨9,some 3⟩,[]⟩, actor := 3, act := 8,
   target := .agrees 3 .second, senses := [.ability]}

example : grammar.outputs (.kindle demo) =
    [("inDAna",first),("inDAna",last),("inDAna",first),("inDAna",middle)] := by decide

example : grammar.outputs (.kindle {demo with target := .agrees 4 .second}) =
    [("inDAna",first),("inDAna",last)] := by decide

example : grammar.outputs (.kindle {demo with senses := [.custom]}) =
    [("inDAna",first),("inDAna",middle)] := by decide

example : run (.kindle {demo with time := {demo.time with now := 13}}) = [] := by decide

example : grammar.outputs (.noun "veRu" true false) =
    [("veRu",[.udatta,.low]),("veRu",[.low,.udatta])] := by decide

example : grammar.outputs (.noun "veRu" true true) =
    [("veRu",[.udatta,.low])] := by decide

example : grammar.outputs (.noun "agni" true true) =
    [("agni",[.udatta,.low])] ∧ run (.noun "agni" false true) = [] := by decide

end Panini.Whole.LastTone
