import Panini.Whole.Agreement
import Panini.Whole.NayaSign
import Panini.Whole.RuGrammar
import Panini.Certified.Tense
import Panini.Certified.StemElisions
import Panini.Certified.VerbAlternation

/-!
# Finite weak stems before vas, mas and tas

The lexical inputs are already analyzed, unprefixed kṛñ 'make', tan
'stretch', svādi su 'press' and svādi śak 'be able'. Their sounds are
post-marker and post-initial normalization. Assume ordinary kartari
parasmaipada is independently licensed. Here we test that scope, the
time of the action, cardinality and the identity of one pronoun associate.
Only first dual, first plural and third dual of laṭ at pause are covered.
No prefix, causative, accent, Vedic, special person or other cell claims.

The class sign and tiṅ have distinct designation and marker histories.
The u sign licenses guṇa of kṛ. The following apit ending keeps the class
vowel weak and conditions karu → kuru. We inspect that full base before
resolving optional final-sound loss against obligatory loss after karoti.
Only the newly exposed kur reaches the competing length prescriptions.
This is a local evaluation order, without a general asiddha scheduler.

* Kāśikā and Bālamanoramā on the two signs and their grades
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.73.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.79.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.4.htm
* Kāśikā on the tan and su pairs, the śaknu cluster, and obligatory loss
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.107.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.108.htm
* Kāśikā and Nyāsa on kṛ, guṇa with r, and the kur length veto
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.110.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.79.htm
-/

namespace Panini.Whole.RootLoss
open Batch Certified Grammar Derivation
open B008 (Phone oral)

abbrev Text := List Char

inductive Root where
  | kr | tan | su | sak
  deriving DecidableEq, Repr

inductive Cell where
  | firstDual | firstPlural | thirdDual
  deriving DecidableEq, Repr

structure Input where
  root : Root
  actor : Personal.Party
  link : Option B018.Associate
  time : Tense.Calendar
  meaning : PastStems.Use := .agent
  series : B018.Pada := .parasmai

def person : Cell → Personal.Agreement
  | .firstDual => ⟨.uttama,.dvi⟩
  | .firstPlural => ⟨.uttama,.bahu⟩
  | .thirdDual => ⟨.prathama,.dvi⟩

def lookup : Option Personal.Agreement → Option Cell
  | some ⟨.uttama,.dvi⟩ => some .firstDual
  | some ⟨.uttama,.bahu⟩ => some .firstPlural
  | some ⟨.prathama,.dvi⟩ => some .thirdDual
  | _ => none

theorem lookup_iff (a : Option Personal.Agreement) (c : Cell) :
    lookup a = some c ↔ a = some (person c) := by
  rcases a with _ | ⟨p,n⟩
  · simp [lookup]
  · cases p <;> cases n <;> cases c <;> decide

def select (x : Input) :=
  if x.meaning == .agent && x.series == .parasmai &&
      Tense.ongoing {time := x.time, result := .give .lat} then
    lookup (Personal.controller x.actor x.link)
  else none

def assigned (c : Cell) := Agreement.make .parasmai (person c).person (person c).number

def Admitted (x : Input) (c : Cell) :=
  x.meaning = .agent ∧ x.series = .parasmai ∧ Tense.Present x.time ∧
  Agreement.CertifiedChoice x.actor x.link .parasmai (assigned c)

theorem selection (x : Input) (c : Cell) :
    select x = some c ↔ Admitted x c := by
  have h : Agreement.CertifiedChoice x.actor x.link .parasmai (assigned c) ↔
      Personal.controller x.actor x.link = some (person c) := by
    rw [Agreement.controls]
    exact and_iff_left rfl
  simp only [select,Admitted,h]
  split
  · rename_i a
    simp only [Bool.and_eq_true,beq_iff_eq,Tense.exactPresent.iff_spec,Tense.OngoingLaw,
      and_true] at a
    simp [lookup_iff,a.1.1,a.1.2,a.2]
  · rename_i a
    simp only [Bool.and_eq_true,beq_iff_eq,Tense.exactPresent.iff_spec,Tense.OngoingLaw,
      and_true] at a
    simp only [reduceCtorEq,false_iff]
    exact fun k => a ⟨⟨k.1,k.2.1⟩,k.2.2.1⟩

/-- A request-level criterion in participant terms. -/
def Domain (x : Input) :=
  x.meaning = .agent ∧ x.series = .parasmai ∧ Tense.Present x.time ∧
    ((B018.agree x.actor.id x.link = .uttama ∧ 2 ≤ x.actor.count) ∨
     (B018.agree x.actor.id x.link = .prathama ∧ x.actor.count = 2))

theorem domain_iff (x : Input) : Domain x ↔ ∃ c, Admitted x c := by
  have h (c : Cell) : Admitted x c ↔
      x.meaning = .agent ∧ x.series = .parasmai ∧ Tense.Present x.time ∧
      B018.agree x.actor.id x.link = (person c).person ∧
      Personal.CountFits x.actor.count (person c).number := by
    rw [Admitted,Agreement.controls,Personal.controller_iff]
    simp [assigned,Agreement.make,eq_comm]
  simp only [h,exists_and_left]
  unfold Domain
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro (⟨p,n⟩ | ⟨p,n⟩)
    · by_cases two : x.actor.count = 2
      · exact ⟨.firstDual,p,two⟩
      · exact ⟨.firstPlural,p,show 3 ≤ x.actor.count by omega⟩
    · exact ⟨.thirdDual,p,n⟩
  · rintro ⟨c,p,n⟩
    cases c <;> simp only [person,Personal.CountFits] at p n
    · exact .inl ⟨p,by omega⟩
    · exact .inl ⟨p,by omega⟩
    · exact .inr ⟨p,n⟩

/-! ## The assigned ending and class sign -/

def tin (c : Cell) := Markers.ending .parasmai (Personal.slot (person c))
def termination (c : Cell) := Markers.spell (Markers.audible (tin c))
def onset : Cell → Sound
  | .firstDual => .v
  | .firstPlural => .m
  | .thirdDual => .t

def address : Cell → B063.Slot
  | .firstDual => ⟨.parasmai,.first,.du⟩
  | .firstPlural => ⟨.parasmai,.first,.pl⟩
  | .thirdDual => ⟨.parasmai,.third,.du⟩

def label (c : Cell) : Absolutives.Designation :=
  {basis := .dhatoh, personal := some (.lat,address c),
   markers := (Markers.spell (Markers.deleted (tin c))).toList, out := [.sarvadhatuka]}

def transfer (c : Cell) :=
  Naya.assignNg (label c) (onset c) ((label c).markers.contains 'p')

def ending (c : Cell) : StemElisions.Affix :=
  {sounds := (termination c).toList,
   marks := if Retention.fromClass (transfer c) then ['N'] else [],
   series := if Absolutives.assigns (label c) .sarvadhatuka then .sarva else .other}

def Ending (c : Cell) :=
  ItMarkers.vetoSpec
    {domain := Markers.inflection,text := Markers.source (tin c),
     pos := 2,span := [.c .s],effect := .barFinal} ∧
  Markers.deleted (tin c) = [] ∧ termination c = (assigned c).citation ∧
  termination c = (Personal.realize .lat (person c) .parasmai).ending ∧
  (ending c).sounds = [B175.code (onset c),'a','s'] ∧
  Absolutives.SarvaSpec (label c) ∧ Retention.classSpec (transfer c)

theorem ending_ok (c : Cell) : Ending c := by
  refine ⟨(ItMarkers.exactVeto.iff_spec _).mp ?_,?_,?_,(Markers.realized (person c) .parasmai).1,?_,
    (Absolutives.exactSarva.iff_spec _).mp ?_,(Retention.exactClass.iff_spec _).mp ?_⟩
  all_goals cases c <;> rfl

def lemmaKey : Root → String
  | .kr => "kṛñ" | .tan => "tan" | .su => "ṣuñ" | .sak => "śak"

def form : Root → PastStems.Spelling
  | .kr => .vocalized [.c "k"] .rv []
  | .tan => .vocalized [.c "t"] .a ["n"]
  | .su => .vocalized [.c "s"] .u []
  | .sak => .vocalized [.c "ś"] .a ["k"]

def gana : Root → PastStems.Class
  | .kr | .tan => .tan
  | .su | .sak => .su

def seed (r : Root) (c : Cell) : PastStems.Input :=
  {root := .lex (lemmaKey r), form := form r, gana := gana r, current := none,
   next := .other (termination c),sarva := Absolutives.assigns (label c) .sarvadhatuka}

def signs (r : Root) (c : Cell) :=
  PastStems.tan (seed r c) ++ PastStems.forClass .su .snu (seed r c)

def Placement (r : Root) (c : Cell) (w : PastStems.Word) :=
  PastStems.Tan ⟨seed r c,w⟩ ∨ PastStems.Svadi ⟨seed r c,w⟩

theorem placed_iff (r : Root) (c : Cell) (w : PastStems.Word) :
    w ∈ signs r c ↔ Placement r c w := by
  simp only [signs,List.mem_append,Placement,← PastStems.exactTan.iff_spec,
    ← PastStems.exactSvadi.iff_spec,PastStems.run_iff]

def placed (r : Root) (c : Cell) :=
  PastStems.execute (seed r c) (.put (if gana r == .su then .snu else .u))

theorem one_sign (r : Root) (c : Cell) : signs r c = [placed r c] := by
  cases r <;> rfl

def teaching : PastStems.Marker → List Phone
  | .u => [oral .u]
  | .snu => [.c .sh,.c (.stop .dental .nasal),oral .u]
  | _ => []

def log (m : PastStems.Marker) := Markers.parse (.affix false false) (teaching m)
def signText (m : PastStems.Marker) := (Markers.spell (Markers.audible (log m))).toList
def signLabel (m : PastStems.Marker) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := (Markers.spell (Markers.deleted (log m))).toList,
   out := if m == .snu then [.sarvadhatuka] else [.ardhadhatuka]}

def signTransfer (m : PastStems.Marker) :=
  Naya.assignNg (signLabel m) (if m == .snu then .n else .u)
    ((signLabel m).markers.contains 'p')

def Sign (m : PastStems.Marker) :=
  (m = .u ∧ signText m = ['u'] ∧ Absolutives.RemainderSpec (signLabel m) ∧
    ¬Retention.classSpec (signTransfer m)) ∨
  (m = .snu ∧ ItMarkers.startSpec ItMarkers.lashakuSpec
    {domain := .affix false false,text := teaching m,pos := 0,span := [.c .sh]} ∧
    signText m = ['n','u'] ∧ Absolutives.SarvaSpec (signLabel m) ∧
    Retention.classSpec (signTransfer m))

theorem sign_ok {r : Root} {c : Cell} {w : PastStems.Word}
    (h : Placement r c w) : Sign w.slot := by
  rw [← placed_iff,one_sign,List.mem_singleton] at h
  subst w
  have u : Sign .u := .inl ⟨rfl,rfl,(Absolutives.exactRemainder.iff_spec _).mp rfl,
    mt (Retention.exactClass.iff_spec _).mpr Bool.false_ne_true⟩
  have snu : Sign .snu := .inr ⟨rfl,(ItMarkers.exactLashaku.iff_spec _).mp rfl,
    rfl,(Absolutives.exactSarva.iff_spec _).mp rfl,(Retention.exactClass.iff_spec _).mp rfl⟩
  cases r
  · exact u
  · exact u
  · exact snu
  · exact snu

/-! ## The two independent vowel sites -/

def encode : PastStems.Sound → Char
  | .c "k" => 'k' | .c "t" => 't' | .c "n" => 'n'
  | .c "s" => 's' | .c "ś" => 'S'
  | .v .a => 'a' | .v .u => 'u' | .v .rv => 'f'
  | _ => '?'

def raw (w : PastStems.Word) := w.left.map encode

def gradeSite (w : PastStems.Word) (z : Text) : VerbAlternation.Site :=
  {left := (raw w).dropLast,trial := (raw w).getLast?.getD '?',right := [],
   a := {text := signText w.slot,
         cls := if Absolutives.assigns (signLabel w.slot) .ardhadhatuka then .ardha else .sarva,
         marks := if Retention.fromClass (signTransfer w.slot) then [.ng] else []},out := z}

def proposal (w : PastStems.Word) :=
  (raw w).dropLast ++ B175.guna ((raw w).getLast?.getD '?')

def grade (w : PastStems.Word) :=
  if VerbAlternation.regularRun (gradeSite w (proposal w)) then proposal w else raw w

def Grade (w : PastStems.Word) (z : Text) :=
  VerbAlternation.Regular (gradeSite w z) ∨
    ((∀ t, ¬VerbAlternation.Regular (gradeSite w t)) ∧ z = raw w)

theorem grade_iff (w : PastStems.Word) (z : Text) : Grade w z ↔ z = grade w := by
  have h (t : Text) : VerbAlternation.Regular (gradeSite w t) ↔
      VerbAlternation.regularRun (gradeSite w (proposal w)) = true ∧ t = proposal w := by
    rw [← VerbAlternation.exactRegular.iff_spec]
    simp [VerbAlternation.regularRun,VerbAlternation.applyGrade,gradeSite,proposal,and_assoc]
  simp only [Grade,h,grade]
  split <;> simp_all

def origin (w : PastStems.Word) : StemElisions.UOrigin :=
  if w.slot == .u then .u else .otherAffix

def maker (c : Cell) (w : PastStems.Word) (g z : Text) : StemElisions.Make :=
  {prior := [],base := g ++ signText w.slot,origin := origin w,karoti := w.source == .lex "kṛñ",
   history := ending c,visible := .visible (ending c).sounds,out := z}

def shift (c : Cell) (w : PastStems.Word) (g : Text) :=
  let base := g ++ signText w.slot
  if StemElisions.toU (maker c w g (base.set 1 'u')) then base.set 1 'u' else base

def Shift (c : Cell) (w : PastStems.Word) (g z : Text) :=
  StemElisions.ToU (maker c w g z) ∨
    ((∀ t, ¬StemElisions.ToU (maker c w g t)) ∧ z = g ++ signText w.slot)

theorem shift_iff (c : Cell) (w : PastStems.Word) (g z : Text) :
    Shift c w g z ↔ z = shift c w g := by
  let p := (g ++ signText w.slot).set 1 'u'
  have h (t : Text) : StemElisions.ToU (maker c w g t) ↔
      StemElisions.toU (maker c w g p) = true ∧ t = p := by
    rw [← StemElisions.exactToU.iff_spec]
    simp [StemElisions.toU,maker,p]
  simp only [Shift,h]
  change _ ↔ z = if StemElisions.toU (maker c w g p) then p else g ++ signText w.slot
  split <;> simp_all

def edge (c : Cell) (w : PastStems.Word) (s : Text) : StemElisions.UEdge :=
  {left := s.dropLast,last := s.getLast?.getD '?',origin := origin w,
   karoti := w.source == .lex "kṛñ",following := ending c}

def classSite (c : Cell) (s z : Text) : VerbAlternation.Site :=
  {left := s.dropLast, trial := s.getLast?.getD '?', right := [],
   a := {text := (ending c).sounds,cls := .sarva,tin := true,
         marks := if Retention.fromClass (transfer c) then [.ng] else []},out := z}

theorem no_outer_grade (c : Cell) (s z : Text) :
    ¬VerbAlternation.Regular (classSite c s z) := by
  rw [← VerbAlternation.exactRegular.iff_spec]
  cases c <;> exact Bool.false_ne_true

/-! ## Resolve the two prescriptions at the very same u -/

open StemElisions in
def Eligible (e : UEdge) (z : Text) :=
  DoMV ⟨e,z⟩ ∨ ((∀ t, ¬DoMV ⟨e,t⟩) ∧
    (UOption ⟨e,z⟩ ∨ ((∀ t, ¬UOption ⟨e,t⟩) ∧ z = e.left ++ [e.last])))

def choices (e : StemElisions.UEdge) : List Text :=
  let full := e.left ++ [e.last]
  if StemElisions.doMV ⟨e,e.left⟩ then [e.left]
  else if StemElisions.uOption ⟨e,e.left⟩ then [e.left,full]
  else [full]

open StemElisions in
theorem choices_iff (e : UEdge) (z : Text) : z ∈ choices e ↔ Eligible e z := by
  have a (t : Text) : DoMV ⟨e,t⟩ ↔ doMV ⟨e,e.left⟩ = true ∧ t = e.left := by
    rw [exactDoMV.iff_spec]
    simp [DoMV,Obligatory,and_assoc]
  have b (t : Text) : UOption ⟨e,t⟩ ↔ uOption ⟨e,e.left⟩ = true ∧
      (t = e.left ∨ t = e.left ++ [e.last]) := by
    rw [exactUOption.iff_spec]
    simp [UOption,and_assoc]
  simp only [Eligible,a,b,choices]
  by_cases k : doMV ⟨e,e.left⟩ = true <;>
    by_cases j : uOption ⟨e,e.left⟩ = true <;> simp [k,j]
  exact fun _ h => .inr h

theorem choice_count (e : StemElisions.UEdge) :
    (choices e).length = 1 ∨ (choices e).length = 2 := by
  unfold choices
  split
  · exact .inl rfl
  · split
    · exact .inr rfl
    · exact .inl rfl

def contact (c : Cell) (out : WordEndings.Vocalic) : ConsonantChoice.LengthSite :=
  {earlier := [.k],focus := .u,remaining := [.r],right := [onset c,.a,.s],out}

def settle (c : Cell) (z : Text) :=
  if z == ['k','u','r'] && ConsonantChoice.longContact (contact c .uu) &&
      !ConsonantChoice.inhibitLength (contact c .u) then ['k','U','r'] else z

def Settled (c : Cell) (before after : Text) :=
  (before = ['k','u','r'] →
    ConsonantChoice.LongContactSpec (contact c .uu) ∧
    ConsonantChoice.InhibitLengthSpec (contact c .u)) ∧ after = before

theorem kur_veto (c : Cell) (z t : Text) : Settled c z t ↔ t = settle c z := by
  have grant : ConsonantChoice.longContact (contact c .uu) = true := by cases c <;> rfl
  have veto : ConsonantChoice.inhibitLength (contact c .u) = true := by cases c <;> rfl
  simp [Settled,settle,← ConsonantChoice.exactLongContact.iff_spec,
    ← ConsonantChoice.exactInhibitLength.iff_spec,grant,veto]

/-! ## Retain the witnesses at the handoff to the final-as grammar -/

structure Trace where
  cell : Cell
  placement : PastStems.Word
  graded : Text
  weak : Text
  exposed : Text
  settled : Text

def alternatives (c : Cell) (w : PastStems.Word) :=
  choices (edge c w (shift c w (grade w)))

def record (c : Cell) (w : PastStems.Word) (z : Text) : Trace :=
  ⟨c,w,grade w,shift c w (grade w),z,settle c z⟩

def preAS (c : Cell) (z : Text) := String.mk (z ++ (ending c).sounds.take 1)

def site (c : Cell) (z : Text) : Ru.Site :=
  {body := (Phonemes.slpToIAST? (preAS c (settle c z))).getD ""}

/-- The computed marker history rules out every out-of-alphabet fallback.
Both alternatives have to convert successfully, even the longer one. -/
theorem transcribed {r : Root} {c : Cell} {w : PastStems.Word}
    (p : Placement r c w) {z : Text} (h : z ∈ alternatives c w) :
    Phonemes.slpToIAST? (preAS c (settle c z)) = some (site c z).body := by
  rw [← placed_iff,one_sign,List.mem_singleton] at p
  subst w
  have menu (e : StemElisions.UEdge) (t : Text) (ht : t ∈ choices e) :
      t = e.left ∨ t = e.left ++ [e.last] := by
    unfold choices at ht
    split at ht
    · exact .inl (List.mem_singleton.mp ht)
    · split at ht
      · simpa using ht
      · exact .inr (List.mem_singleton.mp ht)
  rcases menu _ _ h with rfl | rfl <;> cases r <;> cases c <;> rfl

def derive (x : Input) : List (Trace × Ru.Site) :=
  (select x).toList.flatMap fun c =>
    (signs x.root c).flatMap fun w =>
      (alternatives c w).map fun z => (record c w z,site c z)

def Evidence (x : Input) (t : Trace) (i : Ru.Site) :=
  Admitted x t.cell ∧ Ending t.cell ∧ Placement x.root t.cell t.placement ∧
  Sign t.placement.slot ∧ Grade t.placement t.graded ∧
  Shift t.cell t.placement t.graded t.weak ∧
  (∀ z, ¬VerbAlternation.Regular (classSite t.cell t.weak z)) ∧
  Eligible (edge t.cell t.placement t.weak) t.exposed ∧
  Settled t.cell t.exposed t.settled ∧
  ∃ b, Phonemes.slpToIAST? (preAS t.cell t.settled) = some b ∧ i = {body := b}

-- connects: Panini.Certified.PastStems | Panini.Certified.StemElisions | evidence_iff | Carry the placed u or śnu through inner guṇa, weak-stem substitution and the resolved deletion alternatives.
-- connects: Panini.Certified.StemElisions | Panini.Certified.ConsonantChoice | evidence_iff | At the contact exposed by loss after kṛ the length veto defeats the general length proposal.
theorem evidence_iff (x : Input) (t : Trace) (i : Ru.Site) :
    (t,i) ∈ derive x ↔ Evidence x t i := by
  simp only [derive,List.mem_flatMap,Option.mem_toList,Option.mem_def,List.mem_map,
    selection,placed_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨c,h,w,p,z,k,rfl,rfl⟩
    exact ⟨h,ending_ok c,p,sign_ok p,(grade_iff ..).mpr rfl,(shift_iff ..).mpr rfl,
      no_outer_grade _ _,(choices_iff ..).mp k,(kur_veto ..).mpr rfl,_,transcribed p k,rfl⟩
  · obtain ⟨c,w,g,s,z,a⟩ := t
    rintro ⟨h,_,p,_,hg,hs,_,hz,ha,b,hb,rfl⟩
    change Grade w g at hg
    obtain rfl := (grade_iff ..).mp hg
    change Shift c w (grade w) s at hs
    obtain rfl := (shift_iff ..).mp hs
    change Settled c z a at ha
    obtain rfl := (kur_veto ..).mp ha
    have m : z ∈ alternatives c w := (choices_iff ..).mpr hz
    have eq : b = (site c z).body := Option.some.inj (hb.symm.trans (transcribed p m))
    subst b
    exact ⟨c,h,w,p,z,m,rfl,rfl⟩

theorem progress (x : Input) : Domain x ↔ ∃ t i, Evidence x t i := by
  rw [domain_iff]
  constructor
  · rintro ⟨c,h⟩
    let w := placed x.root c
    have a : (alternatives c w).length = 1 ∨ (alternatives c w).length = 2 :=
      choice_count _
    have nz : 0 < (alternatives c w).length := by omega
    obtain ⟨z,m⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos nz)
    refine ⟨record c w z,site c z,(evidence_iff ..).mp ?_⟩
    rw [derive,(selection ..).mpr h,Option.toList_some,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,one_sign,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact List.mem_map.mpr ⟨z,m,rfl⟩
  · exact fun ⟨t,_,h⟩ => ⟨t.cell,h.1⟩

def stems : Pass Input Trace Ru.Site :=
  ⟨Domain,Evidence,derive,evidence_iff,progress⟩

def grammar := stems.chain (Ru.grammar Ru.chosen) (fun _ _ _ _ => trivial)

def Reading (x : Input) (word : String) :=
  ∃ t i, Evidence x t i ∧ word = i.body ++ "aḥ"

-- connects: Panini.Whole.Agreement | Panini.Whole.RuGrammar | word_iff | The controller chooses the audible ending whose left contact determines class-vowel loss and whose remaining final as reaches pause.
theorem word_iff (x : Input) (word : String) :
    word ∈ grammar.outputs x ↔ Reading x word := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨t,i,u⟩,h,k⟩
    change Evidence x t i at h
    change Ru.Permitted Ru.chosen i u ∧ word = Ru.write i u at k
    obtain ⟨b,_,hi⟩ := h.2.2.2.2.2.2.2.2.2
    refine ⟨t,i,h,?_⟩
    subst i
    have q : u = .breath := k.1
    rw [q] at k
    exact k.2
  · rintro ⟨t,i,h,q⟩
    obtain ⟨b,_,hi⟩ := h.2.2.2.2.2.2.2.2.2
    subst i
    exact ⟨(t,{body := b},.breath),h,rfl,q⟩

theorem productive (x : Input) : Domain x ↔ ∃ word, word ∈ grammar.outputs x := by
  rw [progress]
  constructor
  · rintro ⟨t,i,h⟩
    exact ⟨_,(word_iff ..).mpr ⟨t,i,h,rfl⟩⟩
  · rintro ⟨word,m⟩
    obtain ⟨t,i,h,_⟩ := (word_iff ..).mp m
    exact ⟨t,i,h⟩

def realize (c : Cell) (z : Text) := (site c z).body ++ "aḥ"

theorem forms (x : Input) :
    grammar.outputs x = match select x with
    | none => []
    | some c => (alternatives c (placed x.root c)).map (realize c) := by
  have stop (c : Cell) (z : Text) :
      (Ru.grammar Ru.chosen).outputs (site c z) = [realize c z] := by
    rw [Ru.actual,Ru.schedule]
    rfl
  rw [grammar,Pass.outputs_chain]
  change ((derive x).map Prod.snd).flatMap _ = _
  rw [derive]
  cases select x with
  | none => rfl
  | some c =>
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      one_sign,List.map_map,Function.comp_def,List.flatMap_map]
    induction alternatives c (placed x.root c) with
    | nil => rfl
    | cons z zs ih =>
      rw [List.flatMap_cons,ih,List.map_cons]
      simp only [stop,List.singleton_append]

/-- All phases are acyclic. The only input-sized scan is over the
calendar's finite list of spans. One ending and one sign feed up to
two edits. The final-as pass is deterministic at this boundary. -/
theorem bound (x : Input) : (grammar.outputs x).length ≤ 2 := by
  rw [forms]
  cases select x with
  | none => exact Nat.zero_le _
  | some c =>
    rw [List.length_map]
    have a : (alternatives c (placed x.root c)).length = 1 ∨
        (alternatives c (placed x.root c)).length = 2 := choice_count _
    omega

/-- Exactly which cells actually realize the option, including its
absence in the cluster case and when the ending begins in t. -/
theorem branching (x : Input) (c : Cell) (h : Admitted x c) :
    (grammar.outputs x).length = 2 ↔
      (x.root = .tan ∨ x.root = .su) ∧ c ≠ .thirdDual := by
  rw [forms,(selection ..).mpr h]
  cases x.root <;> cases c <;> decide

theorem distinct (x : Input) : (grammar.outputs x).Nodup := by
  rw [forms]
  cases select x with
  | none => exact List.nodup_nil
  | some c => cases x.root <;> cases c <;> decide

open StemElisions in
/-- The option really would offer retention at the kṛ site. It is
the narrower prescription that removes this path. -/
theorem conflict (c : Cell) (h : c ≠ .thirdDual) :
    let w := placed .kr c
    let e := edge c w (shift c w (grade w))
    UOption ⟨e,['k','u','r','u']⟩ ∧ DoMV ⟨e,['k','u','r']⟩ ∧
      ¬ Eligible e ['k','u','r','u'] := by
  dsimp only
  rw [← exactUOption.iff_spec,← exactDoMV.iff_spec,← choices_iff]
  cases c
  · decide
  · decide
  · exact (h rfl).elim

def sample (r : Root) (n : Nat) : Input :=
  {root := r,actor := ⟨17,n⟩,link := some ⟨.asmad,17,.understood⟩,
   time := {now := 3,dawn := 0,recent := 0,first := ⟨1,some 4⟩}}

theorem examples :
    grammar.outputs (sample .kr 2) = ["kurvaḥ"] ∧
    grammar.outputs (sample .kr 5) = ["kurmaḥ"] ∧
    grammar.outputs {sample .kr 2 with link := none} = ["kurutaḥ"] ∧
    grammar.outputs (sample .su 2) = ["sunvaḥ","sunuvaḥ"] ∧
    grammar.outputs (sample .tan 5) = ["tanmaḥ","tanumaḥ"] ∧
    grammar.outputs (sample .sak 2) = ["śaknuvaḥ"] := by
  simp only [forms]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem blocked :
    ¬Reading (sample .kr 2) "kuruvaḥ" ∧
    ¬Reading (sample .kr 2) "kūrvaḥ" ∧
    ¬Reading (sample .kr 2) "karvaḥ" ∧
    ¬Reading (sample .su 2) "suvaḥ" ∧
    ¬Reading (sample .sak 2) "śaknvaḥ" ∧
    ¬Reading {sample .kr 2 with link := none} "kurtaḥ" := by
  obtain ⟨a,_,b,c,_,d⟩ := examples
  simp only [← word_iff,a,b,c,d]
  decide

theorem rejected :
    grammar.outputs (sample .kr 1) = [] ∧
    grammar.outputs {sample .kr 2 with meaning := .object} = [] ∧
    grammar.outputs {sample .su 2 with series := .atmane} = [] ∧
    grammar.outputs {sample .tan 4 with link := some ⟨.asmad,18,.understood⟩} = [] ∧
    grammar.outputs {sample .tan 4 with time := {(sample .tan 4).time with now := 6}} = [] := by
  simp only [forms]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.RootLoss
