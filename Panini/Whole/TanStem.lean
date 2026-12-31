import Panini.Whole.Pass
import Panini.Whole.Agreement
import Panini.Whole.NayaSign
import Panini.Certified.Tense
import Panini.Certified.StemChanges
import Panini.Certified.StemElisions
import Panini.Certified.VerbAlternation

/-!
# Śnā and śnu between an anidit root and its own ending

Unprefixed agentive laṭ, third singular and dual, with ordinary
parasmaipada independently licensed. One analysed controller and at
most one pronoun associate. We take bandh 'bind' in kryādi, the four
sūtra entries in 3.1.82 and skuñ in āpravaṇa. The named entries get
both signs from 82 itself. The independent class grant for bandh is 81.
Scope ends at the joined SLP1 string before tripādī, hence dual -tas.
No claim about voice licensing, other lexical readings, transferred
roles, Vedic forms, prefixes, accent, recitation or external contact.

This extends the finite inventory beyond RootLoss (kṛ, tan, su, śak)
and PresentGrade's thematic roots. The bandha compounds of KeptCase
and the ud contact of LastContact do not derive these finite forms.
The two affixes have separate histories. Both signs lose ś and behave
as ṅit against the root. Only the ending controls the sign's vowel.
For the four bh-final roots we use underlying dental n as in the
Laghu-siddhānta-kaumudī citation and StemChanges, before assimilation.
Nyāsa on 82 explicitly uses 6.4.24. The vowel-final skuñ has no such
loss. The lexical keys carry the conventional m spelling separately.

* Kāśikā and Nyāsa on the class grant, retention of both signs, forms
  and the underlying nasal
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.81.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.82.htm
* Puṣpā Dīkṣita, Dhātupāṭha, kryādi anidit consonant finals, entry 1509
  https://sanskritfromhome.in/wp-content/uploads/tinantaprakriya/Dhaatupaatha/DrPushpaDixit-DhaatuPaatha_new.pdf#page=44
* Kāśikā on apit, nasal loss, the consonant exception to ā loss and guṇa
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.4.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.24.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.113.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
-/
namespace Panini.Whole.TanStem
open Batch Certified Derivation Grammar
open B008 (Phone oral)
open PastStems (Word)
abbrev Text := List Char

inductive Root where
  | bandh | stambh | stumbh | skambh | skumbh | sku
  deriving DecidableEq

def entry : Root → String
  | .bandh => "bandh.bind"
  | .stambh => "stambhu.sūtra" | .stumbh => "stumbhu.sūtra"
  | .skambh => "skambhu.sūtra" | .skumbh => "skumbhu.sūtra"
  | .sku => "skuñ.āpravaṇa"

def shape : Root → PastStems.Spelling
  | .bandh => .vocalized [.c "b"] .a ["n","dh"]
  | .stambh => .vocalized [.c "s",.c "t"] .a ["n","bh"]
  | .stumbh => .vocalized [.c "s",.c "t"] .u ["n","bh"]
  | .skambh => .vocalized [.c "s",.c "k"] .a ["n","bh"]
  | .skumbh => .vocalized [.c "s",.c "k"] .u ["n","bh"]
  | .sku => .vocalized [.c "s",.c "k"] .u []

def encode : PastStems.Sound → Char
  | .c "b" => 'b' | .c "dh" => 'D' | .c "bh" => 'B'
  | .c "s" => 's' | .c "t" => 't' | .c "k" => 'k' | .c "n" => 'n'
  | .v .a => 'a' | .v .u => 'u' | _ => '?'

structure Input where
  root : Root
  actor : Personal.Party
  time : Tense.Calendar
  link : Option B018.Associate := none
  series : B018.Pada := .parasmai
  meaning : PastStems.Use := .agent
  current : Option PastStems.Marker := none

inductive Cell where
  | sg | du
  deriving DecidableEq

def number : Cell → B018.Vacana
  | .sg => .eka | .du => .dvi

def slot (c : Cell) : Personal.Agreement := ⟨.prathama, number c⟩
def assigned (c : Cell) := Agreement.make .parasmai .prathama (number c)
def tin (c : Cell) := Markers.ending .parasmai (Personal.slot (slot c))
def audible (c : Cell) := (Markers.spell (Markers.audible (tin c))).toList

def label (c : Cell) : Absolutives.Designation :=
  {basis := .dhatoh, personal := some (.lat,⟨.parasmai,.third,if c = .sg then .sg else .du⟩),
   markers := (Markers.spell (Markers.deleted (tin c))).toList, out := [.sarvadhatuka]}

def endingTransfer (c : Cell) :=
  Naya.assignNg (label c) .t ((label c).markers.contains 'p')

theorem ending_history (c : Cell) :
    Markers.spell (Markers.source (tin c)) = (assigned c).citation ∧
    audible c = (Personal.realize .lat (slot c) .parasmai).ending.toList ∧
    Absolutives.SarvaSpec (label c) ∧
    (Retention.classSpec (endingTransfer c) ↔ c = .du) := by
  refine ⟨?_,congrArg String.toList (Markers.realized (slot c) .parasmai).1,
    (Absolutives.exactSarva.iff_spec _).mp ?_,?_⟩
  · cases c <;> rfl
  · cases c <;> rfl
  · rw [← Retention.exactClass.iff_spec]
    cases c <;> decide

def seed (q : Input) (c : Cell) : PastStems.Input :=
  {root := .lex (entry q.root), form := shape q.root,
   gana := if q.root = .bandh then .kri else .other "named",
   current := q.current, meaning := q.meaning, next := .other (assigned c).citation,
   sarva := Absolutives.assigns (label c) .sarvadhatuka}

def locate : Option Personal.Agreement → Option Cell
  | some ⟨.prathama,.eka⟩ => some .sg
  | some ⟨.prathama,.dvi⟩ => some .du
  | _ => none

theorem locate_iff (p : Option Personal.Agreement) (c : Cell) :
    locate p = some c ↔ p = some (slot c) := by
  rcases p with _ | ⟨a,b⟩
  · simp [locate]
  · cases a <;> cases b <;> cases c <;> decide

def pick (q : Input) :=
  (locate (Personal.controller q.actor q.link)).filter fun c =>
    Tense.ongoing {time := q.time,result := .give .lat} && q.series == .parasmai &&
    q.meaning != .objectAgent && PastStems.run PastStems.sap (PastStems.trial (seed q c) .sap)

def Frame (q : Input) :=
  Tense.Present q.time ∧ q.series = .parasmai ∧ q.meaning = .agent ∧ q.current = none

def Licensed (q : Input) (c : Cell) :=
  Frame q ∧ Agreement.CertifiedChoice q.actor q.link .parasmai (assigned c)

def Domain (q : Input) :=
  Frame q ∧ B018.agree q.actor.id q.link = .prathama ∧ (q.actor.count = 1 ∨ q.actor.count = 2)

-- connects: Panini.Whole.Agreement | Panini.Certified.PastStems | pick_iff | Only the counted third-person slot with an available general agent grant reaches the class exceptions.
theorem pick_iff (q : Input) (c : Cell) : pick q = some c ↔ Licensed q c := by
  have sv := (Absolutives.exactSarva.iff_spec _).mpr (ending_history c).2.2.1
  have g : PastStems.Gives (PastStems.trial (seed q c) .sap) .sap :=
    (PastStems.shape_iff _ _ _ _ _).mp rfl
  have ac : Agreement.CertifiedChoice q.actor q.link .parasmai (assigned c) ↔
      Personal.controller q.actor q.link = some (slot c) := by
    rw [Agreement.controls]
    exact and_iff_left rfl
  simp only [pick,Option.filter_eq_some,Option.mem_def,locate_iff,Bool.and_eq_true,beq_iff_eq,
    Tense.exactPresent.iff_spec,Tense.OngoingLaw,PastStems.exactSap.iff_spec,PastStems.Sap,
    g,and_true,Licensed,ac]
  simp only [PastStems.Stem,PastStems.Vacant,PastStems.Agent,PastStems.trial,seed,sv,Frame]
  cases q.meaning <;> simp [and_assoc,and_comm,and_left_comm]

theorem domain_iff (q : Input) : Domain q ↔ ∃ c, Licensed q c := by
  have pair (f : Cell → Prop) : (∃ c, f c) ↔ f .sg ∨ f .du := by
    constructor
    · rintro ⟨c,h⟩
      cases c <;> simp [h]
    · rintro (h|h)
      · exact ⟨_,h⟩
      · exact ⟨_,h⟩
  simp only [pair,Licensed,Agreement.controls,assigned,Agreement.make,Personal.controller_iff,
    number,Personal.CountFits,and_true,Domain]
  simp [← and_or_left,eq_comm]

def specific (x : PastStems.Input) :=
  PastStems.stambh x ++ PastStems.forClass .kri .sna x

def Grant (x : PastStems.Input) (w : Word) :=
  PastStems.Stambh ⟨x,w⟩ ∨ PastStems.Kryadi ⟨x,w⟩

theorem specific_iff (x : PastStems.Input) (w : Word) : w ∈ specific x ↔ Grant x w := by
  simp only [specific,List.mem_append,Grant,← PastStems.exactStambh.iff_spec,
    ← PastStems.exactKryadi.iff_spec,PastStems.run_iff]

def choose (x : PastStems.Input) :=
  if (specific x).isEmpty then PastStems.sap x else specific x

def placed (x : PastStems.Input) (m : PastStems.Marker) := PastStems.execute x (.put m)

theorem inventory {q : Input} {c : Cell} (h : Licensed q c) :
    specific (seed q c) =
      if q.root = .bandh then [placed (seed q c) .sna]
      else [placed (seed q c) .snu,placed (seed q c) .sna] := by
  have hs : PastStems.stem (seed q c) = true :=
    (PastStems.stem_iff _).mpr ⟨⟨(Absolutives.exactSarva.iff_spec _).mpr
      (ending_history c).2.2.1,h.1.2.2.2⟩,.inl h.1.2.2.1⟩
  simp only [specific,PastStems.stambh,PastStems.forClass,hs,Bool.true_and]
  unfold seed
  cases q.root <;> rfl

theorem priority {q : Input} {c : Cell} (h : Licensed q c) :
    choose (seed q c) = specific (seed q c) ∧
    ∀ w, w ∈ choose (seed q c) ↔ Grant (seed q c) w := by
  have ne : (specific (seed q c)).isEmpty = false := by
    rw [inventory h]
    split <;> rfl
  simp only [choose,ne,Bool.false_eq_true,if_false,specific_iff,true_and,iff_self,implies_true]

structure Block where
  cell : Cell
  base : Text
  sign : PastStems.Marker

def read (c : Cell) (w : Word) : Block := ⟨c,w.left.map encode,w.slot⟩

def prepare (q : Input) :=
  (pick q).toList.flatMap fun c =>
    (choose (seed q c)).map fun w => ((c,w),read c w)

def Prepared (q : Input) (p : Cell × Word) (b : Block) :=
  Licensed q p.1 ∧ Grant (seed q p.1) p.2 ∧ read p.1 p.2 = b

theorem prepare_iff (q : Input) (p : Cell × Word) (b : Block) :
    (p,b) ∈ prepare q ↔ Prepared q p b := by
  rcases p with ⟨c,w⟩
  simp only [prepare,List.mem_flatMap,Option.mem_toList,Option.mem_def,pick_iff,List.mem_map,Prod.mk.injEq,
    Prepared]
  constructor
  · rintro ⟨_,h,_,hw,⟨rfl,rfl⟩,rfl⟩
    exact ⟨h,((priority h).2 _).mp hw,rfl⟩
  · rintro ⟨h,g,rfl⟩
    exact ⟨_,h,w,((priority h).2 _).mpr g,⟨rfl,rfl⟩,rfl⟩

def start : Pass Input (Cell × Word) Block where
  accepts := Domain
  allows := Prepared
  run := prepare
  checked := prepare_iff
  progress := by
    intro q
    rw [domain_iff]
    constructor
    · rintro ⟨c,h⟩
      refine ⟨(c,placed (seed q c) .sna),_,h,?_,rfl⟩
      rw [← specific_iff,inventory h]
      split <;> simp
    · rintro ⟨⟨c,w⟩,b,h,_,_⟩
      exact ⟨c,h⟩

/-! The checked marker log supplies the sign's audible n and vowel
and, separately, the deleted ś which establishes its class. -/

def teaching : PastStems.Marker → List Phone
  | .sna => [.c .sh,.c (.stop .dental .nasal),oral .aa]
  | .snu => [.c .sh,.c (.stop .dental .nasal),oral .u]
  | _ => []

def log (m : PastStems.Marker) := Markers.parse (.affix false false) (teaching m)

def signLabel (m : PastStems.Marker) : Absolutives.Designation :=
  {basis := .dhatoh, personal := none, markers := (Markers.spell (Markers.deleted (log m))).toList,
   out := [.sarvadhatuka]}

def signTransfer (m : PastStems.Marker) :=
  Naya.assignNg (signLabel m) .n ((signLabel m).markers.contains 'p')

def residue (m : PastStems.Marker) :=
  (Markers.spell (Markers.audible (log m))).toList.map fun ch => if ch = 'ā' then 'A' else ch

def Recognized (m : PastStems.Marker) := m = .sna ∨ m = .snu

-- connects: Panini.Certified.ItMarkers | Panini.Certified.Retention | sign_history | Deleted ś makes the intervening class affix effective as ṅit even when the following tip is pit.
theorem sign_history {m : PastStems.Marker} (h : Recognized m) :
    ItMarkers.startSpec ItMarkers.lashakuSpec
      {domain := .affix false false,text := teaching m,pos := 0,span := [.c .sh]} ∧
    Absolutives.SarvaSpec (signLabel m) ∧ Retention.classSpec (signTransfer m) ∧
    residue m = ['n',if m = .sna then 'A' else 'u'] := by
  refine ⟨(ItMarkers.exactLashaku.iff_spec _).mp ?_,(Absolutives.exactSarva.iff_spec _).mp ?_,
    (Retention.exactClass.iff_spec _).mp ?_,?_⟩
  all_goals rcases h with rfl|rfl <;> rfl

/-- An operation displaces its fallback only when it can actually
produce an output at this site. -/
def Prefer (p f : Text → Prop) (z : Text) :=
  p z ∨ ((¬ ∃ t, p t) ∧ f z)

private theorem prefer_iff {p f : Text → Prop} {test : Bool} {a d : Text}
    (checked : test = true ↔ p a) (only : ∀ y, p y → y = a)
    (rest : ∀ y, f y ↔ y = d) (z : Text) :
    Prefer p f z ↔ z = if test then a else d := by
  unfold Prefer
  by_cases h : test = true
  · have hp := checked.mp h
    rw [if_pos h]
    exact ⟨fun k => k.elim (only _) (fun k => (k.1 ⟨_,hp⟩).elim),
      fun e => .inl (e.symm ▸ hp)⟩
  · have no : ¬ ∃ t, p t := by
      rintro ⟨t,u⟩
      exact h (checked.mpr ((only t u) ▸ u))
    simp only [if_neg h,no,not_false_eq_true,true_and,rest]
    exact or_iff_right (fun u => no ⟨_,u⟩)

def middle (b : Block) (z : Text) : StemChanges.Middle :=
  {left := b.base.dropLast.dropLast, penult := b.base.dropLast.getLast?.getD '?',
   last := b.base.getLast?.getD '?',
   following := {tag := .other, sounds := residue b.sign,
                 marks := if Retention.fromClass (signTransfer b.sign) then ['N'] else []},
   out := z}

def remove (b : Block) := b.base.dropLast.dropLast ++ [b.base.getLast?.getD '?']

def shorten (b : Block) :=
  if StemChanges.edit StemChanges.Middle.applicable .drop (middle b (remove b)) then
    remove b else b.base

def Nasal (b : Block) :=
  Prefer (fun z => StemChanges.RegularN (middle b z)) (fun z => z = b.base)

theorem shorten_iff (b : Block) (z : Text) : Nasal b z ↔ z = shorten b := by
  exact prefer_iff (StemChanges.exactRegularN.iff_spec (middle b (remove b)))
    (fun _ h => h.2.2.2) (fun _ => Iff.rfl) z

def following (c : Cell) : StemElisions.Affix :=
  {sounds := audible c, marks := if Retention.fromClass (endingTransfer c) then ['N'] else [],
   series := if Absolutives.assigns (label c) .sarvadhatuka then .sarva else .other}

def preVowel (b : Block) (n : Text) := n ++ (residue b.sign).dropLast
def vowel (b : Block) := (residue b.sign).getLast?.getD '?'

def longSite (b : Block) (n z : Text) : StemElisions.Long :=
  {left := preVowel b n,last := vowel b,sna := b.sign == .sna,
   following := following b.cell,out := z}

def gradeSite (b : Block) (n z : Text) : VerbAlternation.Site :=
  {left := preVowel b n, trial := vowel b, right := [],
   a := {text := audible b.cell, tin := true,
         cls := if (following b.cell).series == .sarva then .sarva else .other,
         marks := if (following b.cell).marks.contains 'N' then [.ng] else [.p]},
   out := z}

def grade (b : Block) (n : Text) := preVowel b n ++ B175.guna (vowel b)

def vary (b : Block) (n : Text) :=
  let p := preVowel b n
  if StemElisions.runFinal StemElisions.longI [['I']] (longSite b n (p ++ ['I'])) then p ++ ['I']
  else if StemElisions.runFinal StemElisions.longSite [[]] (longSite b n p) then p
  else if VerbAlternation.regularRun (gradeSite b n (grade b n)) then grade b n
  else n ++ residue b.sign

def Change (b : Block) (n : Text) :=
  Prefer (fun z => StemElisions.LongI (longSite b n z))
    (Prefer (fun z => StemElisions.DropLong (longSite b n z))
      (Prefer (fun z => VerbAlternation.Regular (gradeSite b n z)) (fun z => z = n ++ residue b.sign)))

-- connects: Panini.Certified.StemElisions | Panini.Certified.VerbAlternation | vary_iff | Before the selected ending, the consonant exception precedes loss and only the surviving eligible vowel takes ordinary guṇa.
theorem vary_iff (b : Block) (n z : Text) : Change b n z ↔ z = vary b n := by
  have unique (y : Text) (h : VerbAlternation.Regular (gradeSite b n y)) : y = grade b n := by
    have t := (VerbAlternation.exactRegular.iff_spec _).mpr h
    simp only [VerbAlternation.regularRun,VerbAlternation.applyGrade,
      Bool.and_eq_true,beq_iff_eq] at t
    simpa only [gradeSite,List.append_nil,grade] using t.2.2
  exact prefer_iff (StemElisions.exactLongI.iff_spec (longSite b n (preVowel b n ++ ['I'])))
    (fun _ h => h.2.2.2)
    (prefer_iff (StemElisions.exactDropLong.iff_spec (longSite b n (preVowel b n)))
      (fun _ h => h.2)
      (prefer_iff (VerbAlternation.exactRegular.iff_spec (gradeSite b n (grade b n)))
        unique (fun _ => Iff.rfl))) z

def finish (b : Block) :=
  if b.sign == .sna || b.sign == .snu then
    [(shorten b,vary b (shorten b) ++ audible b.cell)] else []

def Finished (b : Block) (n y : Text) :=
  Recognized b.sign ∧ Nasal b n ∧ ∃ z, Change b n z ∧ y = z ++ audible b.cell

theorem finish_iff (b : Block) (n y : Text) : (n,y) ∈ finish b ↔ Finished b n y := by
  simp [finish,Finished,Recognized,shorten_iff,vary_iff]
  intro _ h
  rw [h]

def last : Pass Block Text Text where
  accepts b := Recognized b.sign
  allows := Finished
  run := finish
  checked := finish_iff
  progress := by
    intro b
    exact ⟨fun h => ⟨_,_,h,(shorten_iff _ _).mpr rfl,_,(vary_iff _ _ _).mpr rfl,rfl⟩,
      fun ⟨_,_,h,_,_⟩ => h⟩

theorem safe : start.Feeds last := by
  rintro q ⟨c,w⟩ b ⟨_,g,rfl⟩
  change Recognized w.slot
  rcases g with ⟨_,_,g|g⟩|⟨_,_,g⟩
  · exact .inr g.2.2.2.1
  · exact .inl g.2.2.2.1
  · exact .inl g.2.2.2.1

def grammar := start.chain last safe
def forms (q : Input) := grammar.outputs q

/-- The criterion quantifies over an assigned cell, a fully marked
class word, the root after any loss, and the inflected stem.
No search function occurs in the criterion. -/
def Reading (q : Input) (y : Text) :=
  ∃ c w n z, Licensed q c ∧ Grant (seed q c) w ∧
    Nasal (read c w) n ∧ Change (read c w) n z ∧ y = z ++ audible c

-- connects: Panini.Certified.PastStems | Panini.Certified.StemChanges | forms_iff | The actual class choice feeds anidit loss, then the surviving base and sign feed the ending-specific vowel decision.
theorem forms_iff (q : Input) (y : Text) : y ∈ forms q ↔ Reading q y := by
  rw [forms,Pass.realizes]
  constructor
  · rintro ⟨⟨⟨c,w⟩,b,n⟩,⟨h,g,u⟩,_,s,z,v,e⟩
    change read c w = b at u
    subst b
    exact ⟨c,w,n,z,h,g,s,v,e⟩
  · rintro ⟨c,w,n,z,h,g,s,v,e⟩
    have p : Prepared q (c,w) (read c w) := ⟨h,g,rfl⟩
    exact ⟨((c,w),_,n),p,safe q _ _ p,s,z,v,e⟩

theorem progress (q : Input) : Domain q ↔ ∃ y, Reading q y := by
  change grammar.accepts q ↔ _
  rw [grammar.progress]
  simp only [← forms_iff,forms,Pass.realizes]
  exact exists_comm

theorem continues {q : Input} {p : Cell × Word} {b : Block} (h : Prepared q p b) :
    ∃ n y, ((p,b,n),y) ∈ grammar.run q :=
  Pass.continues start last safe ((prepare_iff q p b).mpr h)

/-! An independent closed description of the outputs and a sharp
bound on search. There is one controller decision, at most two class
words and one continuation per word. Calendar and marker scans operate
on finite input lists. No recursion on derivations or fuel is used. -/

def surviving : Root → Text
  | .bandh => "baD".toList
  | .stambh => "staB".toList | .stumbh => "stuB".toList
  | .skambh => "skaB".toList | .skumbh => "skuB".toList
  | .sku => "sku".toList

def expected (r : Root) (c : Cell) :=
  let a := surviving r ++ (if c = .sg then "nAti" else "nItas").toList
  let u := surviving r ++ (if c = .sg then "noti" else "nutas").toList
  if r = .bandh then [a] else [u,a]

private def issued (r : Root) (c : Cell) (m : PastStems.Marker) :=
  last.outputs ⟨c,(PastStems.spell (shape r)).map encode,m⟩

private theorem realized (r : Root) (c : Cell) :
    (if r = .bandh then issued r c .sna else issued r c .snu ++ issued r c .sna) =
      expected r c := by
  cases r <;> cases c <;> decide

theorem paradigm {q : Input} {c : Cell} (h : Licensed q c) :
    forms q = expected q.root c := by
  rw [forms,grammar,Pass.outputs_chain,← realized]
  change ((prepare q).map Prod.snd).flatMap last.outputs = _
  rw [prepare,(pick_iff _ _).mpr h]
  simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    (priority h).1,inventory h]
  split <;> simp only [List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,read,placed,PastStems.execute,PastStems.shape,seed,issued]

theorem bound (q : Input) : (forms q).length ≤ 2 := by
  cases h : pick q with
  | none =>
    rw [forms,grammar,Pass.outputs_chain]
    change (((prepare q).map Prod.snd).flatMap last.outputs).length ≤ 2
    simp [prepare,h]
  | some c =>
    rw [paradigm ((pick_iff _ _).mp h)]
    by_cases k : q.root = .bandh <;> simp [expected,k]

private def test (r : Root) (k : Nat) : Input :=
  {root := r,actor := ⟨17,k⟩,time := ⟨8,2,6,⟨7,some 2⟩,[]⟩}

theorem branching :
    forms (test .stambh 1) = ["staBnoti".toList,"staBnAti".toList] ∧
    forms (test .stambh 2) = ["staBnutas".toList,"staBnItas".toList] ∧
    forms (test .sku 1) = ["skunoti".toList,"skunAti".toList] ∧
    forms (test .bandh 2) = ["baDnItas".toList] := by decide

theorem controls :
    "baDnutas".toList ∉ forms (test .bandh 2) ∧
    "stanBnAti".toList ∉ forms (test .stambh 1) ∧
    "staBnotas".toList ∉ forms (test .stambh 2) ∧
    "staBntas".toList ∉ forms (test .stambh 2) ∧
    forms {test .sku 1 with current := some .sap} = [] ∧
    forms {test .sku 1 with meaning := .objectAgent} = [] ∧
    forms {test .sku 1 with time := ⟨10,2,6,⟨7,some 2⟩,[]⟩} = [] ∧
    forms (test .sku 3) = [] := by decide

end Panini.Whole.TanStem
