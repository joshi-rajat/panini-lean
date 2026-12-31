import Panini.Whole.CartDuty
import Panini.Whole.Address
import Panini.Certified.Bases
import Panini.Certified.VerbAlternation
import Panini.Certified.ConsonantChoice
import Panini.Certified.Pause

/-!
# One r-final base at the end of a pada and before a surviving suffix

Take the feminine root noun dhur in the analysis of the Kāśikā on 8.2.76
and 79. Its root extent dh-u-r is supplied. The ordinary inflectional
inputs have already been assigned case and number. We take nominative
singular and dual and instrumental dual at pause. The other input is a
CartDuty event. We follow **both** of its actual shaft attachments to
uninflected bearer stems. None of the inputs supplies a length decision.

At the same r we distinguish absence of a following sound after loss of s,
an overt dual vowel, and two kinds of consonantal contact. Before bhyām
both length conditions agree. Before ya the bha prohibition intervenes.
The surviving e of eya is a vowel and k of ḍhak already caused vṛddhi.
The dhur analysis, the absence of further intervening operations, and
sarvanāmasthāna of the two nominative endings are assumptions. The
marker-free au and bhyām use a fixed transcription. No other nominal
cells, derivation of dhur, independent stem selection, accent, external
sandhi, or full Tripādī ordering are claimed.

* Kāśikā on the two bearer suffixes and the actual dhurya prohibition
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.77.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.79.htm
* The two length proposals and the root-final examples
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.76.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.77.htm
* Bha, loss of a singleton ending, kit grade and final r at pause
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.18.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.118.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.15.htm
* Kale, A Higher Sanskrit Grammar §114, paradigm of dhur
  https://upload.wikimedia.org/wikipedia/commons/5/51/A_Higher_Sanskrt_Grammar_%28IA_in.ernet.dli.2015.408042%29.pdf#page=83
-/

namespace Panini.Whole.LongFinal

open Batch Certified
open B063 (Case Count)
open WordEndings (Vocalic)

abbrev Text := List Char

inductive Input where
  | noun (c : Case) (n : Count)
  | bearer (x : CartDuty.Request)

inductive Origin where
  | su | au | bhyam | added (m : CartDuty.Mark)
  deriving DecidableEq

structure Piece where
  tag : Origin
  body : Text
  deriving DecidableEq

def singular : Piece := ⟨.su,['s']⟩
def dual : Piece := ⟨.au,['O']⟩
def instrument : Piece := ⟨.bhyam,['B','y','A','m']⟩
def shortY : Piece := ⟨.added .yat,['y','a']⟩
def expanded : Piece := ⟨.added .dhak,['e','y','a']⟩

def Shaft (x : CartDuty.Request) :=
  CartDuty.Source x ∧ x.mode = .carrying .convey ∧ x.base = .simple "dhur"

def Nominal (c : Case) (n : Count) (p : Piece) :=
  (c = .nom ∧ n = .sg ∧ p = singular) ∨
  (c = .nom ∧ n = .du ∧ p = dual) ∨
  (c = .instr ∧ n = .du ∧ p = instrument)

def License : Input → Piece → Prop
  | .noun c n, p => Nominal c n p
  | .bearer x, p => Shaft x ∧ (p = shortY ∨ p = expanded)

def Domain : Input → Prop
  | .noun c n => (c = .nom ∧ (n = .sg ∨ n = .du)) ∨ (c = .instr ∧ n = .du)
  | .bearer x => Shaft x

def slot (c : Case) (n : Count) (s : String) :=
  Feminines.inflect ⟨.stem,"dhur",c,n,"dhur",s⟩

def inflections (c : Case) (n : Count) : List Piece :=
  if slot c n "su" && Address.strip "su" then [singular]
  else if slot c n "au" then [dual]
  else if c == .instr && slot c n "bhyām" then [instrument]
  else []

theorem inflections_iff (c : Case) (n : Count) (p : Piece) :
    p ∈ inflections c n ↔ Nominal c n p := by
  have citation (s : String) : slot c n s = true ↔ s = B063.sup c n := by
    rw [slot,Feminines.exactSup.iff_spec]
    simp [Feminines.isInflection,Feminines.Nominal]
  have strip : Address.strip "su" = true := (Address.stripped _).mpr rfl
  simp only [inflections,Bool.and_eq_true,citation,strip,beq_iff_eq]
  cases c <;> cases n <;> simp [Nominal,B063.sup]

/-- Filter by the ground actually established by the previous pass.
For example a yat from piercing a load cannot be reused for bearing it. -/
def attachments (x : CartDuty.Request) :=
  (CartDuty.derive.run x).filterMap fun ((g,_,_),y) =>
    if g == .shaft then some (Piece.mk (.added y.history.mark) y.sounds) else none

theorem at_shaft (x : CartDuty.Request) (a : CartDuty.Attachment) (y : CartDuty.Result) :
    ((.shaft,a,()),y) ∈ CartDuty.derive.run x ↔
      (CartDuty.Source x ∧ CartDuty.License x .shaft a.mark ∧ a = CartDuty.attach x a.mark) ∧
        y.history = a ∧ CartDuty.Visible a.base a.mark y.sounds := by
  rw [Pass.checked]
  rfl

theorem emit (x : CartDuty.Request) (m : CartDuty.Mark)
    (h : Shaft x) (k : m = .yat ∨ m = .dhak) :
    ⟨.added m,CartDuty.expose x.base m⟩ ∈ attachments x := by
  let a := CartDuty.attach x m
  let y : CartDuty.Result := ⟨a,CartDuty.expose x.base m⟩
  apply List.mem_filterMap.mpr
  refine ⟨((.shaft,a,()),y),(at_shaft x a y).mpr ?_,rfl⟩
  exact ⟨⟨h.1,⟨h.2.1,h.2.2,k⟩,rfl⟩,rfl,(CartDuty.exposed_iff _ _ _).mp rfl⟩

theorem attachments_iff (x : CartDuty.Request) (p : Piece) :
    p ∈ attachments x ↔ Shaft x ∧ (p = shortY ∨ p = expanded) := by
  constructor
  · intro h
    obtain ⟨⟨⟨g,a,⟨⟩⟩,y⟩,r,f⟩ := List.mem_filterMap.mp h
    change (if g == .shaft then some (Piece.mk (.added y.history.mark) y.sounds)
      else none) = some p at f
    split at f
    · rename_i eq
      rw [beq_iff_eq] at eq
      subst g
      obtain ⟨⟨s,l,_⟩,e,v⟩ := (at_shaft x a y).mp r
      change x.mode = .carrying .convey ∧ x.base = .simple "dhur" ∧
        (a.mark = .yat ∨ a.mark = .dhak) at l
      rw [← CartDuty.exposed_iff] at v
      rw [← Option.some.inj f,e,v]
      refine ⟨⟨s,l.1,l.2.1⟩,?_⟩
      rcases l.2.2 with m|m
      · rw [m]; exact .inl rfl
      · rw [m]; exact .inr rfl
    · contradiction
  · rintro ⟨h,rfl|rfl⟩
    · exact emit x .yat h (.inl rfl)
    · exact emit x .dhak h (.inr rfl)

def pieces : Input → List Piece
  | .noun c n => inflections c n
  | .bearer x => attachments x

theorem pieces_iff (i : Input) (p : Piece) : p ∈ pieces i ↔ License i p := by
  cases i with
  | noun c n => exact inflections_iff c n p
  | bearer x => exact attachments_iff x p

theorem offered (i : Input) : Domain i ↔ ∃ p, License i p := by
  cases i with
  | noun c n =>
    constructor
    · rintro (⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩)
      · exact ⟨singular,.inl ⟨rfl,rfl,rfl⟩⟩
      · exact ⟨dual,.inr (.inl ⟨rfl,rfl,rfl⟩)⟩
      · exact ⟨instrument,.inr (.inr ⟨rfl,rfl,rfl⟩)⟩
    · rintro ⟨_,⟨h,k,_⟩|⟨h,k,_⟩|⟨h,k,_⟩⟩
      · exact .inl ⟨h,.inl k⟩
      · exact .inl ⟨h,.inr k⟩
      · exact .inr ⟨h,k⟩
  | bearer x =>
    exact ⟨fun h => ⟨shortY,h,.inl rfl⟩,fun ⟨_,h,_⟩ => h⟩

/-! ## Determine the visible r boundary

Use SLP1 on the suffix. In the tables below B is bh and O is au.
The local tests for consonancy only need the radical of ā. -/

def phone : Char → B126.Phone
  | 'B' => .p .bh | 'A' => .aa | 'O' => .p .au | 'm' => .p .m
  | 's' => .p .s | 'y' => .p .y | 'e' => .p .e | _ => .p .a

def letters (s : Text) := s.map fun c => (phone c).radical

def lossSite (p : Piece) : LexicalChanges.LossSite :=
  {left := [.p .dh,.p .u], last := .p .r, feminine := .neither,
   ending := if p.tag == .su then .su else .other, vocative := false,
   first := phone (p.body.head?.getD 'a'), rest := p.body.tail.map phone,
   out := [.p .dh,.p .u,.p .r]}

def remainder (p : Piece) := if LexicalChanges.loss68 (lossSite p) then [] else p.body

def gradeSite (p : Piece) : VerbAlternation.Site :=
  {left := ['D'],trial := 'u',right := ['r'],out := ['D','O','r'],
   a := {cls := match p.tag with | .added _ => .taddhita | _ => .other,
         text := p.body, marks := if p.tag == .added .dhak then [.k] else []}}

def affix (p : Piece) (first : Sound) : Bases.Suffix :=
  match p.tag with
  | .su => {family := .sup 0,onset := first,sarvanamasthana := true}
  | .au => {family := .sup 1,onset := first,sarvanamasthana := true}
  | .bhyam => {family := .sup 7,onset := first}
  | .added m =>
    if m == .yat then {family := .afterSupThroughKap "yat",onset := first,markers := [.t]}
    else {family := .afterSupThroughKap "ḍhak",onset := first,markers := [.k]}

def edge (p : Piece) (r : Text) (title : Bases.Title) : Bases.Edge :=
  ⟨[.dh,.u,.r],(letters r).head?.map (affix p),title⟩

structure Window where
  raised : Bool
  right : Text
  pada : Bool
  bha : Bool
  deriving DecidableEq

def prepare (p : Piece) : Window :=
  let r := remainder p
  let bha := Bases.classify Bases.bha (edge p r .bha)
  let ordinary := Bases.classify Bases.svadi (edge p r .pada)
  ⟨VerbAlternation.kitRun (gradeSite p),r,r.isEmpty || (ordinary && !bha),bha⟩

/-- Independent inventory of the surviving ends and designations. A whole
pada after su loss is distinct from the svādi status before bhyām. -/
def boundary (p : Piece) : Window :=
  ⟨p.tag == .added .dhak,if p.tag = .su then [] else p.body,
   p.tag == .su || p.tag == .bhyam,
   p.tag == .added .yat || p.tag == .added .dhak⟩

def Attested (p : Piece) :=
  p = singular ∨ p = dual ∨ p = instrument ∨ p = shortY ∨ p = expanded

theorem attested {i : Input} {p : Piece} (h : License i p) : Attested p := by
  cases i with
  | noun _ _ =>
    rcases h with ⟨_,_,e⟩ | ⟨_,_,e⟩ | ⟨_,_,e⟩
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
  | bearer _ => exact .inr (.inr (.inr h.2))

theorem residue (p : Piece) (h : Attested p) :
    remainder p = (boundary p).right := by
  have loss : LexicalChanges.loss68 (lossSite p) = true ↔ p.tag = .su := by
    rw [LexicalChanges.exactEnding.iff_spec]
    rcases h with rfl|rfl|rfl|rfl|rfl <;>
      simp [LexicalChanges.EndingLoss,lossSite,singular,dual,instrument,shortY,expanded]
    all_goals decide
  simp [remainder,loss,boundary]

theorem grade (p : Piece) :
    VerbAlternation.kitRun (gradeSite p) = (p.tag == .added .dhak) := by
  have raised : VerbAlternation.First (gradeSite p) := by
    refine ⟨?_,⟨['O'],?_,rfl⟩⟩
    · simp [gradeSite,B175.vowels]
    · exact .inr (.inr (.inl ⟨by simp [gradeSite],rfl⟩))
  rw [Bool.eq_iff_iff,VerbAlternation.exactKit.iff_spec,VerbAlternation.Kit]
  simp only [raised,and_true,beq_iff_eq]
  by_cases k : p.tag = .added .dhak <;> simp [gradeSite,k]

theorem titles (p : Piece) (h : Attested p) :
    let r := (boundary p).right
    Bases.classify Bases.svadi (edge p r .pada) =
      (p.tag == .bhyam || (boundary p).bha) ∧
    Bases.classify Bases.bha (edge p r .bha) = (boundary p).bha := by
  dsimp only
  rw [Bool.eq_iff_iff, Bool.eq_iff_iff (a := Bases.classify Bases.bha _)]
  rw [Bases.exactSvadi.iff_spec,Bases.exactBha.iff_spec]
  rcases h with rfl|rfl|rfl|rfl|rfl <;>
    simp [Bases.svadiSpec,Bases.bhaSpec,edge,boundary,singular,dual,instrument,shortY,
      expanded,letters,phone,affix,B126.Phone.radical,Bases.normal]
  all_goals decide

-- connects: Panini.Whole.CartDuty | Panini.Certified.Bases | visible | Compute the bha and pada designations from the chosen attachment's surviving onset, also handling the three inflectional inputs.
-- connects: Panini.Whole.CartDuty | Panini.Certified.VerbAlternation | visible | Only the actual kit shaft branch raises the vowel of dhur before the two length tests.
theorem visible (i : Input) (p : Piece) :
    p ∈ pieces i ∧ prepare p = boundary p ↔ License i p := by
  rw [pieces_iff]
  refine and_iff_left_of_imp fun h => ?_
  have a := attested h
  obtain ⟨s,b⟩ := titles p a
  simp only [prepare,residue p a,s,b,grade]
  rcases a with rfl|rfl|rfl|rfl|rfl <;> rfl

/-! ## Resolve the two length proposals

At this interface the right context can have arbitrary length. In
particular, no applicant can skip the first surviving sound. The veto is
attached to the contact proposal. It does not suppress an independent
end proposal. A reachable bha never has the latter. -/

def nucleus (w : Window) : Vocalic := if w.raised then .au else .u

def site (w : Window) (v : Vocalic) : ConsonantChoice.LengthSite :=
  {earlier := [.dh],focus := nucleus w,remaining := [.r],padaEnd := w.pada,
   right := letters w.right,bha := w.bha,out := v}

def finalTest (w : Window) := ConsonantChoice.longEnd (site w .uu)
def nextTest (w : Window) := ConsonantChoice.longContact (site w .uu)
def barTest (w : Window) := ConsonantChoice.inhibitLength (site w (nucleus w))

def EndSite (w : Window) := w.pada = true ∧ w.raised = false
def Contact (w : Window) :=
  (∃ z zs, letters w.right = z :: zs ∧ ConsonantChoice.Hal z) ∧ w.raised = false
def Blocked (w : Window) := Contact w ∧ w.bha = true
def Wins (w : Window) := EndSite w ∨ (Contact w ∧ ¬Blocked w)

theorem at_end (w : Window) : finalTest w = true ↔ EndSite w := by
  rw [finalTest,ConsonantChoice.exactLongEnd.iff_spec]
  cases e : w.raised <;>
    simp [ConsonantChoice.LongEndSpec,ConsonantChoice.AtRV,ConsonantChoice.Longer,
      EndSite,site,nucleus,e]

theorem before_hal (w : Window) : nextTest w = true ↔ Contact w := by
  rw [nextTest,ConsonantChoice.exactLongContact.iff_spec]
  cases e : w.raised <;>
    simp [ConsonantChoice.LongContactSpec,ConsonantChoice.ContactLength,
      ConsonantChoice.AtRV,ConsonantChoice.Longer,Contact,site,nucleus,e]

theorem before_bha (w : Window) : barTest w = true ↔ Blocked w := by
  rw [barTest,ConsonantChoice.exactInhibitLength.iff_spec]
  cases e : w.raised <;>
    simp [ConsonantChoice.InhibitLengthSpec,ConsonantChoice.ContactLength,
      ConsonantChoice.AtRV,ConsonantChoice.Longer,ConsonantChoice.ExceptionRV,
      Blocked,Contact,site,nucleus,e]

structure Decision where
  final : Bool
  contact : Bool
  prohibited : Bool
  vowel : Vocalic
  deriving DecidableEq

def resolve (w : Window) : Decision :=
  let f := finalTest w
  let c := nextTest w
  let b := barTest w
  ⟨f,c,b,if f || (c && !b) then .uu else nucleus w⟩

def Ruling (w : Window) (d : Decision) :=
  (d.final = true ↔ EndSite w) ∧
  (d.contact = true ↔ Contact w) ∧
  (d.prohibited = true ↔ Blocked w) ∧
  ((Wins w ∧ d.vowel = .uu) ∨ (¬Wins w ∧ d.vowel = nucleus w))

theorem ruling_iff (w : Window) (d : Decision) : resolve w = d ↔ Ruling w d := by
  have win : (finalTest w || (nextTest w && !barTest w)) = true ↔ Wins w := by
    simp only [Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',at_end,before_hal,Wins]
    rw [Bool.eq_false_iff,Ne,before_bha]
  have f : (d.final = true ↔ EndSite w) ↔ finalTest w = d.final := by
    rw [← at_end]
    exact ⟨fun h => Bool.eq_iff_iff.mpr h.symm,fun h => (Bool.eq_iff_iff.mp h).symm⟩
  have c : (d.contact = true ↔ Contact w) ↔ nextTest w = d.contact := by
    rw [← before_hal]
    exact ⟨fun h => Bool.eq_iff_iff.mpr h.symm,fun h => (Bool.eq_iff_iff.mp h).symm⟩
  have b : (d.prohibited = true ↔ Blocked w) ↔ barTest w = d.prohibited := by
    rw [← before_bha]
    exact ⟨fun h => Bool.eq_iff_iff.mpr h.symm,fun h => (Bool.eq_iff_iff.mp h).symm⟩
  rw [Ruling,f,c,b]
  cases d
  simp only [resolve,Decision.mk.injEq]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  by_cases k : Wins w
  · rw [if_pos (win.mpr k)]
    simp only [k,not_true,true_and,false_and,or_false]
    exact eq_comm
  · rw [if_neg (mt win.mp k)]
    simp only [k,not_false_eq_true,true_and,false_and,false_or]
    exact eq_comm

/-! ## Retain the actual r except when it is now at pause -/

def vocalism : Vocalic → String
  | .u => "u" | .uu => "ū" | .au => "au" | _ => "?"

def iast (s : Text) := String.join (s.map fun c =>
  match c with
  | 'O' => "au" | 'B' => "bh" | 'A' => "ā" | _ => String.singleton c)

def visarga (v : Vocalic) : Pause.VisargaQuery :=
  let left := ("dh" ++ vocalism v).toList
  ⟨left,.r,.pause,left ++ ['ḥ']⟩

def realize (w : Window) (v : Vocalic) :=
  if w.right.isEmpty && Pause.visargaRun (visarga v) then String.mk (visarga v).result
  else "dh" ++ vocalism v ++ "r" ++ iast w.right

def Surface (w : Window) (v : Vocalic) (s : String) :=
  (w.right = [] ∧ s = "dh" ++ vocalism v ++ "ḥ") ∨
  (w.right ≠ [] ∧ s = "dh" ++ vocalism v ++ "r" ++ iast w.right)

theorem surface_iff (w : Window) (v : Vocalic) (s : String) :
    realize w v = s ↔ Surface w v s := by
  have atPause := (Pause.exactVisarga.iff_spec (visarga v)).mpr
    ⟨.inl rfl,.inl rfl,rfl⟩
  have prints : String.mk (visarga v).result = "dh" ++ vocalism v ++ "ḥ" := by
    rfl
  by_cases h : w.right = [] <;> simp [realize,Surface,atPause,prints,h] <;> exact eq_comm

structure Trace where
  piece : Piece
  joint : Window
  choice : Decision
  deriving DecidableEq

def finish (p : Piece) : Trace × String :=
  let w := prepare p
  let d := resolve w
  (⟨p,w,d⟩,realize w d.vowel)

def run (i : Input) := (pieces i).map finish

def Derives (i : Input) (t : Trace) (s : String) :=
  License i t.piece ∧ t.joint = boundary t.piece ∧ Ruling t.joint t.choice ∧
    Surface t.joint t.choice.vowel s

-- connects: Panini.Certified.LexicalChanges | Panini.Certified.ConsonantChoice | exact_run | Loss of the remaining singleton of su exposes r at the end and removes any possible right consonant for the contact test.
-- connects: Panini.Certified.Bases | Panini.Certified.ConsonantChoice | exact_run | At the actual surviving onset bha defeats lengthening before y while the instrumental consonant admits both length proposals.
-- connects: Panini.Certified.ConsonantChoice | Panini.Certified.Pause | exact_run | The final vowel chosen before the retained r is preserved when that r becomes visarga at pause.
theorem exact_run (i : Input) (t : Trace) (s : String) :
    (t,s) ∈ run i ↔ Derives i t s := by
  rw [run,List.mem_map]
  constructor
  · rintro ⟨p,k,e⟩
    unfold finish at e
    dsimp only at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    have l := (pieces_iff i p).mp k
    exact ⟨l,((visible i p).mpr l).2,(ruling_iff _ _).mp rfl,(surface_iff _ _ _).mp rfl⟩
  · rintro ⟨l,w,r,z⟩
    obtain ⟨k,b⟩ := (visible i t.piece).mpr l
    refine ⟨t.piece,k,?_⟩
    simp only [finish,b.trans w.symm,(ruling_iff _ _).mpr r,(surface_iff _ _ _).mpr z]

theorem progress (i : Input) : Domain i ↔ ∃ t s, Derives i t s := by
  rw [offered]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨(finish p).1,(finish p).2,(exact_run i _ _).mp
      (List.mem_map.mpr ⟨p,(pieces_iff _ _).mpr h,rfl⟩)⟩
  · rintro ⟨t,s,h⟩
    exact ⟨t.piece,h.1⟩

def grammar : Pass Input Trace String := ⟨Domain,Derives,run,exact_run,progress⟩

/-- Finite scans of the supplied event feed at most eleven source trials.
The shaft filter never duplicates a path. Each surviving suffix has one
grade, loss and boundary pass, three length tests and one realization.
All list traversals are structural, with no retry after an edit. -/
theorem bound (i : Input) : (run i).length ≤ 11 := by
  rw [run,List.length_map]
  cases i with
  | noun c n =>
    change (inflections c n).length ≤ 11
    unfold inflections
    split
    · decide
    · split
      · decide
      · split <;> decide
  | bearer x =>
    have b := CartDuty.bounded x
    rw [Pass.outputs,List.length_map] at b
    exact Nat.le_trans (List.length_filterMap_le _ _) b

/-- Neither derivative disappears at the transition to the new pass. -/
theorem both (x : CartDuty.Request) (h : Shaft x) :
    "dhurya" ∈ grammar.outputs (.bearer x) ∧
    "dhaureya" ∈ grammar.outputs (.bearer x) := by
  have produced (p : Piece) (k : p = shortY ∨ p = expanded) :
      (finish p).2 ∈ grammar.outputs (.bearer x) := by
    apply List.mem_map.mpr
    exact ⟨finish p,List.mem_map.mpr ⟨p,(attachments_iff x p).mpr ⟨h,k⟩,rfl⟩,rfl⟩
  exact ⟨produced shortY (.inl rfl),produced expanded (.inr rfl)⟩

/-- Observing either one of the two spellings determines the entire
suffix choice, recovering even the grade history and effective veto. -/
theorem recover (x : CartDuty.Request) (t : Trace) (s : String) :
    Derives (.bearer x) t s ↔ Shaft x ∧
      ((s = "dhurya" ∧ t = ⟨shortY,⟨false,['y','a'],false,true⟩,⟨false,true,true,.u⟩⟩) ∨
       (s = "dhaureya" ∧ t = ⟨expanded,⟨true,['e','y','a'],false,true⟩,
         ⟨false,false,false,.au⟩⟩)) := by
  rw [← exact_run,run,List.mem_map]
  constructor
  · rintro ⟨p,k,e⟩
    obtain ⟨h,rfl|rfl⟩ := (attachments_iff x p).mp k
    · exact ⟨h,.inl ⟨(congrArg Prod.snd e).symm,(congrArg Prod.fst e).symm⟩⟩
    · exact ⟨h,.inr ⟨(congrArg Prod.snd e).symm,(congrArg Prod.fst e).symm⟩⟩
  · rintro ⟨h,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨shortY,(attachments_iff x _).mpr ⟨h,.inl rfl⟩,rfl⟩
    · exact ⟨expanded,(attachments_iff x _).mpr ⟨h,.inr rfl⟩,rfl⟩

def cart : CartDuty.Request :=
  {base := .simple "dhur",mode := .carrying .convey,actor := 1,actorLemma := "go",target := 2,
   scene := ⟨[1,2,3],[(1,2),(1,3)],[],[]⟩,
   rank := fun _ t => if t = 2 then 3 else 1}

theorem examples :
    run (.noun .nom .sg) =
      [(⟨singular,⟨false,[],true,false⟩,⟨true,false,false,.uu⟩⟩,"dhūḥ")] ∧
    run (.noun .nom .du) =
      [(⟨dual,⟨false,['O'],false,false⟩,⟨false,false,false,.u⟩⟩,"dhurau")] ∧
    run (.noun .instr .du) =
      [(⟨instrument,⟨false,['B','y','A','m'],true,false⟩,⟨true,true,false,.uu⟩⟩,"dhūrbhyām")] ∧
    grammar.outputs (.bearer cart) = ["dhurya","dhaureya"] :=
  ⟨rfl,rfl,rfl,rfl⟩

def pierced : CartDuty.Request := {cart with mode := .piercing (.other "spear") []}

theorem same_suffix_wrong_source :
    (CartDuty.derive.outputs pierced).map CartDuty.Result.sounds = [['y','a']] ∧
    grammar.outputs (.bearer pierced) = [] :=
  ⟨rfl,rfl⟩

theorem controls :
    "dhūrya" ∉ grammar.outputs (.bearer cart) ∧
    "dhureya" ∉ grammar.outputs (.bearer cart) ∧
    "dhūrau" ∉ grammar.outputs (.noun .nom .du) ∧
    "dhurbhyām" ∉ grammar.outputs (.noun .instr .du) ∧
    grammar.outputs (.bearer {cart with mode := .carrying .figurative}) = [] ∧
    grammar.outputs (.bearer pierced) = [] ∧
    grammar.outputs (.bearer {cart with target := 3}) = [] ∧
    grammar.outputs (.noun .nom .pl) = [] := by
  rw [examples.2.2.2]
  exact ⟨by decide,by decide,by decide,by decide,rfl,rfl,rfl,rfl⟩

end Panini.Whole.LongFinal
