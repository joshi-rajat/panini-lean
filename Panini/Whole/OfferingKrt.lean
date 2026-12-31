import Panini.Whole.Pass
import Panini.Derivation.Markers
import Panini.Certified.KrtQualifications
import Panini.Certified.RecurringActs
import Panini.Certified.VerbAlternation
import Panini.Certified.LexicalChanges
import Panini.Certified.EndingChanges

/-!
# Vedic vah at and within a verse quarter

For an analysed unprefixed agent formation, recover the object link and
resolve 3.2.64 against 65 and 66. The input supplies a metrical context,
including all later words tagged with their unique pāda identifiers.
Only words left in this very ṛk pāda matter for havya. Follow Nyāsa on
66 for the return to ṇvi inside the pāda, and on 65 for ñyuṭ in place
of the earlier grant. Both markers cause vṛddhi. The surviving bodies
have different fates under 6.1.67 and 7.1.1.

* [Kāśikā and Nyāsa on vah](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.64.htm)
* [The three special members](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.65.htm)
* [The contrasting havya contexts](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.66.htm)
* [Grade](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm)
* [Recitational i and singleton loss](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.67.htm)
* [The nasal glide](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.1.htm)

Scope is the comparison of these three prescriptions. The supplied
first member is a simple particular object in its unaccented combining
form, already stripped of case, with unchanged contact before v. Assume
no other competitors, intervening material or independent stem changes.
The register concerns this metrical passage, including quoted verse.
Outputs are IAST stems before inflection, accent, ṇatva and other
tripādī operations. No nonmetrical havya analysis is inferred.
EarlyOverride starts with ṇvi supplied. Here its grant can lose.
FinalLoss concerns other roots with kvip and YuVuStem uses lyuṭ and
ṇvul on ci and lū. Neither pair enters this competition.
-/

namespace Panini.Whole.OfferingKrt
open Batch Certified Derivation
open B008 (Phone oral)
open VerbAlternation (Text)

structure Reading where
  root : String
  member : String
  noun : Nat
  verb : Nat
  objects : List (Nat × Nat)
  role : B043.Role
  register : B043.Register
  quarter : Nat
  later : List (Nat × String)

def Domain (x : Reading) : Prop :=
  x.noun ≠ x.verb ∧ x.member ≠ "" ∧ x.role = .agent ∧
    (x.noun,x.verb) ∈ x.objects ∧
    (x.register = .mantra ∨ x.register = .brahmana) ∧ x.root = "vah"

def Edge (x : Reading) := ∀ w, (x.quarter,w) ∉ x.later

def Named (x : Reading) :=
  x.member = "kavya" ∨ x.member = "purīṣa" ∨ x.member = "purīṣya"

def Special (x : Reading) := Named x ∨ (x.member = "havya" ∧ Edge x)

def sameQuarter (x : Reading) :=
  (x.later.filter fun p => p.1 == x.quarter).map Prod.snd

theorem edge_iff (x : Reading) : sameQuarter x = [] ↔ Edge x := by
  rw [List.eq_nil_iff_forall_not_mem]
  simp [sameQuarter,Edge,List.mem_map,List.mem_filter]

inductive Affix where | nvi | nyut
  deriving DecidableEq

def taught : Affix → List Phone
  | .nvi => [.c (.stop .retroflex .nasal), .c .v, oral .i]
  | .nyut => [.c (.stop .palatal .nasal), .c .y, oral .u, .c (.stop .retroflex .voiceless)]

def log (a : Affix) := Markers.parse (.affix false false) (taught a)
def citation (a : Affix) := Markers.spell (taught a)
def raw (a : Affix) := (Markers.spell (Markers.audible (log a))).toList
def lost (a : Affix) := (Markers.spell (Markers.deleted (log a))).toList

theorem inventory (a : Affix) :
    Markers.source (log a) = taught a ∧
    citation a = (if a = .nvi then "ṇvi" else "ñyuṭ") ∧
    raw a = (if a = .nvi then ['v','i'] else ['y','u']) ∧
    lost a = (if a = .nvi then ['ṇ'] else ['ñ','ṭ']) := by
  refine ⟨(Markers.accounting _ _).1,?_⟩
  cases a <;> exact ⟨rfl,rfl,rfl⟩

def common (x : Reading) : AgentNouns.Frame :=
  { base := .root x.root, word := x.member,
    meaning := if x.role == .agent then .agent else .other,
    link := if x.objects.contains (x.noun,x.verb) then .object else .absent,
    vedic := x.register == .mantra || x.register == .brahmana }

def offered (x : Reading) :=
  x.noun != x.verb && x.member != "" &&
  KrtQualifications.carrying (AgentNouns.attach (common x) (citation .nvi))

theorem offered_iff (x : Reading) : offered x = true ↔ Domain x := by
  rw [offered,Bool.and_eq_true,KrtQualifications.exactCarrying.iff_spec]
  have taken : AgentNouns.Takes (AgentNouns.attach (common x) (citation .nvi)) "ṇvi" :=
    ⟨_,rfl,(AgentNouns.formation_iff ..).mpr rfl⟩
  simp only [KrtQualifications.Carrying,taken,and_true]
  simp [AgentNouns.Supported,AgentNouns.attach,common,
    Domain,List.contains_iff_mem,and_assoc]

/-- The more specific queries run only after the object and root have
been verified by the earlier proposal. -/
def context (x : Reading) : RecurringActs.Frame :=
  { root := x.root, u := .nominal x.member .object .particular,
    meaning := x.role, register := x.register, following := some (sameQuarter x) }

def overrideGrant (x : Reading) :=
  let q := RecurringActs.attach (context x) (citation .nyut)
  RecurringActs.offering q || RecurringActs.verseEnd q

theorem override_iff (x : Reading) (d : Domain x) :
    overrideGrant x = true ↔ Special x := by
  have taken : RecurringActs.Takes (RecurringActs.attach (context x) (citation .nyut)) "ñyuṭ" :=
    ⟨_,rfl,(RecurringActs.formation_iff ..).mpr rfl⟩
  obtain ⟨_,_,a,_,v,r⟩ := d
  simp only [overrideGrant,Bool.or_eq_true,RecurringActs.exactOffering.iff_spec,
    RecurringActs.exactVerseEnd.iff_spec,RecurringActs.OfferingSpec,
    RecurringActs.VerseEndSpec,taken,and_true]
  simp [RecurringActs.Agent,RecurringActs.Vedic,RecurringActs.Frame.word,RecurringActs.attach,
    RecurringActs.attachAs,context,a,r,v,Special,Named,edge_iff]

def Choice (x : Reading) : Affix → Prop
  | .nvi => ¬ Special x
  | .nyut => Special x

def winner (x : Reading) := if overrideGrant x then Affix.nyut else .nvi

-- connects: Panini.Certified.KrtQualifications | Panini.Certified.RecurringActs | priority | A general Vedic vah license is retained as ṇvi precisely where neither more specific grant applies.
theorem priority (x : Reading) (a : Affix) :
    offered x = true ∧ a = winner x ↔ Domain x ∧ Choice x a := by
  rw [offered_iff]
  apply and_congr_right
  intro d
  cases a <;> by_cases h : Special x <;> simp [winner,override_iff x d,h,Choice]

structure Base where
  member : String
  root : String
  affix : Affix

def start (x : Reading) : List (Affix × Base) :=
  if offered x then [(winner x,⟨x.member,x.root,winner x⟩)] else []

def Starts (x : Reading) (a : Affix) (m : Base) :=
  (Domain x ∧ Choice x a) ∧ m = ⟨x.member,x.root,a⟩

theorem start_iff (x : Reading) (a : Affix) (m : Base) :
    (a,m) ∈ start x ↔ Starts x a m := by
  rw [Starts,← priority]
  unfold start
  split
  · rename_i h
    simp only [List.mem_singleton,Prod.mk.injEq,h,true_and]
    exact and_congr_right fun e => by rw [e]
  · rename_i h
    simp [h]

def first : Pass Reading Affix Base where
  accepts := Domain
  allows := Starts
  run := start
  checked := start_iff
  progress x := by
    constructor
    · intro d
      exact ⟨winner x,_,(priority ..).mp ⟨(offered_iff _).mpr d,rfl⟩,rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h.1

/-! Both grade and replacement consume the marker analysis of the actual
winner. The common vi citation includes the pronunciation vowel. It is
removed from the working body only for this citation. The y in the
second lexical entry is nasal as in 7.1.1. -/

def body (a : Affix) := if raw a == ['v','i'] then (raw a).dropLast else raw a

def tags (a : Affix) : List VerbAlternation.Mark :=
  (lost a).filterMap fun c =>
    if c == 'ṇ' then some .nn else if c == 'ñ' then some .ny else none

def site (m : Base) (g : Text) : VerbAlternation.Site :=
  { left := m.root.toList.take 1, trial := m.root.toList[1]?.getD ' ',
    right := m.root.toList.drop 2,
    a := {cls := .ardha, text := body m.affix, marks := tags m.affix}, out := g }

def raiseRoot (m : Base) : Text :=
  let q := site m []
  let g := q.left ++ VerbAlternation.vrddhi q.trial ++ q.right
  if VerbAlternation.penultRun (site m g) then g else m.root.toList

theorem grade_iff (m : Base) (r : m.root = "vah") (g : Text) :
    VerbAlternation.penultRun (site m g) = true ↔ g = ['v','A','h'] := by
  rw [VerbAlternation.exactPenult.iff_spec]
  have mark : VerbAlternation.Marked (site m g).a := by
    change .ny ∈ tags m.affix ∨ .nn ∈ tags m.affix
    cases m.affix <;> decide
  rw [VerbAlternation.Penult, and_iff_right mark]
  simp [site,r]

theorem grade (m : Base) (r : m.root = "vah") : raiseRoot m = ['v','A','h'] := by
  unfold raiseRoot
  dsimp only
  rw [if_pos ((grade_iff _ r _).mpr (by simp [site,r]; rfl))]
  simp [site,r]
  rfl

/-- SLP1 projection restricted to the actual radical, grade and the two
retained citations. The next lemma checks all components at these sites. -/
def project : Char → Option B126.Phone
  | 'v' => some (.p .v)
  | 'A' => some .aa
  | 'h' => some (.p .h)
  | 'y' => some (.p .y)
  | 'u' => some (.p .u)
  | 'i' => some (.p .i)
  | _ => none

def vi (a : Affix) (g : Text) : LexicalChanges.ViSite :=
  let p := g.filterMap project
  ⟨p,.krt,(raw a).filterMap project,(body a).filterMap project,p⟩

def glide (a : Affix) (b : Text) : EndingChanges.Glide :=
  ⟨.afterRoot,body a,if a == .nyut then [0] else [],b⟩

-- connects: Panini.Derivation.Markers | Panini.Certified.LexicalChanges | deletion_iff | The parsed vi citation, with i excluded from the working body, licenses complete suffix loss on just the ṇvi branch.
theorem deletion_iff (a : Affix) (g : Text) :
    LexicalChanges.loseVi (vi a g) = true ↔ a = .nvi := by
  rw [LexicalChanges.exactVi.iff_spec]
  simp only [LexicalChanges.LostVi,vi,eq_self,and_true,true_and]
  cases a <;> decide

-- connects: Panini.Derivation.Markers | Panini.Certified.EndingChanges | expansion_iff | The other parsed body retains nasal yu and admits exactly ana.
theorem expansion_iff (a : Affix) (b : Text) :
    EndingChanges.glideRun (glide a b) = true ↔ a = .nyut ∧ b = ['a','n','a'] := by
  rw [EndingChanges.exactYuVu.iff_spec]
  have h : body a = (if a = .nyut then ['y','u'] else ['v']) := by cases a <;> rfl
  cases a <;> simp [EndingChanges.YuVu,glide,h]

def realize (a : Affix) (g : Text) : Text :=
  if LexicalChanges.loseVi (vi a g) then []
  else if EndingChanges.glideRun (glide a ['a','n','a']) then ['a','n','a']
  else body a

def residue : Affix → Text
  | .nvi => []
  | .nyut => ['a','n','a']

theorem realization (a : Affix) (g : Text) : realize a g = residue a := by
  cases a <;> simp [realize,deletion_iff,expansion_iff,residue]

def iast (xs : Text) := String.mk (xs.map fun c => if c == 'A' then 'ā' else c)

def ending : Affix → String
  | .nvi => "vāh"
  | .nyut => "vāhana"

def finish (m : Base) : List ((Text × Text) × String) :=
  if m.root == "vah" then
    let g := raiseRoot m
    let b := realize m.affix g
    [((g,b), m.member ++ iast (g ++ b))]
  else []

def Finished (m : Base) (t : Text × Text) (w : String) :=
  m.root = "vah" ∧ t = (['v','A','h'],residue m.affix) ∧
    w = m.member ++ ending m.affix

theorem finish_iff (m : Base) (t : Text × Text) (w : String) :
    (t,w) ∈ finish m ↔ Finished m t w := by
  by_cases r : m.root = "vah"
  · have spell : iast ('v' :: 'A' :: 'h' :: residue m.affix) = ending m.affix := by
      cases m.affix <;> rfl
    simp [finish,r,grade m r,realization,spell,Finished]
  · simp [finish,r,Finished]

def second : Pass Base (Text × Text) String where
  accepts m := m.root = "vah"
  allows := Finished
  run := finish
  checked := finish_iff
  progress m := by
    constructor
    · intro r
      exact ⟨_,_,r,rfl,rfl⟩
    · rintro ⟨_,_,r,_⟩
      exact r

theorem feeds : first.Feeds second := by
  rintro x a m ⟨⟨d,_⟩,rfl⟩
  exact d.2.2.2.2.2

def grammar := first.chain second feeds

theorem continues (x : Reading) (a : Affix) (m : Base) (h : (a,m) ∈ start x) :
    ∃ t w, ((a,m,t),w) ∈ grammar.run x :=
  first.continues second feeds h

def Derives (x : Reading) (a : Affix) (m : Base) (t : Text × Text) (w : String) :=
  Domain x ∧ Choice x a ∧ m = ⟨x.member,"vah",a⟩ ∧
    t = (['v','A','h'],residue a) ∧ w = x.member ++ ending a

-- connects: Panini.Certified.KrtQualifications | Panini.Certified.VerbAlternation | run_iff | The retained ṇvi or its replacement supplies its own deleted marker for the penultimate vowel of the licensed root.
-- connects: Panini.Certified.RecurringActs | Panini.Certified.EndingChanges | run_iff | Lexical and metrical overrides determine which derivations expose yu for expansion.
-- connects: Panini.Certified.RecurringActs | Panini.Certified.LexicalChanges | run_iff | Absence of both overrides permits loss of the singleton v under the inherited carrying prescription.
theorem run_iff (x : Reading) (a : Affix) (m : Base) (t : Text × Text) (w : String) :
    ((a,m,t),w) ∈ grammar.run x ↔ Derives x a m t w := by
  rw [grammar.checked]
  change Starts x a m ∧ Finished m t w ↔ _
  constructor
  · rintro ⟨⟨⟨d,c⟩,rfl⟩,r,g,b⟩
    exact ⟨d,c,by simp [d.2.2.2.2.2],g,b⟩
  · rintro ⟨d,c,rfl,g,b⟩
    exact ⟨⟨⟨d,c⟩,by simp [d.2.2.2.2.2]⟩,rfl,g,b⟩

theorem progress (x : Reading) :
    Domain x ↔ ∃ a m t w, ((a,m,t),w) ∈ grammar.run x := by
  constructor
  · intro d
    obtain ⟨a,m,h⟩ := (first.progress x).mp d
    exact ⟨a,m,continues x a m ((start_iff ..).mpr h)⟩
  · rintro ⟨a,m,t,w,h⟩
    exact ((run_iff ..).mp h).1

-- connects: Panini.Certified.KrtQualifications | Panini.Certified.RecurringActs | words_iff | Read back the lexical and verse conditions directly from complete stem alternatives.
theorem words_iff (x : Reading) (w : String) :
    w ∈ grammar.outputs x ↔ Domain x ∧
      ((Special x ∧ w = x.member ++ "vāhana") ∨
       (¬ Special x ∧ w = x.member ++ "vāh")) := by
  rw [Pass.outputs,List.mem_map]
  constructor
  · rintro ⟨⟨⟨a,m,t⟩,u⟩,h,rfl⟩
    obtain ⟨d,c,_,_,s⟩ := (run_iff ..).mp h
    cases a
    · exact ⟨d,.inr ⟨c,s⟩⟩
    · exact ⟨d,.inl ⟨c,s⟩⟩
  · rintro ⟨d,⟨c,rfl⟩|⟨c,rfl⟩⟩
    · exact ⟨((.nyut,_,_),_), (run_iff ..).mpr ⟨d,c,rfl,rfl,rfl⟩,rfl⟩
    · exact ⟨((.nvi,_,_),_), (run_iff ..).mpr ⟨d,c,rfl,rfl,rfl⟩,rfl⟩

/-- Two acyclic passes with a single candidate at each step. All
dependency, verse and citation scans recurse on finite lists. -/
theorem bound (x : Reading) : (grammar.run x).length ≤ 1 := by
  change ((start x).flatMap fun p =>
    (finish p.2).map fun y => ((p.1,p.2,y.1),y.2)).length ≤ 1
  by_cases h : offered x = true
  · have r := ((offered_iff x).mp h).2.2.2.2.2
    simp [start,h,finish,r]
  · simp [start,h]

/-- With any continuation, moving a following word into the same
quarter forces the short suffix outcome for havya. The root grade
remains long. This is a statement about all such readings. -/
theorem interior (x : Reading) (d : Domain x) (u : x.member = "havya") (w : String) :
    let y := {x with later := (x.quarter,w) :: x.later}
    ((.nvi,⟨"havya","vah",.nvi⟩,['v','A','h'],[]),"havyavāh") ∈ grammar.run y ∧
      "havyavāhana" ∉ grammar.outputs y := by
  let y := {x with later := (x.quarter,w) :: x.later}
  have h : ¬ Edge y := fun k => k w (.head _)
  have n : ¬ Named y := by
    change ¬ Named x
    unfold Named
    rw [u]
    decide
  have s : ¬ Special y := fun k => k.elim n (fun e => h e.2)
  have v : y.member = "havya" := u
  constructor
  · exact (run_iff y ..).mpr ⟨d,s,by rw [v],rfl,by rw [v]; rfl⟩
  · intro k
    rcases ((words_iff y _).mp k).2 with b|b
    · exact s b.1
    · have p := b.2
      rw [v] at p
      exact (by decide : "havyavāhana" ≠ "havya" ++ "vāh") p

def sample : Reading :=
  ⟨"vah","havya",1,2,[(1,2)],.agent,.mantra,4,[(5,"agniḥ")]⟩

theorem witnesses :
    grammar.outputs sample = ["havyavāhana"] ∧
    grammar.outputs {sample with later := [(4,"agniḥ")]} = ["havyavāh"] ∧
    grammar.outputs {sample with member := "kavya", later := [(4,"pitṝṇām")]} =
      ["kavyavāhana"] ∧
    grammar.outputs {sample with member := "praṣṭha"} = ["praṣṭhavāh"] := by
  decide

theorem controls :
    grammar.outputs {sample with root := "sah"} = [] ∧
    grammar.outputs {sample with register := .bhasa} = [] ∧
    grammar.outputs {sample with objects := [(2,1)]} = [] ∧
    grammar.outputs {sample with role := .instrument} = [] ∧
    "havyavāh" ∉ grammar.outputs sample ∧
    "havyavāhana" ∉ grammar.outputs {sample with later := [(4,"agniḥ")]} := by
  decide

end Panini.Whole.OfferingKrt
