import Panini.Whole.SchoolStudy
import Panini.Certified.WordJoins

/-!
# A 4.2.55–59. Which dependency licenses this marked form?

One occurrence and one dependency frame are shared by the naming and
study readings. The lexical key uses SLP1. The lists describe possible
semantic roles of tokens with respect to the focus. Only the metre list
is ordered, from the beginning of the pragātha. Membership in more than
one list denotes alternative interpretations. The first *argument* of the
analysis and the first *metre* of a chant are separate requirements.
The case of the source is read from its actual suP, independently of
the genitive or locative sense of a name. No rule number is supplied.

Use the derivative branch for the nominatives, with ordinary aṇ in 55–56
where no other exception intervenes. Exclude the neuter svārtha supplement.
For 57 the implement must be used for striking in a game. For 58 use
action-denoting ghañ, including a gati or kāraka with its head. The game
restriction has ended. The primary suffix is supplied for the whole
formation and, in a compound, for its immediate right head. For names
we handle unsegmented keys and analysed compounds whose two supplied
IAST members concatenate to the citation. Members must describe the
actual immediate junction. We do not infer a compound from spelling.

Feed the resulting secondary affix, distinct from the primary one, to
6.3.71. This is the only internal change here. Output records the
pre-grading IAST base and marked suffix, before anusvāra, accent,
feminine formation and inflection. The accusative side uses SchoolStudy
unchanged, including its supplied title analysis, alternatives and loss.
Coincidence means equality at this interface across two proposed analyses.
It does not assert attestation of both readings of a given word.

Kāśikā numbering as in the project. See the contrasts paṅkti vs a medial
metre, fighter vs spectator, weapon vs ornament and pāta vs patana.
The Nyāsa on 58 and 6.3.71 gives the analysis of śyena + pāta in ghañ
followed by ña and the consequent mum on the first member.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.2.59.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.71.htm
-/

namespace Panini.Whole.SchoolEntry

open Certified Schools
open Associations (Related Frame linked linked_iff)

structure Input where
  lesson : SchoolStudy.Input
  subject : Subject
  link : Link
  feminine : Bool := false
  primary : Option String := none
  metres : List Nat := []
  stakes : List Nat := []
  fighters : List Nat := []
  implements : List Nat := []
  actions : List Nat := []

def Input.frame (x : Input) := x.lesson.frame
def Input.token (x : Input) := x.frame.source.token
def Input.base (x : Input) := SchoolStudy.citation (SchoolStudy.key x.lesson)

inductive Evidence where
  | openingMetre | stake | fighter | weapon | actionNoun
  deriving DecidableEq

def Evidence.suffix : Evidence → String
  | .weapon => "ṇa"
  | .actionNoun => "ña"
  | _ => "aṇ"

def Evidence.role : Evidence → Role
  | .openingMetre => .metre 0
  | .stake => .stake
  | .fighter => .fighter
  | .weapon => .weapon
  | .actionNoun => .action

def cited (x : Input) : Evidence → Bool
  | .openingMetre => x.metres.head? == some x.token
  | .stake => x.stakes.contains x.token
  | .fighter => x.fighters.contains x.token
  | .weapon => x.implements.contains x.token
  | .actionNoun => x.actions.contains x.token

def coherent (x : Input) : Bool :=
  match x.lesson.members with
  | none => true
  | some (l,r) => x.base == l ++ r

def Segmented (x : Input) :=
  ∀ l r, x.lesson.members = some (l,r) → x.base = l ++ r

private theorem coherent_iff (x : Input) : coherent x = true ↔ Segmented x := by
  cases e : x.lesson.members with
  | none => simp [coherent,Segmented,e]
  | some p => cases p; simp [coherent,Segmented,e]

/-- The semantic criterion is on token occurrences, independent of the
constructed Occasion queries. An observer or ornament alone never suffices. -/
def Describes (x : Input) : Evidence → Prop
  | .openingMetre => (∃ rest, x.metres = x.token :: rest) ∧
      x.subject = .pragatha ∧ x.link = .belongsTo
  | .stake => x.token ∈ x.stakes ∧ x.link = .belongsTo ∧ x.subject = .battle
  | .fighter => x.token ∈ x.fighters ∧ x.link = .belongsTo ∧ x.subject = .battle
  | .weapon => x.token ∈ x.implements ∧ x.subject = .game ∧
      x.feminine = true ∧ x.link = .occursIn
  | .actionNoun => x.token ∈ x.actions ∧ x.link = .occursIn ∧
      x.feminine = true ∧ x.primary = some "ghañ"

def Grant (x : Input) (e : Evidence) :=
  Related x.frame 0 ∧ Segmented x ∧ Describes x e

/-- Definitionally the nominative setting used by the four certificates. -/
private def nom : Associations.Setting Occasion where
  row _ := 0
  test _ := true
  meaning _ := True
  check _ := by simp

def test (x : Input) (e : Evidence) (p : Selection Occasion) :=
  propose nom p ⟨x.frame, ⟨e.role,x.subject,x.link,x.feminine,x.primary⟩,
    (x.token,x.frame.source.stem,.add e.suffix)⟩

private theorem cert {n : String} {p : Selection Occasion}
    {P : String → Occasion → String → Prop}
    (h : RuleExact n (propose nom p) (Accepts nom P)) (x : Input) (e : Evidence) :
    test x e p = true ↔ Related x.frame 0 ∧
      P x.frame.source.stem ⟨e.role,x.subject,x.link,x.feminine,x.primary⟩ e.suffix := by
  simp only [test,h.iff_spec]
  simp [Accepts,Law,nom,Input.token]

def rule : Evidence → Selection Occasion
  | .openingMetre => opening
  | .stake | .fighter => combat
  | .weapon => sport
  | .actionNoun => action

def eligible (x : Input) (e : Evidence) :=
  coherent x && cited x e && test x e (rule e)

theorem eligible_iff (x : Input) (e : Evidence) : eligible x e = true ↔ Grant x e := by
  have first : x.metres.head? = some x.token ↔ ∃ rest, x.metres = x.token :: rest := by
    cases x.metres <;> simp
  cases e <;> simp [eligible,cited,coherent_iff,first,rule,cert exactOpening,
    cert exactCombat,cert exactSport,cert exactAction,Evidence.role,Evidence.suffix,
    Grant,Describes,and_assoc,and_left_comm,and_comm]

def allEvidence : List Evidence := [.openingMetre,.stake,.fighter,.weapon,.actionNoun]

structure Pending where
  scene : Input
  outer : String

def names : Pass Input Evidence Pending where
  accepts x := ∃ e, Grant x e
  allows x e p := Grant x e ∧ p = ⟨x,e.suffix⟩
  run x := (allEvidence.filter (eligible x)).map fun e => (e, ⟨x,e.suffix⟩)
  checked := by
    intro x e p
    have all : e ∈ allEvidence := by cases e <;> decide
    simp only [List.mem_map, List.mem_filter, eligible_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨_,⟨_,h⟩,rfl,rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨e,⟨all,h⟩,rfl,rfl⟩
  progress := by
    intro x
    exact ⟨fun ⟨e,h⟩ => ⟨e,_,h,rfl⟩,fun ⟨e,_,h,_⟩ => ⟨e,h⟩⟩

/-! ## An internal junction licensed by the selected outer suffix. -/

def attempt (p : Pending) (l r : String) : WordJoins.Query :=
  ⟨{left := l, right := r, affixOfRight := p.scene.primary.getD "", outer := p.outer},
    l ++ "m"⟩

def insertM (p : Pending) : Bool :=
  match p.scene.lesson.members with
  | some (l,r) => WordJoins.addM WordJoins.fall (attempt p l r)
  | none => false

def NeedsM (x : Input) (a : String) :=
  (x.lesson.members = some ("śyena","pāta") ∨ x.lesson.members = some ("tila","pāta")) ∧
    x.primary = some "ghañ" ∧ a = "ña"

theorem insertM_iff (p : Pending) : insertM p = true ↔ NeedsM p.scene p.outer := by
  cases h : p.scene.lesson.members with
  | none => simp [insertM,h,NeedsM]
  | some pair =>
    rcases pair with ⟨l,r⟩
    cases k : p.scene.primary <;>
      simp [insertM,h,WordJoins.exactFall.iff_spec,WordJoins.Fall,WordJoins.WithM,
        WordJoins.Inside,attempt,NeedsM,k,← or_and_right,and_assoc]

inductive Form where
  | marked (token : Nat) (base suffix : String)
  | silent (token : Nat) (base suffix : String)
  | phrase (args : List Nat)
  deriving DecidableEq, Repr

def Changed (x : Input) (a : String) (o : Form) :=
  ∃ l, x.lesson.members = some (l,"pāta") ∧ (l = "śyena" ∨ l = "tila") ∧
    x.primary = some "ghañ" ∧ a = "ña" ∧ o = .marked x.token (l ++ "m" ++ "pāta") a

def Realized (x : Input) (a : String) (o : Form) :=
  Changed x a o ∨ (¬ NeedsM x a ∧ o = .marked x.token x.base a)

def realize (p : Pending) : Form :=
  let x := p.scene
  let base := if insertM p then
      match x.lesson.members with
      | some (l,r) => l ++ "m" ++ r
      | none => x.base
    else x.base
  .marked x.token base p.outer

theorem realize_iff (p : Pending) (o : Form) :
    realize p = o ↔ Realized p.scene p.outer o := by
  simp only [realize, Realized]
  constructor
  · intro h
    split at h
    · rename_i yes
      obtain ⟨e|e,u,v⟩ := (insertM_iff p).mp yes
      · exact .inl ⟨"śyena",e,.inl rfl,u,v,by simpa [e] using h.symm⟩
      · exact .inl ⟨"tila",e,.inr rfl,u,v,by simpa [e] using h.symm⟩
    · exact .inr ⟨mt (insertM_iff p).mpr (by assumption),h.symm⟩
  · rintro (⟨l,e,b,u,v,rfl⟩ | ⟨n,rfl⟩)
    · have yes : NeedsM p.scene p.outer := by
        refine ⟨?_,u,v⟩
        rcases b with rfl|rfl
        · exact .inl e
        · exact .inr e
      simp [(insertM_iff p).mpr yes,e]
    · simp [mt (insertM_iff p).mp n]

def junction : Pass Pending Unit Form where
  accepts _ := True
  allows p _ o := Realized p.scene p.outer o
  run p := [((),realize p)]
  checked := by
    intro p u o
    cases u
    simp [← realize_iff,eq_comm]
  progress := by
    intro p
    exact ⟨fun _ => ⟨(),_,(realize_iff p _).mp rfl⟩,fun _ => trivial⟩

def naming := names.chain junction (by intro _ _ _ _; trivial)

def Named (x : Input) (o : Form) :=
  ∃ e, Grant x e ∧ Realized x e.suffix o

-- connects: Panini.Certified.Schools | Panini.Certified.WordJoins | naming_iff | The actual secondary suffix on the nominated token controls internal mum at the supplied ghañ junction.
theorem naming_iff (x : Input) (o : Form) : o ∈ naming.outputs x ↔ Named x o := by
  rw [Pass.realizes]
  constructor
  · rintro ⟨⟨e,p,_⟩,⟨h,k⟩,j⟩
    change p = ⟨x,e.suffix⟩ at k
    subst p
    exact ⟨e,h,j⟩
  · rintro ⟨e,h,j⟩
    exact ⟨(e,⟨x,e.suffix⟩,()),⟨h,rfl⟩,j⟩

/-- Characterize exactly when there is an internal edit, without a pending
suffix or an advisory flag in the input. -/
theorem mum_iff (x : Input) :
    (∃ e p, (e,p) ∈ names.run x ∧ insertM p = true) ↔
      Grant x .actionNoun ∧
      (x.lesson.members = some ("śyena","pāta") ∨ x.lesson.members = some ("tila","pāta")) := by
  constructor
  · rintro ⟨e,p,h,k⟩
    obtain ⟨g,t⟩ := (names.checked x e p).mp h
    change p = ⟨x,e.suffix⟩ at t
    subst p
    obtain ⟨b,_,m⟩ := (insertM_iff _).mp k
    change e.suffix = "ña" at m
    cases e <;> simp [Evidence.suffix] at m
    exact ⟨g,b⟩
  · rintro ⟨g,b⟩
    exact ⟨.actionNoun,⟨x,"ña"⟩,(names.checked ..).mpr ⟨g,rfl⟩,
      (insertM_iff _).mpr ⟨b,g.2.2.2.2.2,rfl⟩⟩

/-! ## Single-frame dispatch and recovery of competing readings. -/

def normalize : SchoolStudy.Output → Form
  | .marked t b a => .marked t (SchoolStudy.citation b) a
  | .silent t b a => .silent t (SchoolStudy.citation b) a
  | .phrase args => .phrase args

def studies (l : SchoolStudy.Input) :=
  (SchoolStudy.pipeline.outputs l).map normalize

def Studied (l : SchoolStudy.Input) (o : Form) :=
  ∃ raw, SchoolStudy.Licensed l raw ∧ normalize raw = o

theorem studies_iff (l : SchoolStudy.Input) (o : Form) :
    o ∈ studies l ↔ Studied l o := by
  simp only [studies,List.mem_map,SchoolStudy.effect_iff,Studied]

theorem exclusive (x : Input) (h : Related x.frame 0) : ¬ SchoolStudy.Eligible x.lesson := by
  intro u
  obtain ⟨i,e,_,k⟩ := h.2.2.2
  obtain ⟨j,f,b,_⟩ := u.1.2.2.2
  change x.lesson.frame.source.ending = _ at e
  rw [e] at f
  cases f
  change i.val < 3 at k
  change 3 ≤ i.val at b
  omega

def run (x : Input) : List Form :=
  if linked x.frame 0 then naming.outputs x else studies x.lesson

-- connects: Panini.Whole.SchoolStudy | Panini.Certified.WordJoins | output_iff | A single linked source determines whether the secondary suffix reaches a name-internal junction or the restrictions and loss of the pupil construction.
theorem output_iff (x : Input) (o : Form) :
    o ∈ run x ↔ Named x o ∨ Studied x.lesson o := by
  unfold run
  split
  · rename_i nomCase
    rw [naming_iff]
    refine ⟨Or.inl, ?_⟩
    rintro (h|⟨_,⟨h,_⟩,_⟩)
    · exact h
    · exact (exclusive x ((linked_iff ..).mp nomCase) h).elim
  · rename_i notNom
    rw [studies_iff]
    refine ⟨Or.inr, ?_⟩
    rintro (⟨_,h,_⟩|h)
    · exact (notNom ((linked_iff ..).mpr h.1)).elim
    · exact h

theorem progress (x : Input) :
    ((∃ e, Grant x e) ∨ SchoolStudy.Eligible x.lesson) ↔ ∃ o, o ∈ run x := by
  constructor
  · rintro (⟨e,h⟩|h)
    · exact ⟨_,(output_iff ..).mpr (.inl ⟨e,h,(realize_iff ⟨x,e.suffix⟩ _).mp rfl⟩)⟩
    · obtain ⟨_,raw,m,_⟩ := (SchoolStudy.productive _).mp h
      exact ⟨_,(output_iff ..).mpr (.inr ⟨raw,(SchoolStudy.effect_iff ..).mp m,rfl⟩)⟩
  · rintro ⟨o,m⟩
    rcases (output_iff ..).mp m with ⟨e,h,_⟩|⟨_,h,_⟩
    · exact .inl ⟨e,h⟩
    · exact .inr h.1

/-- There are five tests of supplied token roles, each with one possible
junction result, or a call to the existing bounded study pipeline.
All remaining traversals are structural on finite strings and lists. -/
theorem bound (x : Input) : (run x).length ≤ 14 := by
  unfold run
  split
  · rw [naming,Pass.outputs_chain]
    have h (ps : List Pending) : (ps.flatMap junction.outputs).length = ps.length := by
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        rw [List.flatMap_cons,List.length_append,ih]
        change 1 + ps.length = ps.length + 1
        omega
    rw [h]
    simp only [Pass.outputs,names,List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) (by decide)
  · rw [studies,List.length_map]
    exact SchoolStudy.bound _

theorem marked_iff (l : SchoolStudy.Input) (t : Nat) (b a : String) :
    Form.marked t b a ∈ studies l ↔
    SchoolStudy.Eligible l ∧ ¬ SchoolStudy.Loss l ∧ t = l.frame.source.token ∧
    b = SchoolStudy.citation (SchoolStudy.key l) ∧ ∃ k, SchoolStudy.Wins l k ∧ a = k.mark := by
  rw [studies_iff]
  constructor
  · rintro ⟨raw,⟨h,⟨k,w,(⟨_,rfl⟩|⟨n,rfl⟩)⟩|⟨_,_,rfl⟩⟩,eq⟩ <;>
      simp only [normalize,Form.marked.injEq,reduceCtorEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact ⟨h,n,rfl,rfl,k,w,rfl⟩
  · rintro ⟨h,n,rfl,rfl,k,w,rfl⟩
    exact ⟨_,⟨h,.inl ⟨k,w,.inr ⟨n,rfl⟩⟩⟩,rfl⟩

def Ordinary (x : Input) :=
  Describes x .openingMetre ∨ Describes x .stake ∨ Describes x .fighter

private theorem ordinary_iff (x : Input) :
    Ordinary x ↔ ∃ e, Describes x e ∧ e.suffix = "aṇ" := by
  constructor
  · rintro (h|h|h)
    · exact ⟨.openingMetre,h,rfl⟩
    · exact ⟨.stake,h,rfl⟩
    · exact ⟨.fighter,h,rfl⟩
  · rintro ⟨e,h,u⟩
    cases e <;> simp [Evidence.suffix] at u
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)

private theorem common_mark (e : Evidence) (k : SchoolStudy.Ground)
    (m : e.suffix = k.mark) : e.suffix = "aṇ" ∧ k = .ordinary := by
  cases e <;> cases k <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- These two analyses may differ in case, title history and semantic
role. Keep the token and lexical key fixed. Even a successful ordinary
study grant fails to coincide if the winning outer aṇ undergoes luk.
A competing special study grant can also destroy a coincidence. -/
-- connects: Panini.Certified.Schools | Panini.Whole.SchoolStudy | coincidence_iff | Recover exactly the opening or combat readings whose visible aṇ also survives title competition and loss in an alternative accusative analysis.
theorem coincidence_iff (x : Input) (l : SchoolStudy.Input)
    (token : x.token = l.frame.source.token)
    (base : SchoolStudy.key x.lesson = SchoolStudy.key l) :
    (∃ o, o ∈ naming.outputs x ∧ o ∈ studies l) ↔
      Related x.frame 0 ∧ Segmented x ∧ Ordinary x ∧ SchoolStudy.Eligible l ∧
      ¬ SchoolStudy.Loss l ∧
      ∀ k, k ≠ .ordinary → ¬ SchoolStudy.Applies l k := by
  constructor
  · rintro ⟨o,u,v⟩
    obtain ⟨e,g,d⟩ := (naming_iff ..).mp u
    obtain ⟨b,rfl⟩ : ∃ b, o = .marked x.token b e.suffix := by
      rcases d with ⟨_,_,_,_,_,eq⟩|⟨_,eq⟩ <;> exact ⟨_,eq⟩
    obtain ⟨h,n,_,_,k,w,m⟩ := (marked_iff ..).mp v
    obtain ⟨a,rfl⟩ := common_mark e k m
    exact ⟨g.1,g.2.1,(ordinary_iff x).mpr ⟨e,g.2.2,a⟩,h,n,
      (SchoolStudy.fallback_iff l h).mp ((SchoolStudy.choices_iff l h _).mpr w)⟩
  · rintro ⟨r,s,u,h,n,f⟩
    obtain ⟨e,d,a⟩ := (ordinary_iff x).mp u
    have no : ¬ NeedsM x e.suffix := by simp [NeedsM,a]
    have w := (SchoolStudy.choices_iff l h _).mp ((SchoolStudy.fallback_iff l h).mpr f)
    exact ⟨.marked x.token x.base e.suffix,
      (naming_iff ..).mpr ⟨e,⟨r,s,d⟩,.inr ⟨no,rfl⟩⟩,
      (marked_iff ..).mpr ⟨h,n,token,congrArg SchoolStudy.citation base,.ordinary,w,a⟩⟩

/-! ## Controls. These test the full dispatcher, including failed analyses. -/

private def topic (k : String) (i : Fin 21 := 0) : SchoolStudy.Input :=
  {frame := ⟨⟨7,k,.sup i⟩,11,[7,11],[(7,11)]⟩,sense := .knows}

private def chant : Input :=
  {lesson := topic "paNkti",subject := .pragatha,link := .belongsTo,metres := [7,8]}

example : run chant = [.marked 7 "paṅkti" "aṇ"] := by decide
example : run {chant with metres := [8,7]} = [] := by decide
example : run {chant with lesson := {chant.lesson with
    frame := {chant.frame with dependencies := [(11,7)]}}} = [] := by decide

/-- Alternative grammatical case on the same token, with a proposed
knowledge reading. This tests formal ambiguity at the marked interface. -/
example : run {chant with lesson := topic "paNkti" 3} = run chant := by decide
example : run {chant with lesson := {topic "paNkti" 3 with sense := .other}} = [] := by decide
example : run {chant with lesson := topic "paNkti" 6} = [] := by decide

private def battle : Input :=
  {lesson := topic "suBadrA",subject := .battle,link := .belongsTo,stakes := [7]}

example : run battle = [.marked 7 "subhadrā" "aṇ"] := by decide
example : run {battle with stakes := [],fighters := [8]} = [] := by decide
example : run {battle with lesson := topic "ahimAla" 2,stakes := [],fighters := [7]} =
    [.marked 7 "ahimāla" "aṇ"] := by decide

private def game : Input :=
  {lesson := topic "daRqa", subject := .game,link := .occursIn,feminine := true,
   implements := [7]}

example : run game = [.marked 7 "daṇḍa" "ṇa"] := by decide
example : run {game with subject := .other} = [] := by decide
example : run {game with feminine := false} = [] := by decide

private def hawk : Input :=
  {lesson := {topic "SyenapAta" with members := some ("śyena","pāta")},
   subject := .game,link := .occursIn,feminine := true,actions := [7],
   primary := some "ghañ"}

example : run hawk = [.marked 7 "śyenampāta" "ña"] := by decide
example : run {hawk with primary := some "lyuṭ"} = [] := by decide
example : run {hawk with actions := []} = [] := by decide
example : run {hawk with lesson := {hawk.lesson with members := some ("tila","pāta")}} =
    [] := by decide
example : run {hawk with
    subject := .other,lesson := {topic "tilapAta" with members := some ("tila","pāta")}} =
    [.marked 7 "tilampāta" "ña"] := by decide
example : run {hawk with
    subject := .other,lesson := {topic "daRqapAta" with members := some ("daṇḍa","pāta")}} =
    [.marked 7 "daṇḍapāta" "ña"] := by decide

/-- With an accusative ending, even residual nominative role annotations
cannot add mum. The study pipeline still enforces its own special choice
and any subsequent loss of precisely that suffix. -/
example : run {hawk with lesson := {topic "SyenapAta" 3 with
    members := some ("śyena","pāta")}} = [.marked 7 "śyenapāta" "aṇ"] := by decide
example : run {chant with lesson := topic "krama" 3} =
    [.marked 7 "krama" "vun"] := by decide
example : run {chant with lesson := {topic "kaWa" 3 with
    origin := .prokta "kaWa" 104 .mantra, phrase := true}} =
    [.silent 7 "kaṭha" "aṇ"] := by decide

end Panini.Whole.SchoolEntry
