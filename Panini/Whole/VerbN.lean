import Panini.Whole.RootLoss
import Panini.Whole.NayaPrefix
import Panini.Certified.EndingChanges
import Panini.Certified.RootGrades
import Panini.Certified.ClusterChanges
import Panini.Certified.StemElisions

/-!
# The n of prefixed han, after formation of its present stem

Scope is adjacent preverb + lexical han in saṃhitā, with the root occurrence,
its syntactic links and a licensed laṭ cell supplied. Assume ordinary
unreduplicated active after śap-luk (third plural, first dual or first
plural), or passive third singular with yak and te already assigned.
The marker k belongs to ya-k alone. Only ya is adjacent to the root.
No claim about voice selection, accents, or external
sandhi beyond pause. The only proposed ṇ is the root-final consonant.
The second n in ghnanti lies in the ending, outside that proposal.

Kāśikā 8.4.22–23 gives pra- and pari- with haṇyate, ghnanti and both
readings before v and m. We use the pinned short-a condition. The two
other preverbs in Naya.Pre have no triggering r or ṣ in their window.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/8/04/
Nyāsa explicitly explains the negative example by 6.4.98 then 7.3.54.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.22.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.98.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.54.htm

All stages are total. After the finite scan of dependency links, one
affix and one intervening stem feed a filter of two nasal candidates.
Each survivor has one transcription, including the pause treatment of as.
-/

namespace Panini.Whole.VerbN
open Certified
open ClusterChanges (lit)
open Grammar

abbrev Text := List Char

inductive Cell where
  | thirdPlural | passive | firstDual | firstPlural
  deriving DecidableEq

inductive Nasal where
  | dental | retro
  deriving DecidableEq

structure Input where
  pre : Naya.Pre
  cell : Cell
  node : Nat
  links : List Nat
  reference : Particles.Reference := .nonSubstantial
  joined : Bool := true

def tag (x : Input) : Particles.Query :=
  {item := .lexeme x.pre.text,action := ⟨x.node,.other "han",true⟩,
   related := x.links,reference := x.reference,result := [.nipata,.upasarga]}

def valid (x : Input) := x.joined && Particles.upasarga (tag x)
def Domain (x : Input) :=
  x.joined = true ∧ x.reference = .nonSubstantial ∧ x.node ∈ x.links

theorem valid_iff (x : Input) : valid x = true ↔ Domain x := by
  have m : x.pre.text ∈ Batch.B015.pradi := by cases x.pre <;> decide
  simp only [valid,Bool.and_eq_true,Particles.exactUpasarga.iff_spec]
  simp [Particles.upasargaSpec,Particles.pradi,Particles.attached,tag,Domain,
    ← List.mem_iff_append,m]

/-! ## Material that actually comes directly after han -/

def plural : EndingChanges.Jh :=
  {domain := .active,host := ['h','a','n'],after := ['i'],output := ['a','n','t','i']}

def ng : Retention.Request :=
  {left := [some ⟨.han,.h,[.a,.n],.other⟩],suffix := .other,front := .ordinary .a,
    result := .asNg,classes := [.sarvadhatuka],markers := []}

def affix : Cell → StemElisions.Affix
  | .thirdPlural =>
    {sounds := if EndingChanges.defaultRun plural then plural.output else ['J','i'],
     marks := if Retention.fromClass ng then ['N'] else [],series := .sarva}
  | .passive => {sounds := ['y','a'],marks := ['k']}
  | .firstDual => RootLoss.ending .firstDual
  | .firstPlural => RootLoss.ending .firstPlural

def external : Cell → Text
  | .passive => ['t','e']
  | _ => []

def material : Cell → Text
  | .thirdPlural => ['a','n','t','i']
  | .passive => ['y','a']
  | .firstDual => ['v','a','s']
  | .firstPlural => ['m','a','s']

def markers : Cell → Text
  | .passive => ['k']
  | _ => ['N']

-- connects: Panini.Certified.EndingChanges | Panini.Certified.Retention | contact | The living jh of active plural yields a vowel onset with effective ṅit, even though no ṅ occurs in anti.
theorem contact (c : Cell) :
    (affix c).sounds = material c ∧ (affix c).marks = markers c := by
  cases c with
  | thirdPlural =>
    have a : EndingChanges.DefaultChange plural :=
      ⟨⟨rfl,.inl rfl⟩,by simp [EndingChanges.Doubled,plural],
        by simp [EndingChanges.Middle,plural],rfl⟩
    have b : Retention.classSpec ng := ⟨by simp [ng],by simp [ng],rfl⟩
    simp only [affix,(EndingChanges.exactAnt.iff_spec _).mpr a,
      (Retention.exactClass.iff_spec _).mpr b,if_true]
    exact ⟨rfl,rfl⟩
  | passive => exact ⟨rfl,rfl⟩
  | firstDual =>
    obtain ⟨_,_,_,_,s,_,h⟩ := RootLoss.ending_ok .firstDual
    refine ⟨s,?_⟩
    change (if Retention.fromClass (RootLoss.transfer .firstDual) then ['N'] else []) = ['N']
    rw [if_pos ((Retention.exactClass.iff_spec _).mpr h)]
  | firstPlural =>
    obtain ⟨_,_,_,_,s,_,h⟩ := RootLoss.ending_ok .firstPlural
    refine ⟨s,?_⟩
    change (if Retention.fromClass (RootLoss.transfer .firstPlural) then ['N'] else []) = ['N']
    rw [if_pos ((Retention.exactClass.iff_spec _).mpr h)]

def deletion (c : Cell) : StemElisions.Penult :=
  {verb := .han,left := ['h'],middle := 'a',last := 'n',following := affix c,out := ['h','n']}

def inner (c : Cell) : Text :=
  let d := deletion c
  if StemElisions.five d then d.out else d.old

def initial (c : Cell) (s : Text) : RootGrades.Initial :=
  {root := .han,copy := .none,rest := s.tail,directMarkers := (affix c).marks,
   result := 'G' :: s.tail}

def host (c : Cell) : Text :=
  let q := initial c (inner c)
  if RootGrades.hanRun q then q.result else inner c

theorem loss (c : Cell) : StemElisions.five (deletion c) = true ↔ c = .thirdPlural := by
  rw [StemElisions.exactFive.iff_spec]
  have h : StemElisions.Vowel (affix c) ↔ c = .thirdPlural := by
    unfold StemElisions.Vowel
    rw [(contact c).1]
    cases c <;> simp [material,StemElisions.vowels]
  have k : (affix c).tag ≠ .ang := by cases c <;> decide
  have m : StemElisions.Marked (affix c) := by
    unfold StemElisions.Marked
    rw [(contact c).2]
    cases c <;> decide
  simp [StemElisions.Five,StemElisions.Lose,deletion,h,k,m]

def shortForm (c : Cell) : Text :=
  if c = .thirdPlural then ['h','n'] else ['h','a','n']

def stem (c : Cell) : Text :=
  if c = .thirdPlural then ['G','n'] else ['h','a','n']

theorem inner_eq (c : Cell) : inner c = shortForm c := by
  simp only [inner,loss,shortForm]
  rfl

-- connects: Panini.Certified.StemElisions | Panini.Certified.RootGrades | stem_eq | The lost vowel leaves literal h-n adjacency, supplying the velar replacement even in the absence of ñ or ṇ markers.
theorem stem_eq (c : Cell) : host c = stem c := by
  have h : RootGrades.hanRun (initial c (inner c)) = true ↔ c = .thirdPlural := by
    rw [RootGrades.exactHan.iff_spec,inner_eq]
    simp only [RootGrades.Han,initial,(contact c).2]
    cases c <;> simp [shortForm,markers]
  simp only [host,h,inner_eq,stem]
  cases c <;> rfl

/-! ## A span built from the surviving sounds -/

def letter (c : Char) : ClusterChanges.Letter :=
  ((Phonemes.readSound? c).map lit).getD .other

def Nasal.sound : Nasal → Sound
  | .dental => .n
  | .retro => .«ṇ»

def ask (p : Naya.Pre) (i : Nat) (s a : Text) (n : Nasal) : ClusterChanges.Verbal :=
  let w := p.window
  let u : ClusterChanges.Span :=
    {w with
      gap := w.gap ++ (s.dropLast.map fun k => .segment (letter k))
      target := (s.getLast?.map letter).getD .other}
  {w := {u with out := u.emit n.sound},source := .upasarga i,node := i,verb := "hanti",
   following := a.head?.map letter}

def trial (x : Input) (n : Nasal) :=
  ask x.pre x.node (host x.cell) (affix x.cell).sounds n

def allowed (x : Input) : Nasal → Bool
  | .retro => ClusterChanges.hanRun (trial x .retro)
  | .dental => !ClusterChanges.hanRun (trial x .retro) ||
      ClusterChanges.hanChoice (trial x .dental)

/-- Independent criterion on the cell and source. A non-triggering
preverb and the weak third plural leave dental n. The first-person
forms preserve the dental option even with a triggering preverb. -/
def Eligible (p : Naya.Pre) (c : Cell) : Nasal → Prop
  | .retro => Naya.Retracts p ∧ c ≠ .thirdPlural
  | .dental => ¬Naya.Retracts p ∨ c ≠ .passive

theorem environment (x : Input) (n : Nasal) :
    (ClusterChanges.Prefix (trial x n) ↔ Naya.Retracts x.pre) ∧
    (ClusterChanges.Han (trial x n) ↔ x.cell ≠ .thirdPlural) ∧
    ((trial x n).following = some (lit .v) ∨ (trial x n).following = some (lit .m) ↔
      x.cell = .firstDual ∨ x.cell = .firstPlural) := by
  simp only [trial,stem_eq,(contact x.cell).1,ClusterChanges.Prefix,← ClusterChanges.sound_iff,
    ← ClusterChanges.kill_iff]
  rcases x with ⟨p,c,i,ls,r,j⟩
  simp only [ask,ClusterChanges.kill,and_true,Naya.Retracts]
  cases p <;> cases c <;> cases n <;> decide

theorem proposals (x : Input) : ClusterChanges.Changes (trial x .retro).w ∧
    ClusterChanges.Keeps (trial x .dental).w := by
  simp only [trial,stem_eq,(contact x.cell).1]
  rcases x with ⟨p,c,i,ls,r,j⟩
  cases p <;> cases c <;> exact ⟨rfl,rfl⟩

-- connects: Panini.Certified.RootGrades | Panini.Certified.ClusterChanges | option_iff | The gh directly before n excludes both grants. A surviving short a permits a second outcome precisely before v or m.
theorem option_iff (x : Input) (n : Nasal) :
    allowed x n = true ↔ Eligible x.pre x.cell n := by
  obtain ⟨p,h,_⟩ := environment x .retro
  obtain ⟨u,g,f⟩ := environment x .dental
  obtain ⟨a,b⟩ := proposals x
  cases n with
  | retro =>
    rw [allowed,ClusterChanges.exactHan.iff_spec]
    simp only [ClusterChanges.HanSpec,p,h,a,and_true,Eligible]
  | dental =>
    simp only [allowed,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      ClusterChanges.exactHan.iff_spec,ClusterChanges.exactHanChoice.iff_spec,
      ClusterChanges.HanSpec,ClusterChanges.HanChoiceSpec,ClusterChanges.EitherForm,
      p,h,a,u,g,f,b,true_or,and_true,Eligible]
    by_cases k : Naya.Retracts x.pre <;> cases x.cell <;> simp [k]

/-! ## At pause -/

def transcribe (s : Text) := (Phonemes.slpToIAST? (String.mk s)).getD ""

def atPause (s : String) :=
  ((Ru.grammar Ru.chosen).outputs {body := s}).head?.getD ""

theorem atPause_eq (s : String) : atPause s = s ++ "aḥ" := by
  rw [atPause,Ru.actual,Ru.schedule]
  rfl

def render (x : Input) (n : Nasal) : String :=
  let root := (host x.cell).dropLast ++ [if n = .retro then 'R' else 'n']
  let ending := (affix x.cell).sounds ++ external x.cell
  if ending.reverse.take 2 == ['s','a'] then
    atPause (x.pre.text ++ transcribe (root ++ ending.dropLast.dropLast))
  else x.pre.text ++ transcribe (root ++ ending)

def expected (p : Naya.Pre) (c : Cell) (n : Nasal) :=
  p.text ++ (if c = .thirdPlural then "gh" else "ha") ++
  (if n = .retro then "ṇ" else "n") ++
  match c with
  | .thirdPlural => "anti"
  | .passive => "yate"
  | .firstDual => "vaḥ"
  | .firstPlural => "maḥ"

-- connects: Panini.Whole.RootLoss | Panini.Whole.RuGrammar | render_eq | Actual vas and mas supply both the optionality context and the surviving final as resolved at pause.
theorem render_eq (x : Input) (n : Nasal) :
    render x n = expected x.pre x.cell n := by
  simp only [render,stem_eq,(contact x.cell).1,atPause_eq]
  cases x.pre <;> cases x.cell <;> cases n <;> rfl

def derive (x : Input) : List (Nasal × String) :=
  if valid x then
    ([Nasal.dental,.retro].filter (allowed x)).map fun n => (n,render x n)
  else []

def Reading (x : Input) (n : Nasal) (s : String) :=
  Domain x ∧ Eligible x.pre x.cell n ∧ s = expected x.pre x.cell n

-- connects: Panini.Certified.Particles | Panini.Certified.ClusterChanges | checked | Test the dependency on this occurrence of han before admitting any dental or retroflex surface branch.
theorem checked (x : Input) (n : Nasal) (s : String) :
    (n,s) ∈ derive x ↔ Reading x n s := by
  have mem : n ∈ [Nasal.dental,.retro] := by cases n <;> decide
  simp only [derive,Reading]
  split
  · rename_i h
    rw [List.mem_map]
    constructor
    · rintro ⟨z,hz,e⟩
      cases e
      exact ⟨(valid_iff x).mp h,(option_iff ..).mp (List.mem_filter.mp hz).2,render_eq ..⟩
    · rintro ⟨_,a,b⟩
      exact ⟨n,List.mem_filter.mpr ⟨mem,(option_iff ..).mpr a⟩,
        Prod.ext rfl ((render_eq x n).trans b.symm)⟩
  · rename_i h
    simp [mt (valid_iff x).mpr h]

def witness (x : Input) :=
  if x.pre == .pra || x.pre == .pari then
    if x.cell == .thirdPlural then Nasal.dental else .retro
  else .dental

theorem progress (x : Input) : Domain x ↔ ∃ n s, Reading x n s := by
  refine ⟨fun h => ⟨witness x,_,h,?_,rfl⟩,fun ⟨_,_,h,_,_⟩ => h⟩
  unfold witness
  cases x.pre <;> cases x.cell <;> simp [Eligible,Naya.Retracts]

def grammar : Pass Input Nasal String := ⟨Domain,Reading,derive,checked,progress⟩

theorem complete (x : Input) (s : String) :
    s ∈ grammar.outputs x ↔ Domain x ∧
      ∃ n, Eligible x.pre x.cell n ∧ s = expected x.pre x.cell n := by
  rw [Pass.realizes]
  simp only [grammar,Reading,exists_and_left]

theorem productive (x : Input) (h : Domain x) :
    ∃ s, s ∈ grammar.outputs x := by
  obtain ⟨n,s,r⟩ := (progress x).mp h
  exact ⟨s,(grammar.realizes x s).mpr ⟨n,r⟩⟩

theorem bound (x : Input) : (grammar.outputs x).length ≤ 2 := by
  simp only [Pass.outputs,grammar,derive,List.length_map]
  split
  · rw [List.length_map]
    exact List.length_filter_le _ _
  · exact Nat.zero_le _

def sample (p : Naya.Pre) (c : Cell) : Input :=
  {pre := p,cell := c,node := 7,links := [5,7,7]}

theorem examples :
    grammar.outputs (sample .pra .passive) = ["prahaṇyate"] ∧
    grammar.outputs (sample .pra .thirdPlural) = ["praghnanti"] ∧
    grammar.outputs (sample .pra .firstDual) = ["prahanvaḥ","prahaṇvaḥ"] ∧
    grammar.outputs (sample .pari .firstPlural) = ["parihanmaḥ","parihaṇmaḥ"] ∧
    grammar.outputs (sample .upa .passive) = ["upahanyate"] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    "praghṇanti" ∉ grammar.outputs (sample .pra .thirdPlural) ∧
    "prahanyate" ∉ grammar.outputs (sample .pra .passive) ∧
    "upahaṇyate" ∉ grammar.outputs (sample .upa .passive) ∧
    grammar.outputs {sample .pra .firstDual with links := [5,8]} = [] ∧
    grammar.outputs {sample .pra .firstDual with reference := .substance} = [] ∧
    grammar.outputs {sample .pra .firstDual with joined := false} = [] := by
  obtain ⟨a,b,_,_,u⟩ := examples
  rw [a,b,u]
  exact ⟨by decide,by decide,by decide,rfl,rfl,rfl⟩

end Panini.Whole.VerbN
