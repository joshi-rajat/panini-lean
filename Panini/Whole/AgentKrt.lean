import Panini.Whole.Pass
import Panini.Derivation.Markers
import Panini.Certified.LexicalChanges
import Panini.Certified.KrtFormation
import Panini.Certified.Absolutives
import Panini.Certified.StemChanges
import Panini.Certified.VrddhiBases

/-!
# Two agent suffixes heard as a, with opposite effects on the new ā

The Kāśikā on 6.1.45 makes the change before affix selection and cites
su + glai and su + mlai. The resulting ā licenses two local grants with
a preverb. In the comparison of 3.1.136 and 141, ka normally wins.
The explicit śyaiṅ and ava + ṣo mentions restore ṇa. We take the first
Nyāsa explanation of ava + ṣo, as in Certified.KrtFormation. The marker
which disappears determines ā loss or yuk on the verbal base.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.45.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.136.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.141.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.33.htm

Scope is the ka versus ṇa subsystem on these four lexical entries. The
analysis supplies the role, preverbs in order and stem onset (including
dental s of ṣo). Only the nearest preverb governs the named combination.
Preverb identity is in IAST. The result retains the preverbs separately
from the derived SLP1 stem. Other prefix combinations are predictions at
this interface, without claims of attestation. No licensing of preverbs,
other agent suffixes such as ṇvul or tṛc, additional upapadas, accent,
inflection, or sandhi across the preverb boundary. In particular this is
distinct from YuVuStem's ci/lū substitutions and LexPitch's kṝ compound.

Two acyclic passes. The first scans a finite preverb list and compares
two grants, the second parses two phones and makes one stem edit. No
new affix selection is attempted after ā disappears.
-/

namespace Panini.Whole.AgentKrt
open Certified Batch Derivation
open KrtFormation
open B008 (oral)
abbrev Text := List Char

inductive Root where
  | glai | mlai | shyai | so
  deriving DecidableEq

def Root.key : Root → String
  | .glai => "glai" | .mlai => "mlai" | .shyai => "śyaiṅ" | .so => "ṣo.end"

def Root.vowel : Root → B123.V
  | .so => .o | _ => .ai

/-- The three alphabets used by the upstream and downstream interfaces. -/
structure Initial where
  sound : B123.C
  iast : String
  slp : Char

def Root.onset : Root → List Initial
  | .glai => [⟨.g,"g",'g'⟩,⟨.l,"l",'l'⟩]
  | .mlai => [⟨.m,"m",'m'⟩,⟨.l,"l",'l'⟩]
  | .shyai => [⟨.sh,"ś",'S'⟩,⟨.y,"y",'y'⟩]
  | .so => [⟨.s,"s",'s'⟩]

def Root.front (r : Root) := r.onset.map Initial.slp

def site (r : Root) (v : B123.V) : LexicalChanges.FinalSite :=
  let l := r.onset.map fun c => B123.Phone.con c.sound
  ⟨.upadesaRoot,l,.vow r.vowel,none,l ++ [.vow v]⟩

def normalize (r : Root) : B123.V :=
  if LexicalChanges.lexA (site r .aa) then .aa else r.vowel

theorem prepared (r : Root) : normalize r = .aa := by cases r <;> rfl

theorem normalization (r : Root) (v : B123.V) :
    LexicalChanges.FinalA (site r v) ↔ v = normalize r := by
  rw [prepared]
  constructor
  · intro h
    simpa [site] using h.2.2.2
  · rintro rfl
    apply (LexicalChanges.exactFinalA.iff_spec _).mp
    cases r <;> rfl

structure Request where
  root : Root
  preverbs : List String
  role : Role

def recode : B123.V → KrtFormation.Sound
  | .a => .a | .aa => .longA | .i => .i | .ii => .longI | .u => .u
  | .uu => .longU | .rv => .rv | .rrv => .longR | .lv => .lv
  | .e => .e | .ai => .ai | .o => .o | .au => .au

def entry (x : Request) : Input :=
  {key := x.root.key, preverbs := x.preverbs, gender := .m,
   sounds := (x.root.onset.map fun c => KrtFormation.Sound.c c.iast) ++ [recode (normalize x.root)]}

theorem long_final (x : Request) : ∃ ys, (entry x).sounds = ys ++ [.longA] := by
  unfold entry
  rw [prepared]
  exact ⟨_,rfl⟩

inductive Affix where | ka | na
  deriving DecidableEq

def citation : Affix → List B008.Phone
  | .ka => [.c (.stop .velar .voiceless),oral .a]
  | .na => [.c (.stop .retroflex .nasal),oral .a]

def log (a : Affix) := Markers.parse (.affix false false) (citation a)
def audible (a : Affix) := (Markers.spell (Markers.audible (log a))).toList
def deleted (a : Affix) := (Markers.spell (Markers.deleted (log a))).toList

theorem accounting (a : Affix) :
    Markers.source (log a) = citation a ∧ audible a = ['a'] ∧
    deleted a = if a = .ka then ['k'] else ['ṇ'] := by
  refine ⟨(Markers.accounting ..).1,?_⟩
  cases a <;> exact ⟨rfl,rfl⟩

def ask (x : Request) (a : Affix) : Query :=
  ⟨entry x,assemble (entry x) x.role (Markers.spell (citation a))⟩

def Protected (x : Request) :=
  x.root = .shyai ∨ (x.root = .so ∧ ∃ ps, x.preverbs = ps ++ ["ava"])

def Eligible (x : Request) : Affix → Prop
  | .ka => x.preverbs ≠ [] ∧ ¬Protected x
  | .na => x.preverbs = [] ∨ Protected x

def preferNa (x : Request) :=
  overridesKa (entry x) || (prefixedKa (entry x)).isEmpty

def chosen (x : Request) := if preferNa x then Affix.na else .ka

def grant (x : Request) := run kaAgainstNa (ask x (chosen x))

theorem protection (x : Request) : Overrides (entry x) ↔ Protected x := by
  rcases x with ⟨r,ps,t⟩
  cases r <;> simp [Overrides,entry,Root.key,withPrefix,Protected]

theorem noKa (x : Request) : (prefixedKa (entry x)).isEmpty = x.preverbs.isEmpty := by
  have h := (last_iff _ _).mpr (long_final x)
  simp only [prefixedKa,h,beq_self_eq_true,Bool.and_true,select]
  change (if !x.preverbs.isEmpty then [_] else []).isEmpty = _
  cases x.preverbs.isEmpty <;> rfl

theorem priority (x : Request) :
    preferNa x = true ↔ x.preverbs = [] ∨ Protected x := by
  simp [preferNa,noKa,overrides_iff,protection,or_comm]

theorem selected_iff (x : Request) (a : Affix) :
    a = chosen x ↔ Eligible x a := by
  cases a <;> unfold chosen <;> split
  all_goals
    rename_i h
    rw [priority] at h
    simp [Eligible,← not_or,h]

theorem parsedKa (x : Request) :
    Parses (ask x .ka) .agent "ka" ↔ x.role = .agent := by
  rw [← parses_iff]
  simp [ask,assemble,show Markers.spell (citation .ka) = "ka" from rfl]

theorem parsedNa (x : Request) :
    Parses (ask x .na) .agent "ṇa" ↔ x.role = .agent := by
  rw [← parses_iff]
  simp [ask,assemble,show Markers.spell (citation .na) = "ṇa" from rfl]

-- connects: Panini.Certified.LexicalChanges | Panini.Certified.KrtFormation | competition | The pre-affix ā supplies the common final required for the overlapping grants.
theorem competition (x : Request) :
    (run prefixedKa (ask x .ka) = true ↔ x.preverbs ≠ [] ∧ x.role = .agent) ∧
    (run broadNa (ask x .na) = true ↔ x.role = .agent) := by
  have e := (normalization x.root (normalize x.root)).mpr rfl
  have v : normalize x.root = .aa := by simpa [site] using e.2.2.2
  have h : ∃ ys, (entry x).sounds = ys ++ [.longA] := by
    unfold entry
    rw [v]
    exact ⟨_,rfl⟩
  have n : NaClass (entry x) := Or.inr (Or.inl h)
  rw [exactPrefixedKa.iff_spec,exactBroadNa.iff_spec,parsedKa,parsedNa]
  change ((x.preverbs ≠ [] ∧ (∃ ys, (entry x).sounds = ys ++ [.longA]) ∧ _) ↔ _) ∧
    (NaClass (entry x) ∧ _ ↔ _)
  simp [h,n]

theorem grant_iff (x : Request) : grant x = true ↔ x.role = .agent := by
  unfold grant
  change (kaAgainstNa (entry x)).contains (ask x (chosen x)).y = true ↔ _
  unfold kaAgainstNa
  change (if preferNa x then broadNa (entry x) else prefixedKa (entry x)).contains _ = true ↔ _
  by_cases p : preferNa x = true
  · rw [if_pos p,chosen,if_pos p]
    exact (competition x).2
  · rw [if_neg p,chosen,if_neg p]
    have k : x.preverbs ≠ [] := fun h => p ((priority x).mpr (.inl h))
    exact (competition x).1.trans (and_iff_right k)

structure Base where
  root : Root
  preverbs : List String
  affix : Affix

def carry (x : Request) (a : Affix) : Base := ⟨x.root,x.preverbs,a⟩

def Intro (x : Request) (v : B123.V) (m : Base) :=
  LexicalChanges.FinalA (site x.root v) ∧ x.role = .agent ∧
  m.root = x.root ∧ m.preverbs = x.preverbs ∧ Eligible x m.affix

def start (x : Request) : List (B123.V × Base) :=
  if grant x then [(normalize x.root,carry x (chosen x))] else []

theorem start_iff (x : Request) (v : B123.V) (m : Base) :
    (v,m) ∈ start x ↔ Intro x v m := by
  rcases m with ⟨r,ps,a⟩
  simp only [start,grant_iff,Intro,normalization,← selected_iff]
  split <;> rename_i h <;> simp [carry,h]

theorem start_progress (x : Request) : x.role = .agent ↔ ∃ v m, Intro x v m := by
  constructor
  · intro h
    exact ⟨_,carry x (chosen x),(normalization ..).mpr rfl,h,rfl,rfl,(selected_iff ..).mp rfl⟩
  · rintro ⟨_,_,_,h,_⟩
    exact h

def first : Pass Request B123.V Base :=
  ⟨fun x => x.role = .agent,Intro,start,start_iff,start_progress⟩

/- The choice reaches both stem operations ONLY through the parsed
suffix. The same a is exposed to 6.4.64 in both cases. -/

def designation (a : Affix) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := deleted a,out := [.ardhadhatuka]}

def marks (a : Affix) := (deleted a).map fun c => if c = 'ṇ' then 'R' else c

def edge (m : Base) (b : Text) : StemChanges.Edge :=
  ⟨m.root.front,'A',
    {tag := .other,sounds := audible m.affix,marks := marks m.affix,
     secondary := Absolutives.assigns (designation m.affix) .ardhadhatuka},b⟩

def aug (m : Base) (b : Text) : VrddhiBases.Verb :=
  {key := m.root.key,stem := m.root.front,final := 'A',preverbs := m.preverbs,
   affix := ⟨.krt,marks m.affix,String.mk (marks m.affix ++ audible m.affix)⟩,out := b}

def Changed (m : Base) (b : Text) :=
  StemChanges.ALopa (edge m b) ∨ VrddhiBases.LongA (aug m b)

def edit (m : Base) :=
  if StemChanges.aLopa (edge m m.root.front) then m.root.front
  else m.root.front ++ ['A','y']

theorem classified (a : Affix) : Absolutives.RemainderSpec (designation a) := by
  apply (Absolutives.exactRemainder.iff_spec _).mp
  cases a <;> rfl

-- connects: Panini.Certified.StemChanges | Panini.Certified.VrddhiBases | edits | Identical exposed a with distinct lost markers supports exactly one of ā deletion and base-final yuk.
theorem edits (m : Base) (b : Text) :
    (StemChanges.ALopa (edge m b) ↔ m.affix = .ka ∧ b = m.root.front) ∧
    (VrddhiBases.LongA (aug m b) ↔ m.affix = .na ∧ b = m.root.front ++ ['A','y']) := by
  rw [← StemChanges.exactALopa.iff_spec,← VrddhiBases.exactLongA.iff_spec]
  rcases m with ⟨r,ps,a⟩
  cases a
  · change ([r.front ++ []].contains b = true ↔ Affix.ka = .ka ∧ b = r.front) ∧
      (false = true ↔ Affix.ka = .na ∧ _)
    simp
  · change (false = true ↔ Affix.na = .ka ∧ _) ∧
      ([(r.front ++ ['A']) ++ ['y']].contains b = true ↔ Affix.na = .na ∧
        b = r.front ++ ['A','y'])
    simp

theorem edit_iff (m : Base) (b : Text) : Changed m b ↔ b = edit m := by
  have h : StemChanges.aLopa (edge m m.root.front) = true ↔ m.affix = .ka := by
    rw [StemChanges.exactALopa.iff_spec,(edits ..).1]
    simp
  rw [Changed,(edits ..).1,(edits ..).2,edit]
  simp only [h]
  cases m.affix <;> simp

abbrev OutputStem := List String × Text

def Results (m : Base) (b : Text) (o : OutputStem) :=
  Absolutives.RemainderSpec (designation m.affix) ∧ Changed m b ∧
  o = (m.preverbs,b ++ audible m.affix)

def finish (m : Base) : List (Text × OutputStem) :=
  [(edit m,(m.preverbs,edit m ++ audible m.affix))]

theorem finish_iff (m : Base) (b : Text) (o : OutputStem) :
    (b,o) ∈ finish m ↔ Results m b o := by
  simp only [finish,List.mem_singleton,Prod.mk.injEq,Results,classified,true_and,edit_iff]
  exact and_congr_right fun h => by rw [h]

theorem finish_progress (m : Base) :
    Absolutives.RemainderSpec (designation m.affix) ↔ ∃ b o, Results m b o := by
  constructor
  · intro h
    exact ⟨edit m,_,h,(edit_iff ..).mpr rfl,rfl⟩
  · rintro ⟨_,_,h,_⟩
    exact h

def second : Pass Base Text OutputStem :=
  ⟨fun m => Absolutives.RemainderSpec (designation m.affix),
   Results,finish,finish_iff,finish_progress⟩

theorem feeds : first.Feeds second := fun _ _ m _ => classified m.affix

def grammar := first.chain second feeds

/-- Independent evidence supplies a normalized vowel, an eligible
agent suffix and an edited base satisfying one of the two local relations. -/
def Stem (x : Request) (o : OutputStem) :=
  ∃ v a b, LexicalChanges.FinalA (site x.root v) ∧ x.role = .agent ∧
    Eligible x a ∧ Results (carry x a) b o

-- connects: Panini.Certified.KrtFormation | Panini.Certified.StemChanges | sound_complete | The winner of the prefixed ka contest determines the marker and the vowel-loss environment.
-- connects: Panini.Certified.KrtFormation | Panini.Certified.VrddhiBases | sound_complete | The protected ṇa survives preverb competition and exposes the same a with a different yuk licence.
theorem sound_complete (x : Request) (o : OutputStem) :
    o ∈ grammar.outputs x ↔ Stem x o := by
  rw [grammar.realizes]
  change (∃ t : B123.V × Base × Text, Intro x t.1 t.2.1 ∧ Results t.2.1 t.2.2 o) ↔ _
  constructor
  · rintro ⟨⟨v,⟨r,ps,a⟩,b⟩,⟨hv,h,hr,hp,ha⟩,hb⟩
    change r = x.root at hr
    change ps = x.preverbs at hp
    subst r ps
    exact ⟨v,a,b,hv,h,ha,hb⟩
  · rintro ⟨v,a,b,hv,h,ha,hb⟩
    exact ⟨⟨v,carry x a,b⟩,⟨hv,h,rfl,rfl,ha⟩,hb⟩

theorem progress (x : Request) : x.role = .agent ↔ ∃ o, o ∈ grammar.outputs x := by
  simp only [grammar.realizes]
  exact (grammar.progress x).trans exists_comm

theorem bound (x : Request) : (grammar.outputs x).length ≤ 1 := by
  rw [grammar,Pass.outputs_chain]
  change (((start x).map Prod.snd).flatMap fun m => (finish m).map Prod.snd).length ≤ 1
  unfold start
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

def agent (r : Root) (ps : List String) : Request := ⟨r,ps,.agent⟩

theorem examples :
    grammar.outputs (agent .glai ["su"]) = [(["su"],"gla".toList)] ∧
    grammar.outputs (agent .mlai ["su"]) = [(["su"],"mla".toList)] ∧
    grammar.outputs (agent .shyai ["ava"]) = [(["ava"],"SyAya".toList)] ∧
    grammar.outputs (agent .shyai ["prati"]) = [(["prati"],"SyAya".toList)] ∧
    grammar.outputs (agent .so ["ava"]) = [(["ava"],"sAya".toList)] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    ¬Stem (agent .glai ["su"]) (["su"],"glAya".toList) ∧
    ¬Stem (agent .so ["ava"]) (["ava"],"sa".toList) ∧
    grammar.outputs ⟨.shyai,["ava"],.object⟩ = [] ∧
    chosen (agent .so ["su","ava"]) = .na ∧
    chosen (agent .so ["ava","su"]) = .ka := by
  refine ⟨?_,?_,rfl,rfl,rfl⟩
  · rw [← sound_complete,examples.1]
    decide
  · rw [← sound_complete,examples.2.2.2.2]
    decide

end Panini.Whole.AgentKrt
