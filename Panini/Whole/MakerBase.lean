import Panini.Whole.BetterBase
import Panini.Certified.RootFormation
import Panini.Certified.Technical
import Panini.Certified.VerbAlternation
import Panini.Certified.ActiveChoice
import Panini.Derivation.Markers
import Panini.Derivation.SecondaryRoots

/-!
# Taking an object and causing an independent actor to take it

Ordinary unprefixed kartari laṭ, third singular, a single synthetic ṇic.
The input supplies the nominal analysis or an instigation of transitive
grah in its taking sense. A nominal is the object of taking, with the
particular skin and colour readings supplied by the lexical key. We
restrict the nominal branch to those five readings. In particular tvaca
is the a-final entry. We exclude the analytic option, nested causation,
accents, competing voice grounds, withdrawals and external sandhi.
Result facts are analysed for the outer event. No sentence parsing or
claim about frequency of the agent-benefiting readings is made.

SecondaryRoots.nominal handles six different nouns in the first series.
Here the two i-final keys must pass through a short a. We reuse the
ordinary iṣṭhan boundary operation from BetterBase, on the analogy for
nominals before ṇi in the commentary. No actual comparative is formed.
The lost vowel remains visible for 7.2.116, a vṛddhi prescription,
distinct from a dīrgha prescription under 1.1.58. In contrast a verbal
grah has no nominal loss to shield the short a. SLP1 inside the base,
IAST at the interface.

Kāśikā and Nyāsa on the three taking objects, the two further lexical
readings (especially tvaca), and the independent actor of the causative
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.21.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.25.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.26.htm
The ṇi analogy, retained view of a deleted vowel and short-a test
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.155.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.57.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
Verbal indication versus a spoken cue, and Lanman's entry for grah
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.74.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.77.htm
* https://www.sanskrit-lexicon.uni-koeln.de/scans/LANScan/LANScanpdf/lan_184.pdf
-/

namespace Panini.Whole.MakerBase
open Batch Certified Derivation
open B012 (Pada)
open RootFormation (Scene)

structure Prompt where
  actors : List Nat
  depends : List (Nat × Nat)
  urges : List (Nat × Nat)

inductive Source where
  | nominal (x : Scene)
  | grah (x : Prompt)

structure Input where
  source : Source
  actor : Nat
  token : Nat
  facts : List (Nat × ActiveChoice.Fact) := []

inductive Key where
  | hali | kali | krta | tvaca | varna | grah
  deriving DecidableEq

/-- A nominal witness identifies an actual taking object. An instigator
needs a different prompted person with no execution dependency. -/
def Evidence (x : Input) (k : Key) : Prop :=
  match x.source with
  | .nominal s =>
    s.role = .object ∧ s.action = .take ∧
      ((s.word = "hali" ∧ k = .hali) ∨ (s.word = "kali" ∧ k = .kali) ∨
       (s.word = "kṛta" ∧ k = .krta) ∨ (s.word = "tvaca" ∧ k = .tvaca) ∨
       (s.word = "varṇa" ∧ k = .varna))
  | .grah a => k = .grah ∧ ∃ p, (x.actor,p) ∈ a.urges ∧
      p ∈ a.actors ∧ p ≠ x.actor ∧ ∀ y, (p,y) ∉ a.depends

def Valid (x : Input) := ∃ k, Evidence x k

open RootFormation in
def taking (w : String) :=
  run makeNic ⟨{word := w, action := .take},.add (prepare w) .nic⟩ ||
  run inOwnSense ⟨⟨w,.noun .takeSkin⟩,.add w .nic⟩ ||
  run inOwnSense ⟨⟨w,.noun .takeColor⟩,.add w .nic⟩

open RootFormation in
theorem taking_iff (w : String) :
    taking w = true ↔ w = "hali" ∨ w = "kali" ∨ w = "kṛta" ∨
      w = "tvaca" ∨ w = "varṇa" := by
  simp only [taking,Bool.or_eq_true,exactMake.iff_spec,exactClassTen.iff_spec,
    nicSpec,curadiSpec,OptionOf,prepared]
  by_cases e : w = "satya"
  · subst w
    simp +decide [NicSource,NominalTask]
  · simp [NicSource,NominalTask,e,or_assoc]

def cause (a : Prompt) (id : Nat) : RootFormation.Causing :=
  ⟨"grah",.root,a.actors.filter (· != id),a.depends,a.urges,some id⟩

def eligible (x : Input) :=
  match x.source with
  | .nominal s => s.role == RootFormation.Relation.object && s.action == RootFormation.Act.take && taking s.word
  | .grah a => RootFormation.run RootFormation.cause
      ⟨cause a x.actor,.add "grah" .nic⟩

theorem selection (x : Input) : eligible x = true ↔ Valid x := by
  cases h : x.source with
  | nominal s =>
    simp [eligible,h,Valid,Evidence,taking_iff,exists_or,and_assoc]
  | grah a =>
    simp [eligible,h,Valid,Evidence,RootFormation.exactCause.iff_spec,
      RootFormation.causeSpec,cause,and_assoc]
    constructor
    · rintro ⟨_,p,m,rfl,u⟩
      exact ⟨p,m,u⟩
    · rintro ⟨p,m,u⟩
      exact ⟨x.actor,p,m,rfl,u⟩

structure Host where
  nominal : Bool
  sounds : List Char
  deriving DecidableEq

def encode (w : String) := w.toList.map fun c =>
  if c = 'ṛ' then 'f' else if c = 'ṇ' then 'R' else c

def attach : Source → Host
  | .nominal s => ⟨true,encode (RootFormation.prepare s.word)⟩
  | .grah _ => ⟨false,"grah".toList⟩

/-- The specification records the material immediately before ṇi,
following the lexical change of hali and kali but before ṭi deletion. -/
def initial : Key → Host
  | .hali => ⟨true,"hala".toList⟩
  | .kali => ⟨true,"kala".toList⟩
  | .krta => ⟨true,"kfta".toList⟩
  | .tvaca => ⟨true,"tvaca".toList⟩
  | .varna => ⟨true,"varRa".toList⟩
  | .grah => ⟨false,"grah".toList⟩

theorem attached (x : Input) (k : Key) (h : Evidence x k) :
    attach x.source = initial k := by
  cases e : x.source with
  | nominal s =>
    simp only [Evidence,e] at h
    rcases h.2.2 with ⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩|⟨u,rfl⟩ <;>
      rw [attach,u] <;> rfl
  | grah a =>
    simp only [Evidence,e] at h
    rw [h.1]
    rfl

def core : Key → List Char
  | .hali => "hal".toList | .kali => "kal".toList | .krta => "kft".toList
  | .tvaca => "tvac".toList | .varna => "varR".toList | .grah => "grah".toList

def removed (k : Key) : List Char := if k = .grah then [] else ['a']

def bases (h : Host) : List (List Char) :=
  if h.nominal then BetterBase.regular .highest h.sounds else [h.sounds]

theorem split (k : Key) :
    (initial k).sounds = core k ++ removed k := by cases k <;> rfl

-- connects: Panini.Certified.RootFormation | Panini.Whole.BetterBase | loss | The prepared nominal, including the two new a endings, undergoes the ordinary iṣṭhan operation by analogy before ṇi.
theorem loss (x : Input) (k : Key) (h : Evidence x k) :
    bases (attach x.source) = [core k] := by
  rw [attached x k h]
  by_cases e : k = .grah
  · subst k
    rfl
  have nom : (initial k).nominal = true := by cases k <;> first | rfl | contradiction
  have two : ¬ BetterBase.Mono (initial k).sounds := by
    cases k <;> first | contradiction | simp [BetterBase.Mono,initial,StemEndings.ac,StemEndings.vowels,StemEndings.w]
  have witness : StemEndings.RemovedTi (initial k).sounds (core k) :=
    ⟨'a',[],by rw [split,removed,if_neg e],by decide,by simp⟩
  rw [bases,if_pos nom]
  have mem := (BetterBase.regular_iff .highest (initial k).sounds (core k)).mpr
    (.inr ⟨two,witness⟩)
  have len := BetterBase.regular_bound .highest (initial k).sounds
  generalize BetterBase.regular .highest (initial k).sounds = xs at *
  match xs with
  | [] => contradiction
  | [y] => rw [List.mem_singleton] at mem; rw [mem]
  | _ :: _ :: _ => simp at len

/-! Use the log of the selected affix both for the effective ṇ marker
and for the audible suffix. -/

def log := Markers.parse (.affix false false)
  [.c (.stop .retroflex .nasal),B008.oral .i,.c (.stop .palatal .voiceless)]

def ni : VerbAlternation.Suffix :=
  {cls := .other, text := (Markers.spell (Markers.audible log)).toList,
   marks := if (Markers.deleted log).contains (.c (.stop .retroflex .nasal)) then [.nn] else []}

theorem marker : ni.text = ['i'] ∧ VerbAlternation.Marked ni :=
  ⟨rfl,.inr (by decide)⟩

/-- The operand is two positions to the left of the cut. The actual
number of lost segments sets the following suffix's position. -/
def edit (n : Nat) (gone : List Char) : Technical.Earlier :=
  ⟨⟨n,gone,[],some ⟨.ordinary,n + gone.length,ni.text⟩⟩,n - 2,[.other],gone⟩

def view (n : Nat) (gone : List Char) :=
  if Technical.priorRun (edit n gone) then gone else []

theorem retained (n : Nat) (h : 2 ≤ n) : view n ['a'] = ['a'] := by
  have ok := (Technical.exactEarlier.iff_spec (edit n ['a'])).mpr
    ⟨⟨⟨'a',rfl,rfl⟩,⟨_,rfl,Nat.lt_succ_self n⟩,by change n - 2 < n; omega⟩,
      by simp [Technical.ExceptionCase,edit],rfl⟩
  exact if_pos ok

def trial (left : List Char) (v c : Char) (seen : List Char) : VerbAlternation.Site :=
  ⟨left,v,c :: seen,ni,left ++ ['A',c] ++ seen,false,false⟩

def grade (s gone : List Char) : List Char :=
  match s.reverse with
  | c :: v :: l =>
    if VerbAlternation.penultRun (trial l.reverse v c (view s.length gone)) then
      l.reverse ++ ['A',c] else s
  | _ => s

open VerbAlternation in
-- connects: Panini.Certified.Technical | Panini.Certified.VerbAlternation | shield | The preceding vṛddhi target sees the lost vowel, so even an overt short a with only one surviving follower fails the upadhā test.
theorem shield (l : List Char) (v c : Char) :
    grade (l ++ [v,c]) ['a'] = l ++ [v,c] ∧
    grade (l ++ ['a',c]) [] = l ++ ['A',c] := by
  have no : ¬penultRun (trial l v c ['a']) = true := by
    rw [exactPenult.iff_spec]
    simp [Penult,trial]
  have yes : penultRun (trial l 'a' c []) = true :=
    (exactPenult.iff_spec _).mpr ⟨marker.2,rfl,c,rfl,by simp [trial]⟩
  have empty (n : Nat) : view n [] = [] := by simp [view]
  simp only [grade,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,List.reverse_reverse,empty,List.length_append,
    List.length_cons,List.length_nil,retained (l.length + 2) (by omega),if_neg no,if_pos yes]
  constructor <;> trivial

def strong : Key → List Char
  | .grah => "grAh".toList
  | k => core k

def changeBase (h : Host) (s : List Char) :=
  grade s (h.sounds.drop s.length)

theorem graded (k : Key) : changeBase (initial k) (core k) = strong k := by
  rw [changeBase,split,List.drop_left]
  cases k
  · exact (shield ['h'] 'a' 'l').1
  · exact (shield ['k'] 'a' 'l').1
  · exact (shield ['k'] 'f' 't').1
  · exact (shield ['t','v'] 'a' 'c').1
  · exact (shield ['v','a'] 'r' 'R').1
  · exact (shield ['g','r'] 'a' 'h').2

/-! The actor in a grah request is the instigator above. Only a cue
for the very same benefit, actor and occurrence can open both endings. -/

def Benefit (x : Input) :=
  ∃ a, (x.token,ActiveChoice.Fact.principal a x.actor) ∈ x.facts

def Indicated (x : Input) :=
  ∃ a, (x.token,ActiveChoice.Fact.principal a x.actor) ∈ x.facts ∧
       (x.token,ActiveChoice.Fact.cue a x.actor) ∈ x.facts

theorem implies {x : Input} (h : Indicated x) : Benefit x := by
  obtain ⟨a,p,_⟩ := h
  exact ⟨a,p⟩

def query (x : Input) : ActiveChoice.Query :=
  {stem := .nic .other,actor := x.actor,event := x.token,facts := x.facts}

open ActiveChoice in
def endings (x : Input) : List Pada :=
  if both explicitWord (query x) then [.parasmai,.atmane]
  else if benefitMiddle hasNic (query x) then [.atmane] else [.parasmai]

def Permitted (x : Input) : Pada → Prop
  | .parasmai => ¬Benefit x ∨ Indicated x
  | .atmane => Benefit x

open ActiveChoice in
theorem endings_iff (x : Input) (p : Pada) :
    p ∈ endings x ↔ Permitted x p := by
  have nic : NicBase (query x) := ⟨.other,rfl⟩
  have slot : Middle (query x) := ⟨rfl,.inl ⟨9,rfl,by decide⟩⟩
  have bothWays : both explicitWord (query x) = true ↔ Indicated x := by
    rw [exactWord.iff_spec,Explicit]
    simp only [nic,slot,or_true,true_or,true_and,and_true]
    rfl
  have middleOnly : benefitMiddle hasNic (query x) = true ↔ Benefit x ∧ ¬Indicated x := by
    rw [exactNic.iff_spec,ForActor,and_iff_right nic,and_iff_left slot]
    rfl
  by_cases c : Indicated x
  · cases p <;> simp [endings,bothWays,c,Permitted,implies c]
  · by_cases b : Benefit x <;> cases p <;>
      simp [endings,bothWays,middleOnly,c,Permitted,b]

structure Trace where
  prior : Host
  afterLoss : List Char
  root : List Char
  series : Pada
  deriving DecidableEq

def finish (h : Host) (s : List Char) (p : Pada) : List (Trace × String) :=
  let root := changeBase h s ++ ni.text
  (SecondaryRoots.lat root p).map fun w => (⟨h,s,root,p⟩,w)

def run (x : Input) : List (Trace × String) :=
  if eligible x then
    let h := attach x.source
    (bases h).flatMap fun s => (endings x).flatMap (finish h s)
  else []

def history (k : Key) (p : Pada) : Trace :=
  ⟨initial k,core k,strong k ++ ['i'],p⟩

def front : Key → String
  | .hali => "hal" | .kali => "kal" | .krta => "kṛt"
  | .tvaca => "tvac" | .varna => "varṇ" | .grah => "grāh"

def surface (k : Key) (p : Pada) : String :=
  front k ++ "aya" ++ (if p = .atmane then "te" else "ti")

def Derives (x : Input) (t : Trace) (w : String) :=
  ∃ k p, Evidence x k ∧ Permitted x p ∧ t = history k p ∧ w = surface k p

-- connects: Panini.Certified.VerbAlternation | Panini.Derivation.SecondaryRoots | realization | The effective host, with its grade settled using deletion history, takes audible i and grades it before śap.
theorem realization (k : Key) (p : Pada) :
    finish (initial k) (core k) p = [(history k p,surface k p)] := by
  have signs : SecondaryRoots.signs (strong k ++ ['i']) = [.shap] := by cases k <;> rfl
  have word : SecondaryRoots.lat (strong k ++ ['i']) p = [surface k p] := by
    rw [SecondaryRoots.lat,signs,List.flatMap_cons,List.flatMap_nil,List.append_nil,if_pos rfl]
    have h := (SecondaryRoots.contacts_eq (strong k) (SecondaryRoots.presentEnding p).toList).1
    have eq : SecondaryRoots.iast (strong k) ++ "aya" ++ SecondaryRoots.presentEnding p =
        surface k p := by cases k <;> cases p <;> rfl
    rw [← eq]
    exact h
  simp only [finish,graded,marker.1,word,history,List.map_cons,List.map_nil]

-- connects: Panini.Whole.BetterBase | Panini.Certified.ActiveChoice | all_endings | Ṭi deletion has one successor, with every licensed result indication realized on that same base.
theorem all_endings (x : Input) (k : Key) (h : Evidence x k) :
    run x = (endings x).map fun p => (history k p,surface k p) := by
  have ok := (selection x).mpr ⟨k,h⟩
  simp only [run,if_pos ok,loss x k h,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [attached x k h]
  generalize endings x = ps
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.flatMap_cons,realization,ih]; rfl

-- connects: Panini.Certified.RootFormation | Panini.Certified.Technical | exact | Only the nominal applications leave a vowel for the earlier-sound rule. The same evidence constrains every recorded step and the whole finite word.
theorem exact (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Derives x t w := by
  constructor
  · intro m
    have ok : eligible x = true := by
      by_cases n : eligible x = true
      · exact n
      · simp [run,n] at m
    obtain ⟨k,h⟩ := (selection x).mp ok
    rw [all_endings x k h] at m
    obtain ⟨p,mem,e⟩ := List.mem_map.mp m
    exact ⟨k,p,h,(endings_iff x p).mp mem,(Prod.mk.inj e).1.symm,(Prod.mk.inj e).2.symm⟩
  · rintro ⟨k,p,h,m,rfl,rfl⟩
    rw [all_endings x k h]
    exact List.mem_map.mpr ⟨p,(endings_iff x p).mpr m,rfl⟩

theorem progress (x : Input) (k : Key) (h : Evidence x k) :
    ∃ p, (history k p,surface k p) ∈ run x := by
  by_cases b : Benefit x
  · exact ⟨.atmane,(exact ..).mpr ⟨k,.atmane,h,b,rfl,rfl⟩⟩
  · exact ⟨.parasmai,(exact ..).mpr ⟨k,.parasmai,h,.inl b,rfl,rfl⟩⟩

def grammar : Pass Input Trace String where
  accepts := Valid
  allows := Derives
  run := run
  checked := exact
  progress x := by
    constructor
    · rintro ⟨k,h⟩
      obtain ⟨p,m⟩ := progress x k h
      exact ⟨_,_,(exact ..).mp m⟩
    · rintro ⟨_,_,k,_,h,_⟩
      exact ⟨k,h⟩

theorem surface_iff (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ ∃ k p, Evidence x k ∧ Permitted x p ∧ w = surface k p := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨_,k,p,h,u,_,e⟩
    exact ⟨k,p,h,u,e⟩
  · rintro ⟨k,p,h,u,e⟩
    exact ⟨history k p,k,p,h,u,rfl,e⟩

theorem both_iff (x : Input) (k : Key) (h : Evidence x k) :
    (history k .parasmai,surface k .parasmai) ∈ run x ∧
    (history k .atmane,surface k .atmane) ∈ run x ↔ Indicated x := by
  have eq (p : Pada) :
      (history k p,surface k p) ∈ run x ↔ Permitted x p := by
    rw [all_endings x k h,← endings_iff]
    constructor
    · intro m
      obtain ⟨q,u,e⟩ := List.mem_map.mp m
      have a : q = p := congrArg Trace.series (Prod.mk.inj e).1
      exact a ▸ u
    · intro m
      exact List.mem_map.mpr ⟨p,m,rfl⟩
  rw [eq,eq,Permitted,Permitted]
  exact ⟨fun ⟨a,b⟩ => a.resolve_left (fun n => n b),fun c => ⟨.inr c,implies c⟩⟩

/-- All unbounded scans recurse on finite lists. The base calculation
has one nominal comparison at most and the two voice branches are final. -/
theorem bound (x : Input) : (run x).length ≤ 2 := by
  by_cases h : eligible x = true
  · obtain ⟨k,e⟩ := (selection x).mp h
    rw [all_endings x k e,List.length_map]
    unfold endings
    split
    · decide
    · split <;> decide
  · simp [run,h]

def take (w : String) : Input :=
  ⟨.nominal {word := w,action := .take},2,7,[]⟩

def prompt : Input :=
  ⟨.grah ⟨[1],[],[(2,1)]⟩,2,7,[]⟩

def principal := {prompt with facts := [(7,.principal 8 2)]}

theorem words :
    grammar.outputs (take "hali") = ["halayati"] ∧
    grammar.outputs (take "kali") = ["kalayati"] ∧
    grammar.outputs (take "kṛta") = ["kṛtayati"] ∧
    grammar.outputs (take "tvaca") = ["tvacayati"] ∧
    grammar.outputs (take "varṇa") = ["varṇayati"] ∧
    grammar.outputs prompt = ["grāhayati"] ∧
    grammar.outputs principal = ["grāhayate"] ∧
    grammar.outputs {principal with facts := (7,.cue 8 2) :: principal.facts} =
      ["grāhayati","grāhayate"] := by decide +kernel

theorem controls :
    grammar.outputs (take "tvac") = [] ∧
    grammar.outputs (take "hala") = [] ∧
    grammar.outputs {prompt with source := .nominal {word := "kali",action := .make}} = [] ∧
    grammar.outputs {prompt with source := .grah ⟨[1],[(1,4)],[(2,1)]⟩} = [] ∧
    grammar.outputs {prompt with source := .grah ⟨[2],[],[(2,2)]⟩} = [] ∧
    "kālayati" ∉ grammar.outputs (take "kali") ∧
    "tvācayati" ∉ grammar.outputs (take "tvaca") ∧
    "grahayati" ∉ grammar.outputs prompt ∧
    grammar.outputs {principal with facts := (7,.cue 9 2) :: principal.facts} =
      ["grāhayate"] := by decide +kernel

end Panini.Whole.MakerBase
