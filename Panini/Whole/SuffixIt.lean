import Panini.Whole.BhujSuffix
import Panini.Whole.Pass
import Panini.Certified.AugmentBans
import Panini.Certified.AugmentChoices
import Panini.Certified.Consonants

/-!
# When does the dental of niṣṭhā actually touch ṣ?

The input identifies a direct, unaugmented kṛt, a lexical entry and the
reading of its event. We cover ruṣ, the two ghuṣ entries (bhvādi outside
declaration and curādi in declaration without intervening ṇi), and the
two hṛṣ entries. The preverbs are analysed, in spoken order. Their own
sandhi is outside the output, which is the uninflected root plus suffix
in IAST. We assume the ordinary kit stem and no further lexical exception,
notably no extension of 7.2.29 to astonishment or impact. Syntactic
licensing and the choice of kta versus ktavatu are prior to this pass.

The test for 7.2.15 generates its own pair of candidate boundaries in an
independent ktvā environment. Only that suffix's live t can support
7.2.48 here. Only hṛṣu has the short u marker of 7.2.56. These tests
concern the unconditioned lexical property, so they have no governor.
They do not purport to generate a prefixed gerund. The 7.2.28–29
options take priority over a previous ban and also over the positive
general proposal. We retain the full tavat tail through the contact.

Kāśikā 1.1.26 on both markers and the two identities
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.26.htm
Kāśikā 7.2.28, especially the explicit precedence over 7.2.15 and 23
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/02/
Kāśikā and Nyāsa on the two ghuṣ readings and the two hṛṣ entries
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.23.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.29.htm
On the independent witness, the default and the dental contact
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.15.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.48.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.56.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.41.htm
-/

namespace Panini.Whole.SuffixIt
open Certified Batch Derivation
open B008 (Phone oral)

abbrev Text := List Char

inductive Entry where
  | rus | ghusBhu | ghusCur | hrsAlika | hrsTusti
  deriving DecidableEq

inductive Ending where
  | kta | ktavatu | ktva | namul
  deriving DecidableEq

inductive Topic where
  | ordinary | head | body
  deriving DecidableEq

structure Input where
  root : Entry
  ending : Ending := .kta
  topic : Topic := .ordinary
  preverbs : List String := []

def key : Entry → AugmentBans.Base
  | .rus => .lex "ruṣ"
  | .ghusBhu => .lex "ghuṣ.bhū"
  | .ghusCur => .lex "ghuṣ.cur"
  | .hrsAlika => .lex "hṛṣu.alīka"
  | .hrsTusti => .lex "hṛṣ.tuṣṭi"

def lead : Entry → Text
  | .rus => ['r','u']
  | .ghusBhu | .ghusCur => ['g','h','u']
  | .hrsAlika | .hrsTusti => ['h','ṛ']

def host (r : Entry) := lead r ++ ['ṣ']

def slp : Entry → String
  | .rus => "ruz"
  | .ghusBhu | .ghusCur => "Guz"
  | .hrsAlika | .hrsTusti => "hfz"

def cited : Ending → List Phone
  | .kta => [Bhuj.ka,Eti.t,oral .a]
  | .ktavatu => [Bhuj.ka,Eti.t,oral .a,.c .v,oral .a,Eti.t,Bhuj.nasalU]
  | .ktva => Bhuj.teaching .ktva
  | .namul => Bhuj.teaching .namul

def log (e : Ending) := Markers.parse (.affix false false) (cited e)
def heard (e : Ending) := (Markers.spell (Markers.audible (log e))).toList
def designation (e : Ending) : Absolutives.Designation :=
  {basis := .dhatoh, personal := none, markers := (log e).filterMap Bhuj.key,
   out := [.ardhadhatuka]}

def label : Ending → Labels.Affix
  | .kta => .kta
  | .ktavatu => .ktavatu
  | _ => .other

def Participial (e : Ending) : Prop := e = .kta ∨ e = .ktavatu

def recognizes (e : Ending) := PronounScope.tagged .nistha (label e)

theorem recognizes_iff (e : Ending) : recognizes e = true ↔ Participial e := by
  rw [recognizes,PronounScope.exactNistha.iff_spec]
  cases e <;> simp [Participial,label,PronounScope.nisthaPair]

/-- The residual sequence is read after *all* marker deletions. Only
ā needs recoding on the SLP1 side of this suffix inventory. -/
def letters (e : Ending) := (heard e).map fun c => if c = 'ā' then 'A' else c

def extend (i : Bool) (s : Text) := if i then 'i' :: s else s

def query (r : Entry) (e : Ending) (i : Bool) : AugmentChoices.Query :=
  {root := slp r, onset := (letters e).head?.getD '?', tail := (letters e).drop 1,
   affix := match e with
     | .kta => .kta | .ktavatu => .ktavatu | .ktva => .ktva | .namul => .other,
   markers := if r = .hrsAlika then ['u'] else [],
   category := if Absolutives.assigns (designation e) .ardhadhatuka then .ardha else .other,
   out := extend i (letters e)}

def suffixTail (e : Ending) : Text := if e = .ktavatu then "avat".toList else ['a']

theorem parsed (e : Ending) :
    Markers.source (log e) = cited e ∧
    Absolutives.RemainderSpec (designation e) ∧
    heard e = (match e with
      | .kta => "ta".toList | .ktavatu => "tavat".toList
      | .ktva => "tvā".toList | .namul => "am".toList) := by
  refine ⟨(Markers.accounting _ _).1,(Absolutives.exactRemainder.iff_spec _).mp ?_,?_⟩
  all_goals cases e <;> rfl

-- connects: Panini.Certified.Absolutives | Panini.Certified.AugmentChoices | general_iff | The audible t of both participles and ktvā supports the general iṭ proposal, while the removed initial of ṇamul leaves a.
theorem general_iff (r : Entry) (e : Ending) :
    AugmentChoices.defaultRun (query r e true) = true ↔ e ≠ .namul := by
  have d := (Absolutives.exactRemainder.iff_spec _).mpr (parsed e).2.1
  rw [AugmentChoices.exactDefault.iff_spec]
  simp only [AugmentChoices.DefaultIt,AugmentChoices.Site,AugmentChoices.Short,query,d,
    if_true, true_and]
  cases e <;> unfold AugmentChoices.Val <;> decide

/-! The two variants must arise in a single independent context. -/
def variableRoot (r : Entry) := r = .rus ∨ r = .hrsAlika

def gerund (r : Entry) (i : Bool) :=
  AugmentChoices.dentalRun (query r .ktva i) ||
    AugmentChoices.uditRun (query r .ktva i)

open AugmentChoices in
theorem gerund_iff (r : Entry) (i : Bool) :
    gerund r i = true ↔ variableRoot r := by
  rw [gerund,Bool.or_eq_true,exactDental.iff_spec,exactUdit.iff_spec]
  have site : Site (query r .ktva i) := by
    change Site (query r .ktva true)
    exact ((exactDefault.iff_spec _).mp ((general_iff r .ktva).mpr (by decide))).1
  have spell : Bare (query r .ktva i) ∨ Short (query r .ktva i) := by
    cases i
    · exact .inl rfl
    · exact .inr rfl
  simp only [Dental,Udit,site,spell,true_and,and_true]
  cases r <;> simp [query,slp,variableRoot,show letters .ktva = ['t','v','A'] from rfl]

def witness (r : Entry) : AugmentBans.Trace :=
  {source := key r, governor := none, host := String.mk (host r),
   suffix := Bhuj.suffixText .ktva,
   proposals := ([false,true].filter (gerund r)).map fun i =>
      host r ++ extend i (Bhuj.suffixText .ktva).toList}

def features (x : Input) : List AugmentBans.Feature :=
  (if x.root = .ghusCur then [.declaration] else []) ++
  match x.topic with
  | .head => [.headHair] | .body => [.bodyHair] | .ordinary => []

def name : Ending → String
  | .kta => "kta" | .ktavatu => "ktavatu" | .ktva => "ktvā" | .namul => "ṇamul"

def boundary (x : Input) : AugmentBans.Input :=
  {root := key x.root, host := String.mk (host x.root), affix := .krt (name x.ending),
   suffix := String.mk (heard x.ending), kit := (designation x.ending).markers.contains 'k',
   preverbs := x.preverbs, features := features x, traces := [witness x.root]}

open AugmentBans in
theorem independent (x : Input) :
    Varies (boundary x) (witness x.root) ↔ variableRoot x.root := by
  simp [Varies,boundary,witness,gerund_iff,extend]

theorem inScope {x : Input} (h : Participial x.ending) :
    AugmentBans.Nistha (boundary x) := by
  rcases h with h | h <;> simp [AugmentBans.Nistha,boundary,h,name]

open AugmentBans in
theorem intact (x : Input) (i : Bool) :
    Bare (trial (boundary x) i) ∨ Added (trial (boundary x) i) := by
  cases i
  · exact .inl ((bare_iff _).mp rfl)
  · exact .inr ((added_iff _).mp rfl)

def PriorBan (r : Entry) := variableRoot r ∨ r = .ghusBhu

open AugmentBans in
def earlier (x : Input) :=
  run variableIt (trial (boundary x)) || run nonDeclaration (trial (boundary x))

open AugmentBans in
-- connects: Panini.Certified.AugmentChoices | Panini.Certified.AugmentBans | earlier_iff | Generate both ktvā exponents on a common lexical entry for 7.2.15 and distinguish the independent nondeclaration ban.
theorem earlier_iff (x : Input) (h : Participial x.ending) :
    earlier x = true ↔ PriorBan x.root := by
  have bare : Bare (trial (boundary x)) := (bare_iff _).mp rfl
  rw [earlier,Bool.or_eq_true,exactVariableIt.iff_spec,exactNonDeclaration.iff_spec]
  have one : (∃ t ∈ (boundary x).traces, Varies (boundary x) t) ↔ variableRoot x.root := by
    change (∃ t ∈ [witness x.root], Varies (boundary x) t) ↔ _
    simp [independent]
  have decl : Ghus (boundary x) ∧ .declaration ∉ (boundary x).features ↔ x.root = .ghusBhu := by
    cases a : x.root <;> cases b : x.topic <;> simp [Ghus,boundary,features,a,b,key]
  change (Nistha (boundary x) ∧ (∃ t ∈ (boundary x).traces, Varies (boundary x) t) ∧
    Bare (trial (boundary x))) ∨ (Nistha (boundary x) ∧ Ghus (boundary x) ∧
    .declaration ∉ (boundary x).features ∧ Bare (trial (boundary x))) ↔ _
  simp only [inScope h,bare,one,decl,PriorBan,true_and,and_true]

def Optional (x : Input) : Prop :=
  (x.root = .rus ∨
    ((x.root = .ghusBhu ∨ x.root = .ghusCur) ∧ ∃ ps, x.preverbs = ps ++ ["sam"])) ∨
  ((x.root = .hrsAlika ∨ x.root = .hrsTusti) ∧ x.topic ≠ .ordinary)

open AugmentBans in
def special (x : Input) (i : Bool) :=
  run rush (trial (boundary x) i) || run hairs (trial (boundary x) i)

open AugmentBans in
theorem special_iff (x : Input) (i : Bool) (h : Participial x.ending) :
    special x i = true ↔ Optional x := by
  rw [special,Bool.or_eq_true,exactRush.iff_spec,exactHairs.iff_spec]
  have same : (trial (boundary x) i).x = boundary x := rfl
  simp only [Rush,Hairs,same,intact,inScope h,true_and,and_true]
  cases a : x.root <;> cases b : x.topic <;>
    simp [Ghus,Adjacent,boundary,features,a,b,key,Optional]

/-- All decisions use the same pre-augment boundary. Positive exceptions
can restore either member while a lone prior ban blocks only iṭ. -/
def permits (x : Input) (i : Bool) :=
  special x i ||
    (if earlier x then !i else i && AugmentChoices.defaultRun (query x.root x.ending i))

def choices (x : Input) : List Bool :=
  if recognizes x.ending then [false,true].filter (permits x) else []

def Allowed (x : Input) (i : Bool) :=
  Participial x.ending ∧
    (Optional x ∨ (i = false ∧ PriorBan x.root) ∨ (i = true ∧ ¬PriorBan x.root))

theorem choices_iff (x : Input) (i : Bool) : i ∈ choices x ↔ Allowed x i := by
  by_cases h : Participial x.ending
  · have defaultIt := (general_iff x.root x.ending).mpr (by
      rcases h with h | h <;> simp [h])
    cases i <;> by_cases ban : PriorBan x.root <;>
      simp [choices,Allowed,recognizes_iff,h,permits,special_iff x _ h,earlier_iff x h,
        ban,defaultIt]
  · simp [choices,recognizes_iff,h,Allowed]

theorem choices_progress (x : Input) : Participial x.ending ↔ ∃ i, Allowed x i := by
  constructor
  · intro h
    by_cases ban : PriorBan x.root
    · exact ⟨false,h,.inr (.inl ⟨rfl,ban⟩)⟩
    · exact ⟨true,h,.inr (.inr ⟨rfl,ban⟩)⟩
  · rintro ⟨_,h,_⟩
    exact h

/-! The inserted segment becomes data for a new pass. Its input contains
neither the name of the lexical entry nor the decision about iṭ. -/
structure Edge where
  left : Text
  right : Text
  deriving DecidableEq

def exposed (i : Bool) (tail : Text) := extend i ('t' :: tail)

def pack (x : Input) (i : Bool) : Edge :=
  ⟨lead x.root,(query x.root x.ending i).out⟩

def Actual (x : Input) (i : Bool) (m : Edge) :=
  Allowed x i ∧ m = ⟨lead x.root,exposed i (suffixTail x.ending)⟩

theorem packed (x : Input) (i : Bool) (h : Participial x.ending) :
    pack x i = ⟨lead x.root,exposed i (suffixTail x.ending)⟩ := by
  rcases h with h | h <;> unfold pack <;> rw [h] <;> rfl

def augment : Pass Input Bool Edge where
  accepts x := Participial x.ending
  allows := Actual
  run x := (choices x).map fun i => (i,pack x i)
  checked x i m := by
    constructor
    · intro h
      obtain ⟨j,k,e⟩ := List.mem_map.mp h
      cases e
      have ok := (choices_iff x i).mp k
      exact ⟨ok,packed x i ok.1⟩
    · rintro ⟨ok,rfl⟩
      exact List.mem_map.mpr ⟨i,(choices_iff x i).mpr ok,by simp [packed x i ok.1]⟩
  progress x := by
    rw [choices_progress]
    simp [Actual]

/-- Inspect exactly the t or it prefix, retaining every later phone. -/
def read (s : Text) : Option (Bool × Text) :=
  match s with
  | [] => none
  | c :: cs =>
    if c = 't' then some (false,cs)
    else if c = 'i' then
      match cs with
      | [] => none
      | d :: ds => if d = 't' then some (true,ds) else none
    else none

theorem read_iff (s : Text) (i : Bool) (tail : Text) :
    read s = some (i,tail) ↔ s = exposed i tail := by
  cases s with
  | nil => cases i <;> simp [read,exposed,extend]
  | cons c cs =>
    by_cases t : c = 't'
    · cases i <;> simp [read,exposed,extend,t]
    by_cases a : c = 'i'
    · cases cs with
      | nil => cases i <;> simp [read,exposed,extend,a]
      | cons d ds =>
        cases i <;> by_cases b : d = 't' <;> simp [read,exposed,extend,a,b]
    · cases i <;> simp [read,exposed,extend,t,a]

def window (interposed : Bool) : Consonants.Contact :=
  ⟨.t,if interposed then .i else .«ṣ»,true,.internal,false,.«ṭ»⟩

def contact (i : Bool) := Consonants.runRetro (window i)

theorem contact_iff (i : Bool) : contact i = true ↔ i = false := by
  rw [contact,Consonants.exactRetroflex.iff_spec]
  cases i <;> simp [Consonants.retroSpec,window,Consonants.veto42,Consonants.veto43,
    Consonants.matchesRow,List.zip]

def render (l : Text) (i : Bool) (t : Text) :=
  l ++ 'ṣ' :: extend i ((if contact i then 'ṭ' else 't') :: t)

def spelling (l : Text) (i : Bool) (t : Text) :=
  l ++ 'ṣ' :: (if i then 'i' :: 't' :: t else 'ṭ' :: t)

theorem emitted (l : Text) (i : Bool) (t : Text) :
    (contact i, render l i t) = (!i,spelling l i t) := by
  have e : contact i = !i := Bool.eq_iff_iff.mpr (by simp [contact_iff])
  cases i <;> simp_all [render,spelling,extend]

def joined (m : Edge) : List (Bool × Text) :=
  (read m.right).toList.map fun (i,t) => (contact i,render m.left i t)

def Join (m : Edge) (retro : Bool) (s : Text) : Prop :=
  ∃ i t, m.right = exposed i t ∧ retro = !i ∧ s = spelling m.left i t

def finish : Pass Edge Bool Text where
  accepts m := ∃ i t, m.right = exposed i t
  allows := Join
  run := joined
  checked m b s := by
    simp only [joined,List.mem_map,Prod.exists,Option.mem_toList,Option.mem_def,read_iff,
      emitted,Prod.mk.injEq,Join]
    simp [eq_comm]
  progress m := by
    constructor
    · rintro ⟨i,t,h⟩
      exact ⟨!i,_,i,t,h,rfl,rfl⟩
    · rintro ⟨_,_,i,t,h,_⟩
      exact ⟨i,t,h⟩

theorem safe : augment.Feeds finish := by
  rintro x i _ ⟨_,rfl⟩
  exact ⟨i,suffixTail x.ending,rfl⟩

def pipeline := augment.chain finish safe

theorem joined_exposed (l : Text) (i : Bool) (t : Text) :
    joined ⟨l,exposed i t⟩ = [(!i,spelling l i t)] := by
  have seen := (read_iff (exposed i t) i t).mpr rfl
  simp [joined,seen,emitted]

theorem outputs_eq (x : Input) :
    pipeline.outputs x =
      (choices x).map fun i => spelling (lead x.root) i (suffixTail x.ending) := by
  rw [pipeline,Pass.outputs_chain]
  change (((choices x).map fun i => (i,pack x i)).map Prod.snd).flatMap finish.outputs = _
  rw [List.map_map,List.flatMap_map]
  have step (i : Bool) (hi : i ∈ choices x) :
      finish.outputs (pack x i) = [spelling (lead x.root) i (suffixTail x.ending)] := by
    rw [packed x i ((choices_iff x i).mp hi).1]
    simp [Pass.outputs,finish,joined_exposed]
  generalize he : choices x = xs at *
  clear he
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have h := step i (by simp)
    have k := ih (fun j hj => step j (List.mem_cons_of_mem _ hj))
    simp only [Function.comp_apply] at k
    simp only [List.flatMap_cons,List.map_cons,Function.comp_apply,h,k,List.cons_append,
      List.nil_append]

def Derives (x : Input) (s : Text) :=
  ∃ i, Allowed x i ∧ s = spelling (lead x.root) i (suffixTail x.ending)

-- connects: Panini.Certified.AugmentBans | Panini.Certified.Consonants | exact_output | The two optional overrides, older prohibitions and live default select precisely which stems exhibit ṣṭ and which preserve ṣit.
theorem exact_output (x : Input) (s : Text) : s ∈ pipeline.outputs x ↔ Derives x s := by
  rw [outputs_eq]
  simp [Derives,choices_iff,eq_comm]

theorem on_surface (x : Input) (i : Bool) :
    spelling (lead x.root) i (suffixTail x.ending) ∈ pipeline.outputs x ↔ Allowed x i := by
  rw [exact_output]
  constructor
  · rintro ⟨j,h,e⟩
    have u : i = j := by
      cases i <;> cases j <;> simp [spelling] at e ⊢
    rw [u]
    exact h
  · exact fun h => ⟨i,h,rfl⟩

/-- The observable alternatives determine optionality even where the
ordinary decision for this entry would only give one of them. -/
theorem both_iff (x : Input) :
    (spelling (lead x.root) false (suffixTail x.ending) ∈ pipeline.outputs x ∧
     spelling (lead x.root) true (suffixTail x.ending) ∈ pipeline.outputs x) ↔
      Participial x.ending ∧ Optional x := by
  rw [on_surface,on_surface]
  by_cases b : PriorBan x.root <;> simp [Allowed,b,and_assoc]
  exact fun h _ => h

theorem progress (x : Input) : Participial x.ending ↔ ∃ s, s ∈ pipeline.outputs x := by
  rw [choices_progress]
  simp only [exact_output,Derives]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,i,h,rfl⟩
  · rintro ⟨_,i,h,_⟩
    exact ⟨i,h⟩

/-- A fixed, acyclic pair of passes. Each tries at most two iṭ
candidates and each accepted intermediate has exactly one continuation. -/
theorem bound (x : Input) : (pipeline.outputs x).length ≤ 2 := by
  rw [outputs_eq,List.length_map]
  unfold choices
  split
  · exact List.length_filter_le _ _
  · decide

def forms (x : Input) := (pipeline.outputs x).map String.mk

example : forms {root := .ghusBhu} = ["ghuṣṭa"] ∧
    forms {root := .ghusCur} = ["ghuṣita"] ∧
    forms {root := .ghusBhu,preverbs := ["vi","sam"]} = ["ghuṣṭa","ghuṣita"] ∧
    forms {root := .ghusBhu,preverbs := ["sam","vi"]} = ["ghuṣṭa"] := by decide

example : forms {root := .hrsAlika} = ["hṛṣṭa"] ∧
    forms {root := .hrsTusti} = ["hṛṣita"] ∧
    forms {root := .hrsAlika,topic := .head} = ["hṛṣṭa","hṛṣita"] ∧
    forms {root := .hrsTusti,topic := .body,ending := .ktavatu} =
      ["hṛṣṭavat","hṛṣitavat"] := by decide

example : forms {root := .rus} = ["ruṣṭa","ruṣita"] ∧
    forms {root := .rus,ending := .ktva} = [] ∧
    forms {root := .rus,ending := .namul} = [] ∧
    "ruṣiṭa" ∉ forms {root := .rus} ∧ "ruṣta" ∉ forms {root := .rus} := by decide

end Panini.Whole.SuffixIt
