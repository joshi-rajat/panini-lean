import Panini.Whole.CopyStem
import Panini.Certified.RootFormation
import Panini.Certified.Absolutives
import Panini.Certified.AugmentChoices
import Panini.Certified.StemChanges

/-!
# Two occurrences of san, only one under dhātoḥ

Two unprefixed entries in their special uses, gup in censure and mān
in inquiry. We ask for the alternatives when this action is desired.
The lexical san makes a new root. The restriction on repeating desire
san still allows an outer san here. Only this outer affix receives iṭ
and displaces the a of the first. No second copy. The analytic branch
returns the lexical stem left for further syntax, without spelling the
paraphrase. SLP1, before tripādī (n and s still dental), accent and
inflection. We take the marker-free san body sa and its indicator n as
given, with no further iṭ exception on these two derived bases.

SanIt concerns dambh. KitSan and SanVoice concern simple desideratives.
Here the inner and outer histories coexist on one word. The two readings
and both nested examples are in the Kāśikā on 3.1.5–7. The Nyāsa at 5
specifically relates the absence of iṭ to the scope of the prescription.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.1.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.2.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.5.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.6.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.32.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.114.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.9.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.48.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.62.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.79.htm
-/

namespace Panini.Whole.AffixScope
open Batch Certified RootFormation
abbrev Text := List Char

inductive Entry where
  | gup | man
  deriving DecidableEq

def Entry.key : Entry → B032.Root
  | .gup => .gup
  | .man => .man

def Entry.base : Entry → Text
  | .gup => ['g','u','p']
  | .man => ['m','A','n']

structure Input where
  entry : Entry
  sense : B032.Sense
  actor : Nat
  desirer : Nat
  role : Relation := .object
  predicate : PredicateKind := .want

def Matching (x : Input) :=
  (x.entry = .gup ∧ x.sense = .ninda) ∨ (x.entry = .man ∧ x.sense = .jijnasa)

def Intention (x : Input) :=
  x.predicate = .want ∧ x.desirer = x.actor ∧ x.role = .object

def Domain (x : Input) := Matching x ∧ Intention x

def vowel : Entry → Char
  | .gup => 'u'
  | .man => 'ī'

/-- Take the actual copy vowel issued with san. -/
def grants (x : Input) : List Char :=
  ((lexical (x.entry == .man) (x.entry.key,x.sense)).filter
    (fun a => a.1 == .san)).map Prod.snd

theorem grants_iff (x : Input) (v : Char) :
    v ∈ grants x ↔ Matching x ∧ v = vowel x.entry := by
  have h : v ∈ grants x ↔
      run (lexical (x.entry == .man)) ⟨(x.entry.key,x.sense),.san,v⟩ = true := by
    rw [run_iff]
    simp [grants,List.mem_map,Prod.exists]
  rw [h]
  cases he : x.entry with
  | gup =>
    rw [show (Entry.gup == .man) = false from rfl,exactLexical.iff_spec]
    simp [plainSan,Matching,he,Entry.key,vowel,B032.abhyasaVowel]
  | man =>
    rw [show (Entry.man == .man) = true from rfl,exactLong.iff_spec]
    simp [longSan,Matching,he,Entry.key,vowel]

/-! The references below are properties of the derived history.
The request specifies neither an affix nor a rule number. -/

inductive Layer where
  | named (e : Entry)
  | wish
  deriving DecidableEq

def mention (k : Layer) : Mention :=
  ⟨match k with
    | .named .gup => ⟨3,1,5⟩
    | .named .man => ⟨3,1,6⟩
    | .wish => ⟨3,1,7⟩, "san", []⟩

def designated (k : Layer) := run designate ⟨mention k,.pratyaya "san"⟩

theorem sanctioned (k : Layer) : designated k = true := by
  apply (exactDesignation.iff_spec _).mpr
  cases k with
  | named e => cases e <;> simp [designation,mention] <;> decide
  | wish => simp [designation,mention] <;> decide

theorem alteration_excluded :
    run designate ⟨⟨⟨3,1,6⟩,"ī",[.alteration]⟩,.pratyaya "ī"⟩ = false := by
  rw [← Bool.not_eq_true,exactDesignation.iff_spec]
  simp [designation]

def classRequest (k : Layer) : Absolutives.Designation :=
  {basis := match k with
     | .named _ => .namedRoot
     | .wish => .dhatoh
   personal := none, markers := ['n'], out := [.ardhadhatuka]}

def secondary (k : Layer) :=
  designated k && Absolutives.assigns (classRequest k) .ardhadhatuka

theorem class_iff (k : Layer) : secondary k = true ↔ k = .wish := by
  rw [secondary,Bool.and_eq_true,sanctioned,Absolutives.exactRemainder.iff_spec]
  cases k <;> simp [classRequest,Absolutives.RemainderSpec]

def offer (name : String) (ardha : Bool) (s : Text) : AugmentChoices.Query :=
  {root := name, onset := 's', tail := ['a'], out := s, affix := .san,
   category := if ardha then .ardha else .other}

def withIt (k : Layer) (name : String) :=
  AugmentChoices.defaultRun (offer name (secondary k) ['i','s','a'])

-- connects: Panini.Certified.Absolutives | Panini.Certified.AugmentChoices | augment_iff | The same s onset admits iṭ exactly for san taught under dhātoḥ.
theorem augment_iff (k : Layer) (name : String) : withIt k name = true ↔ k = .wish := by
  rw [withIt,AugmentChoices.exactDefault.iff_spec,← class_iff]
  cases secondary k <;> simp [AugmentChoices.DefaultIt,AugmentChoices.Site,
    AugmentChoices.Short,offer,AugmentChoices.Val]

def suffix (k : Layer) (name : String) : Text :=
  if designated k then
    if withIt k name then ['i','s','a'] else ['s','a']
  else []

def Realized (k : Layer) (name : String) (s : Text) : Prop :=
  designation ⟨mention k,.pratyaya "san"⟩ ∧
  ((Absolutives.RemainderSpec (classRequest k) ∧
      AugmentChoices.DefaultIt (offer name true s)) ∨
   (¬ Absolutives.RemainderSpec (classRequest k) ∧ s = ['s','a']))

theorem realized_iff (k : Layer) (name : String) (s : Text) :
    Realized k name s ↔ s = suffix k name := by
  have d := (exactDesignation.iff_spec _).mp (sanctioned k)
  have c : Absolutives.RemainderSpec (classRequest k) ↔ k = .wish := by
    simpa only [secondary,Bool.and_eq_true,sanctioned,true_and,
      Absolutives.exactRemainder.iff_spec] using class_iff k
  cases k <;> simp [Realized,d,c,suffix,sanctioned,augment_iff,
    AugmentChoices.DefaultIt,AugmentChoices.Site,AugmentChoices.Short,
    offer,AugmentChoices.Val]

def sound (c : Char) : B032.Sound :=
  if c ∈ "aAiIuU".toList then .vowel c else .consonant c

def read : B032.Sound → Char
  | .vowel c | .consonant c => c

def Placed (k : Layer) (name : String) (left out : Text) : Prop :=
  ∃ s, Realized k name s ∧ ordered ⟨⟨left.map sound,s.map sound⟩,out.map sound⟩

theorem placed_iff (k : Layer) (name : String) (left out : Text) :
    Placed k name left out ↔ out = left ++ suffix k name := by
  have inv : ∀ xs : Text, (xs.map sound).map read = xs := by
    intro xs
    have eq : read ∘ sound = id := by funext c; simp [sound]; split <;> rfl
    simp [eq]
  simp only [Placed,realized_iff,← exactFollowing.iff_spec,run_iff,
    follow,List.mem_singleton,exists_eq_left]
  constructor
  · intro h
    simpa only [List.map_append,inv] using congrArg (List.map read) h
  · rintro rfl
    exact List.map_append

/-! The first san is inside the host selected for copying. -/

def host : Entry → B123.Host
  | .gup => .two [.g] .u [.p,.s] .a []
  | .man => .two [.m] .aa [.n,.s] .a []

def trigger : CopyStem.Context := {inside := .san}
abbrev Record := CopyStem.Trace × B126.Form
def record (e : Entry) := CopyStem.witness trigger (host e)
def reduced (h : Record) := h.1.2.2.2

def basePhones : Entry → B126.Form
  | .gup => [.p .g,.p .u,.p .p]
  | .man => [.p .m,.aa,.p .n]

/-- The segment in the coda of the first ekāc is the same s that
precedes the final a of the licensed, unaugmented san. -/
theorem copy_host (e : Entry) :
    Placed (.named e) (String.mk e.base) e.base (e.base ++ ['s','a']) ∧
    CopyStem.render (host e).text = basePhones e ++ [.p .s,.p .a] := by
  refine ⟨?_,by cases e <;> rfl⟩
  simp [placed_iff,suffix,sanctioned,augment_iff]

def palatal (e : Entry) (h : Record) : RepeatedBase.Site :=
  {trigger := h.1.2.1.why,root := String.mk e.base,
   focus := (reduced h).headD (.p .a),rest := (reduced h).drop 1,
   out := [.p .j,.p .u]}

def iChange (e : Entry) (h : Record) : RepeatedBase.Copy :=
  {trigger := h.1.2.1.why,root := String.mk e.base,form := reduced h,
   base := CopyStem.render (host e).text,out := [.p .m,.p .i]}

def encode (v : Char) := if v = 'ī' then 'I' else v

def copy (e : Entry) (v : Char) : Text :=
  let h := record e
  if RepeatedBase.toPalatal (palatal e h) then ['j',encode v]
  else if RepeatedBase.sanA (iChange e h) then ['m',encode v]
  else []

def Prepared (e : Entry) (v : Char) (p : Text) : Prop :=
  ∃ h : Record, CopyStem.Derivation (trigger,.root 0 (host e)) h.1 h.2 ∧
    ((RepeatedBase.PalatalSpec (palatal e h) ∧ p = ['j',encode v]) ∨
     (RepeatedBase.SanASpec (iChange e h) ∧ p = ['m',encode v]))

-- connects: Panini.Whole.CopyStem | Panini.Certified.RepeatedBase | prepared_iff | The reduced copy of gup exposes g for palatalization, while the reduced copy of mān exposes short a for i before lengthening.
theorem prepared_iff (e : Entry) (v : Char) (p : Text) : Prepared e v p ↔ p = copy e v := by
  have ok : CopyStem.Licensed trigger := .inl ⟨rfl,.inl rfl⟩
  have h : ∀ z : Record, CopyStem.Derivation (trigger,.root 0 (host e)) z.1 z.2 ↔
      z = record e := by
    rintro ⟨t,y⟩
    rw [← CopyStem.sound_complete,CopyStem.progress _ _ _ ok,List.mem_singleton]
    rfl
  simp only [Prepared,h,exists_eq_left,← RepeatedBase.exactPalatal.iff_spec,
    ← RepeatedBase.exactSanA.iff_spec]
  cases e with
  | gup =>
    change (true = true ∧ p = _) ∨ (false = true ∧ p = _) ↔ p = ['j',encode v]
    simp
  | man =>
    change (false = true ∧ p = _) ∨ (true = true ∧ p = _) ↔ p = ['m',encode v]
    simp

theorem no_second_copy (e : Entry) :
    CopyStem.pipeline.run (trigger,.copied (record e).1.2.1.raw) = [] := by
  rw [CopyStem.rejects]
  simp [CopyStem.Domain]

def inner (e : Entry) (v : Char) :=
  (copy e v ++ e.base) ++ suffix (.named e) (String.mk e.base)

def Built (e : Entry) (v : Char) (s : Text) :=
  ∃ p, Prepared e v p ∧ Placed (.named e) (String.mk e.base) (p ++ e.base) s

theorem built_iff (e : Entry) (v : Char) (s : Text) : Built e v s ↔ s = inner e v := by
  simp only [Built,prepared_iff,placed_iff,exists_eq_left,inner]

/-! An outer san sees the whole lexical derivative as its host. -/

def compound (e : Entry) (prior : History) : Complex :=
  ⟨String.mk e.base,match prior with
    | .other => []
    | .lexicalSan => [.localAffix .san]
    | .desiderative => [.localAffix .san,.localAffix .san]⟩

def context (x : Input) (s : Text) (prior : History) : Context :=
  {word := String.mk s, agent := x.desirer, innerAgent := x.actor,
   predicate := x.predicate, relation := x.role, history := prior,
   unit := if run giveStatus ⟨compound x.entry prior,.dhatu (compound x.entry prior)⟩ then
     .root else .other}

theorem wish_iff (x : Input) (s : Text) (a : Step) :
    a ∈ desire (context x s .lexicalSan) ↔ Intention x ∧
      (a = .add (String.mk s) .san ∨ a = .analytic) := by
  have root : run giveStatus ⟨compound x.entry .lexicalSan,
      .dhatu (compound x.entry .lexicalSan)⟩ = true :=
    (exactRoot.iff_spec _).mpr ⟨⟨[],.san,rfl⟩,rfl⟩
  have h := (run_iff desire ⟨context x s .lexicalSan,a⟩).symm.trans (exactDesire.iff_spec _)
  simpa [verbalWish,context,root,Intention,OptionOf,and_assoc] using h

theorem repeat_blocked (x : Input) (s : Text) (a : Step) :
    a ∉ desire (context x s .desiderative) := by
  intro h
  have k := (exactDesire.iff_spec ⟨context x s .desiderative,a⟩).mp
    ((run_iff _ _).mpr h)
  exact k.2.2.2.2.1 rfl

def cutRequest (l : Text) (c : Char) (s : Text) (ardha : Bool) (out : Text) :
    StemChanges.Final :=
  {left := l,last := c,out := out,
   following := {tag := .san,sounds := s,marks := ['n'],secondary := ardha,it := true}}

def revised (w : Text) :=
  let s := suffix .wish (String.mk w)
  let q := cutRequest w.dropLast (w.getLast?.getD '?') s (secondary .wish) w.dropLast
  let left := if StemChanges.lastRun StemChanges.shortA [.omit] q then w.dropLast else w
  left ++ s

def Extended (w out : Text) : Prop :=
  ∃ before after, w = before ++ ['a'] ∧
    StemChanges.ShortA (cutRequest before 'a' ['i','s','a'] true after) ∧
    Placed .wish (String.mk w) after out

theorem inner_last (e : Entry) (v : Char) : ∃ z, inner e v = z ++ ['a'] := by
  refine ⟨(copy e v ++ e.base) ++ ['s'],?_⟩
  simp [inner,suffix,sanctioned,augment_iff]

-- connects: Panini.Certified.StemChanges | Panini.Certified.RootFormation | extended_iff | Loss of the lexical san vowel precedes placement of the augmented second suffix after the surviving s.
theorem extended_iff (e : Entry) (v : Char) (o : Text) :
    Extended (inner e v) o ↔ o = revised (inner e v) := by
  obtain ⟨l,h⟩ := inner_last e v
  rw [h]
  have c := (class_iff .wish).mpr rfl
  have yes (s : Text) :
      StemChanges.lastRun StemChanges.shortA [.omit] (cutRequest l 'a' s true l) = true :=
    (StemChanges.exactShortA.iff_spec _).mpr ⟨rfl,rfl,rfl⟩
  simp [Extended,placed_iff,StemChanges.ShortA,cutRequest,revised,c,
    show ∀ s, StemChanges.lastRun StemChanges.shortA [.omit]
      {left := l,last := 'a',out := l,following :=
        {tag := .san,sounds := s,marks := ['n'],secondary := true,it := true}} = true
      from yes,eq_comm]

inductive Route where
  | analytic | synthetic
  deriving DecidableEq

abbrev Trace := Char × Route

def finish (v : Char) (s : Text) : Step → Trace × Text
  | .analytic => ((v,.analytic),s)
  | .add hostName _ => ((v,.synthetic),revised hostName.toList)

def paths (x : Input) (v : Char) : List (Trace × Text) :=
  let s := inner x.entry v
  (desire (context x s .lexicalSan)).map (finish v s)

def derive (x : Input) := (grants x).flatMap (paths x)

/-- Independent criteria on the meaning, copy, ordered host, effective
suffix and edited site. No candidate enumeration appears here. -/
def Derives (x : Input) (t : Trace) (o : Text) :=
  Domain x ∧ t.1 = vowel x.entry ∧ ∃ s, Built x.entry t.1 s ∧
    ((t.2 = .analytic ∧ o = s) ∨ (t.2 = .synthetic ∧ Extended s o))

theorem paths_iff (x : Input) (v : Char) (t : Trace) (o : Text) :
    (t,o) ∈ paths x v ↔ Intention x ∧ t.1 = v ∧
      ((t.2 = .analytic ∧ o = inner x.entry v) ∨
       (t.2 = .synthetic ∧ o = revised (inner x.entry v))) := by
  rcases t with ⟨w,r⟩
  simp only [paths,List.mem_map,wish_iff]
  constructor
  · rintro ⟨a,⟨ok,(rfl|rfl)⟩,h⟩
    · simp only [finish,Prod.mk.injEq] at h
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
      exact ⟨ok,rfl,.inr ⟨rfl,rfl⟩⟩
    · simp only [finish,Prod.mk.injEq] at h
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
      exact ⟨ok,rfl,.inl ⟨rfl,rfl⟩⟩
  · rintro ⟨ok,rfl,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩
    · exact ⟨.analytic,⟨ok,.inr rfl⟩,rfl⟩
    · exact ⟨_,⟨ok,.inl rfl⟩,by simp [finish]⟩

-- connects: Panini.Certified.RootFormation | Panini.Certified.StemChanges | sound_complete | Each matched lexical san supplies the copied root of both wish alternatives and only the synthetic continuation removes its final a.
theorem sound_complete (x : Input) (t : Trace) (o : Text) :
    (t,o) ∈ derive x ↔ Derives x t o := by
  simp only [derive,List.mem_flatMap,grants_iff,paths_iff,Derives,
    Domain,built_iff,exists_eq_left,extended_iff]
  constructor
  · rintro ⟨v,⟨m,rfl⟩,i,h,f⟩
    exact ⟨⟨m,i⟩,h,by rw [h]; exact f⟩
  · rintro ⟨⟨m,i⟩,h,f⟩
    exact ⟨t.1,⟨m,h⟩,i,rfl,f⟩

def lexicalStem (x : Input) := inner x.entry (vowel x.entry)

theorem progress (x : Input) (ok : Domain x) :
    ((vowel x.entry,.analytic),lexicalStem x) ∈ derive x ∧
    ((vowel x.entry,.synthetic),revised (lexicalStem x)) ∈ derive x := by
  simp [sound_complete,Derives,built_iff,extended_iff,lexicalStem,ok]

def historyOf : Route → History
  | .analytic => .lexicalSan
  | .synthetic => .desiderative

/-- At the analytic output the lexical stem is still available.
Taking the synthetic branch closes that position to a third san. -/
theorem reentry_iff (x : Input) (t : Trace) (o : Text) (h : (t,o) ∈ derive x) :
    .add (String.mk o) .san ∈ desire (context x o (historyOf t.2)) ↔
      t.2 = .analytic := by
  have ok := ((sound_complete _ _ _).mp h).1.2
  cases e : t.2 with
  | analytic => simp [historyOf,wish_iff,ok]
  | synthetic => simp [historyOf,repeat_blocked]

theorem length_change (e : Entry) (v : Char) :
    (revised (inner e v)).length = (inner e v).length + 2 := by
  obtain ⟨l,h⟩ := inner_last e v
  have r := (extended_iff e v _).mpr rfl
  rw [h] at r ⊢
  obtain ⟨before,after,source,cut,final⟩ := r
  have b : l = before := by simpa using source
  have a : after = before := cut.2.2
  rw [(placed_iff _ _ _ _).mp final]
  simp [a,b,suffix,sanctioned,augment_iff]

def grammar : Pass Input Trace Text where
  accepts := Domain
  allows := Derives
  run := derive
  checked := sound_complete
  progress := by
    intro x
    constructor
    · intro h
      exact ⟨_,_,(sound_complete _ _ _).mp (progress x h).2⟩
    · rintro ⟨_,_,h⟩
      exact h.1

/-- All traversals are over finite lists. There is at most one lexical
grant, one copy pass and one desire expansion with two continuations. -/
theorem bound (x : Input) : (derive x).length ≤ 2 := by
  have size : (grants x).length ≤ 1 := by
    unfold grants
    rw [List.length_map]
    apply Nat.le_trans (List.length_filter_le _ _)
    unfold lexical
    apply Nat.le_trans (List.length_filter_le _ _)
    cases B032.lexicalSan x.entry.key x.sense <;> simp
  unfold derive
  cases he : grants x with
  | nil => simp
  | cons v tail =>
    have empty : tail = [] := by simpa [he] using size
    rw [empty]
    simp [paths,desire,whenTrue,alternatives]
    split <;> simp

private def censure : Input := ⟨.gup,.ninda,4,4,.object,.want⟩
private def inquiry : Input := ⟨.man,.jijnasa,7,7,.object,.want⟩

theorem worked :
    grammar.outputs censure = ["jugupsa".toList,"jugupsisa".toList] ∧
    grammar.outputs inquiry = ["mImAnsa".toList,"mImAnsisa".toList] := by
  decide

theorem controls :
    derive {inquiry with sense := .ninda} = [] ∧
    derive {censure with desirer := 5} = [] ∧
    derive {censure with role := .instrument} = [] ∧
    "jugupsaisa".toList ∉ grammar.outputs censure ∧
    "mImAnssa".toList ∉ grammar.outputs inquiry := by
  decide

end Panini.Whole.AffixScope
