import Panini.Whole.RootRetro
import Panini.Whole.KrtRole
import Panini.Whole.GomatiWord
import Panini.Certified.AugmentBans

/-!
# Who honoured whom? Two coupled choices survive in the nominative.

The Kāśikā under 7.2.30 illustrates apacito and apacāyito before
’nena guruḥ. Follow its apa + cāyṛ (pūjā) analysis, also discussed by
the Nyāsa. The suppletion to ci and absence of iṭ form ONE option.
The alternative retains cāy and inserts iṭ. The illustration identifies
the honoured teacher, not an agentive kta. The four feminine words
below are predictions from this reading, not quotations.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.30.htm

One adjacent particle candidate in normal order, a resolved transitive
act of honouring, distinct participant identities and a requested
referent. Ordinary completed past events only. No initial stage,
motion, ingestion or special kta senses. See the Laghu and Bālamanoramā
under 3.2.102 on both denotations, and Kāśikā on the default and its
restriction. No competing analysis from ciñ, no ktin supplement.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.102.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.67.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.70.htm

Feminine nominative singular at pause, no further lexical, compound
or accent rules. The effective participle supplies the final a for
ṭāp or the terminal affix's u marker for ṅīp. In particular iṭ has no
power to confer ugit. Both long feminine vowels permit loss of su.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.4.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.6.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.68.htm

SuffixIt takes the participle as input for other roots (7.2.28–29).
Here we select it by time and denotation, use RootRetro's marker
analysis, then hand both actual 7.2.30 bodies to the feminine gateway.
The program filters two suffixes, visits at most two surviving stems
in total, and has one case slot per stem. All scans are structural.
-/

namespace Panini.Whole.HonourAugment
open Certified

structure Input where
  time : Tense.Calendar
  event : Nat
  particle : Stack.Token
  actor : Nat
  patient : Nat
  referent : Nat

inductive Kind where
  | kta | ktavatu
  deriving DecidableEq

def Kind.person (k : Kind) (x : Input) :=
  match k with | .kta => x.patient | .ktavatu => x.actor

def Common (x : Input) :=
  Tense.Past x.time ∧ x.actor ≠ x.patient ∧ x.particle.word = "apa" ∧
  x.particle.reference = .nonSubstantial ∧ x.event ∈ x.particle.related

def Domain (x : Input) :=
  Common x ∧ (x.referent = x.patient ∨ x.referent = x.actor)

def Valid (x : Input) (k : Kind) := Common x ∧ x.referent = k.person x

def intended (x : Input) : Absolutives.Denoted :=
  if x.referent = x.actor then .agent
  else if x.referent = x.patient then .object else .other

def frame (x : Input) : KrtRole.Frame :=
  {family := .kta .past, verb := {key := .other, pre := [x.particle.word]},
   stem := "cāy", valency := .objectIntended, event := x.event,
   actor := x.actor, patient := x.patient}

/-- The index on otherKrt is a local identifier for ktavatu.
Use only the role part of KrtRole for kta, before dependent cases. -/
def fits (x : Input) : Kind → Bool
  | .kta => KrtRole.propose (frame x) (intended x)
  | .ktavatu => Absolutives.fills
      {affix := .otherKrt 0, result := intended x, valency := .objectIntended}

theorem fits_iff (x : Input) (k : Kind) (d : x.actor ≠ x.patient) :
    fits x k = true ↔ x.referent = k.person x := by
  cases k
  · rw [fits,KrtRole.proposal]
    by_cases h : x.referent = x.actor
    · simp [KrtRole.Reading,KrtRole.Passive,KrtRole.AgentKta,KrtRole.PlaceKta,
        frame,intended,h,d,Kind.person]
    · simp [KrtRole.Reading,KrtRole.Passive,KrtRole.AgentKta,KrtRole.PlaceKta,
        frame,intended,h,Kind.person]
  · rw [fits,Absolutives.exactDefault.iff_spec]
    by_cases h : x.referent = x.actor <;> by_cases p : x.referent = x.patient <;>
      simp [Absolutives.FillsSpec,Absolutives.Krt,intended,h,p,Kind.person]

def attached (x : Input) :=
  Stack.marked ⟨x.event,.other "cāyṛ",false⟩ x.particle

def select (x : Input) (k : Kind) :=
  Tense.nistha {time := x.time, result := .give (match k with
    | .kta => .kta | .ktavatu => .ktavatu)} &&
    (x.actor != x.patient) && fits x k && attached x

-- connects: Panini.Certified.Tense | Panini.Whole.KrtRole | select_iff | Only the past suffix denoting the requested participant can reach the attached apa boundary.
theorem select_iff (x : Input) (k : Kind) :
    select x k = true ∧ x.particle.word = "apa" ↔ Valid x k := by
  by_cases p : x.particle.word = "apa"
  · have listed : "apa" ∈ Batch.B015.pradi := Stack.listed .apa
    by_cases d : x.actor = x.patient
    · simp [select,d,Valid,Common]
    · cases k <;> simp [select,Tense.exactNistha.iff_spec,Tense.NisthaLaw,
        fits_iff x _ d,attached,Stack.marked_iff,Stack.Member,listed,
        Valid,Common,p,d,and_assoc,and_comm,and_left_comm]
  · simp [Valid,Common,p]

def Kind.parser : Kind → RootRetro.Kind
  | .kta => .kta | .ktavatu => .ktavatu

def Kind.tail : Kind → List Char
  | .kta => ['t','a'] | .ktavatu => ['t','a','v','a','t']

def Kind.record : Kind → List Char
  | .kta => ['k'] | .ktavatu => ['k','u']

theorem parsed (k : Kind) :
    RootRetro.signs k.parser = k.record ∧ RootRetro.body k.parser = k.tail := by
  cases k
  · exact (RootRetro.reading .kta).2
  · exact (RootRetro.reading .ktavatu).2

def boundary (x : Input) (k : Kind) : AugmentBans.Input :=
  {root := .lex "cāyṛ", host := "cāy", preverbs := [x.particle.word],
   affix := .krt (match k with | .kta => "kta" | .ktavatu => "ktavatu"),
   kit := (RootRetro.signs k.parser).contains 'k',
   suffix := String.mk (RootRetro.body k.parser)}

def radical (aug : Bool) : List Char :=
  if aug then ['c','ā','y','i'] else ['c','i']

def result (k : Kind) (aug : Bool) : AugmentBans.Output :=
  ⟨["apa"],aug,radical aug ++ k.tail⟩

def stems (x : Input) (k : Kind) :=
  if select x k then AugmentBans.honor (boundary x k) else []

-- connects: Panini.Whole.RootRetro | Panini.Certified.AugmentBans | proposals | Couple root replacement and augment absence while preserving the entire audible tail of either participle.
theorem proposals (x : Input) (k : Kind) (y : AugmentBans.Output) :
    y ∈ AugmentBans.honor (boundary x k) ↔
      x.particle.word = "apa" ∧ ∃ i, y = result k i := by
  let b := boundary x k
  have n : AugmentBans.Nistha b := by
    cases k <;> simp [AugmentBans.Nistha,b,boundary]
  have a : AugmentBans.Adjacent b "apa" ↔ x.particle.word = "apa" := by
    rw [← AugmentBans.adjacent_iff]
    simp [AugmentBans.adjacent,b,boundary]
  rw [← AugmentBans.run_iff AugmentBans.honor ⟨b,y⟩,AugmentBans.exactHonor.iff_spec]
  simp only [AugmentBans.Honor,n,a,true_and]
  by_cases h : x.particle.word = "apa"
  · rcases y with ⟨ps,i,body⟩
    cases i <;> simp [AugmentBans.Substituted,AugmentBans.Added,AugmentBans.Spell,b,boundary,
      (parsed k).2,h,Bool.exists_bool,result,radical,AugmentBans.Output.mk.injEq]
  · simp [h]

-- connects: Panini.Whole.PrefixStack | Panini.Certified.AugmentBans | stems_iff | A merely neighbouring apa fails without attachment to this event, and another attached prādi cannot license the exceptional pair.
theorem stems_iff (x : Input) (k : Kind) (y : AugmentBans.Output) :
    y ∈ stems x k ↔ Valid x k ∧ ∃ i, y = result k i := by
  rw [stems,List.mem_ite_nil_right,proposals,← and_assoc,select_iff]

/-- Structural multiplicity, separately from the relational proof. -/
theorem stem_list (x : Input) (k : Kind) (h : Valid x k) :
    stems x k = [result k false,result k true] := by
  obtain ⟨s,p⟩ := (select_iff x k).mpr h
  rw [stems,if_pos s]
  cases k <;> simp only [boundary,p] <;> rfl

def whole (y : AugmentBans.Output) := String.join y.preverbs ++ String.mk y.body

def nominal (y : AugmentBans.Output) (record : List Char) : Feminines.Stem :=
  {word := whole y, terminal := [⟨.affix,record⟩],
   basis := if Quantity.extended ⟨⟨[],[]⟩,0,.terminal .krt⟩ then .stem else .other}

def base (k : Kind) (y : AugmentBans.Output) :=
  nominal y (RootRetro.signs k.parser)

def Kind.ground : Kind → Striya.Ground
  | .kta => .aOrList | .ktavatu => .marked

theorem ground_iff (k : Kind) (i : Bool) (g : Striya.Ground) :
    Striya.introduce (base k (result k i)) g = true ↔ g = k.ground := by
  rw [Striya.introduction]
  have ready : Quantity.stem ⟨⟨[],[]⟩,0,.terminal .krt⟩ := Or.inr (Or.inl rfl)
  simp only [base,nominal,(parsed k).1,Quantity.exactExtendedStem.iff_spec,ready,if_true]
  cases g <;> simp [Striya.Grounded,Feminines.Feminine,← Feminines.ends_iff,
      Feminines.UGives]
  all_goals cases k <;> cases i <;> decide

def slots (k : Kind) (y : AugmentBans.Output) :=
  Striya.candidates (base k y) .nom .sg

-- connects: Panini.Whole.RootRetro | Panini.Whole.StriyaSlot | one_slot | The audible final a or silent terminal u produces exactly one feminine basis and one su for each actual stem.
theorem one_slot (k : Kind) (i : Bool) :
    slots k (result k i) =
      [(k.ground,Striya.base (base k (result k i)) k.ground,"su")] := by
  have g : Striya.grounds (base k (result k i)) = [k.ground] := by
    simp only [Striya.grounds,List.filter_cons,List.filter_nil,ground_iff]
    cases k <;> rfl
  rw [slots,Striya.candidates,g,List.flatMap_cons,Striya.once _ _ _ (Striya.basis ..)]
  rfl

def realize (b : Striya.Base) (u : String) : Option String :=
  match b.source with
  | .tap => Striya.realize b.body.toList.dropLast u
  | .ngip =>
    if u == "su" && EkaCopy.residue .nominative == [.c .s] &&
        LexicalChanges.loss68 Gomati.suLoss then
      some (b.body ++ String.join ((AgeStem.audible .ngip).map AgeStem.spell))
    else none
  | _ => none

def finish (k : Kind) (y : AugmentBans.Output) :=
  (slots k y).filterMap fun (_,b,u) => realize b u

def word (k : Kind) (i : Bool) :=
  String.mk (['a','p','a'] ++ radical i ++ match k with
    | .kta => ['t','ā'] | .ktavatu => ['t','a','v','a','t','ī'])

-- connects: Panini.Whole.StriyaSurface | Panini.Certified.LexicalChanges | visible | After the a and ā contact or a surviving t before ī both analyses lose the sole consonant of su.
theorem visible (k : Kind) (i : Bool) :
    finish k (result k i) = [word k i] := by
  rw [finish,one_slot]
  cases k with
  | kta =>
    have e := Striya.realized (whole (result .kta i)).toList.dropLast .subject
    change List.filterMap _ [_] = _
    simp only [List.filterMap_cons,List.filterMap_nil]
    change (match Striya.realize (whole (result .kta i)).toList.dropLast
        Striya.Slot.subject.tag with
      | none => [] | some w => [w]) = _
    rw [e]
    cases i <;> rfl
  | ktavatu =>
    have loss : LexicalChanges.loss68 Gomati.suLoss = true := by
      rw [LexicalChanges.exactEnding.iff_spec]
      simp [LexicalChanges.EndingLoss,Gomati.suLoss,
        show (Batch.B126.Phone.p .s).hal = true by decide]
    simp only [List.filterMap_cons,List.filterMap_nil,realize,Striya.base,
      Kind.ground,Striya.Ground.basis,loss]
    cases i <;> rfl

abbrev Trace := Kind × Bool

def paths (x : Input) (k : Kind) : List (Trace × String) :=
  (stems x k).flatMap fun y =>
    (finish k y).map fun w => ((k,y.augmented),w)

def run (x : Input) := [Kind.kta,.ktavatu].flatMap (paths x)

def Reading (x : Input) (t : Trace) (w : String) :=
  Valid x t.1 ∧ w = word t.1 t.2

-- connects: Panini.Certified.AugmentBans | Panini.Whole.StriyaGround | sound_complete | Derive both coupled allomorphs for the appropriate participant and recover the role, iṭ status and feminine word from a complete path.
theorem sound_complete (x : Input) (t : Trace) (w : String) :
    (t,w) ∈ run x ↔ Reading x t w := by
  rcases t with ⟨k,i⟩
  simp only [run,List.mem_flatMap,paths,stems_iff,List.mem_map,Prod.mk.injEq,Reading]
  constructor
  · rintro ⟨l,_,_,⟨h,j,rfl⟩,a,m,⟨rfl,rfl⟩,rfl⟩
    rw [visible,List.mem_singleton] at m
    exact ⟨h,m⟩
  · rintro ⟨h,rfl⟩
    have z : k ∈ [Kind.kta,.ktavatu] := by cases k <;> decide
    exact ⟨k,z,result k i,⟨h,i,rfl⟩,word k i,by rw [visible]; simp,⟨rfl,rfl⟩,rfl⟩

theorem continues (x : Input) (k : Kind) {y : AugmentBans.Output}
    (m : y ∈ stems x k) :
    ∃ w ∈ finish k y, ((k,y.augmented),w) ∈ run x := by
  obtain ⟨h,i,rfl⟩ := (stems_iff x k y).mp m
  exact ⟨word k i,by rw [visible]; simp,(sound_complete ..).mpr ⟨h,rfl⟩⟩

theorem progress (x : Input) : Domain x ↔ ∃ t w, (t,w) ∈ run x := by
  constructor
  · rintro ⟨c,h | h⟩
    · exact ⟨(.kta,false),_,(sound_complete ..).mpr ⟨⟨c,h⟩,rfl⟩⟩
    · exact ⟨(.ktavatu,false),_,(sound_complete ..).mpr ⟨⟨c,h⟩,rfl⟩⟩
  · rintro ⟨⟨k,i⟩,w,m⟩
    obtain ⟨⟨c,h⟩,_⟩ := (sound_complete ..).mp m
    cases k
    · exact ⟨c,Or.inl h⟩
    · exact ⟨c,Or.inr h⟩

def grammar : Pass Input Trace String where
  accepts := Domain
  allows := Reading
  run := run
  checked := sound_complete
  progress x := by simp only [progress, sound_complete]

theorem both (x : Input) (k : Kind) (v : Valid x k) :
    run x = [((k,false),word k false),((k,true),word k true)] := by
  have main : paths x k = [((k,false),word k false),((k,true),word k true)] := by
    simp only [paths,stem_list x k v,List.flatMap_cons,List.flatMap_nil,visible]
    rfl
  have other : ∀ l, k ≠ l → paths x l = [] := by
    intro l ne
    have nil : stems x l = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro y m
      have e := v.2.symm.trans ((stems_iff x l y).mp m).1.2
      have d := v.1.2.1
      cases k <;> cases l <;> simp_all [Kind.person]
    simp [paths,nil]
  cases k
  · simp [run,main,other .ktavatu (by decide)]
  · simp [run,main,other .kta (by decide)]

theorem bound (x : Input) : (run x).length ≤ 2 := by
  by_cases d : Domain x
  · obtain ⟨⟨k,i⟩,w,m⟩ := (progress x).mp d
    rw [both x k ((sound_complete ..).mp m).1]
    simp
  · have e : run x = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      rintro ⟨t,w⟩ h
      exact d ((progress x).mpr ⟨t,w,h⟩)
    simp [e]

/-- Even across distinct events the resulting word determines
the role of its referent and whether iṭ occurred. -/
theorem recover {x z : Input} {p q : Trace} {w : String}
    (a : (p,w) ∈ run x) (b : (q,w) ∈ run z) : p = q := by
  have e := ((sound_complete ..).mp a).2.symm.trans ((sound_complete ..).mp b).2
  rcases p with ⟨k,i⟩
  rcases q with ⟨l,j⟩
  cases k <;> cases l <;> cases i <;> cases j <;> first | rfl | contradiction

def sample : Input :=
  {time := ⟨20,15,10,⟨11,some 2⟩,[]⟩, event := 5,
   particle := {word := "apa",related := [3,5]},
   actor := 11, patient := 12, referent := 12}

theorem contrast :
    grammar.outputs sample = ["apacitā","apacāyitā"] ∧
    grammar.outputs {sample with referent := 11} = ["apacitavatī","apacāyitavatī"] := by
  have h : Common sample :=
    ⟨(Tense.past_iff _).mp rfl,by decide,rfl,rfl,by decide⟩
  change (run sample).map Prod.snd = _ ∧ (run _).map Prod.snd = _
  rw [both sample .kta ⟨h,rfl⟩,both {sample with referent := 11} .ktavatu ⟨h,rfl⟩]
  exact ⟨rfl,rfl⟩

theorem controls :
    run {sample with referent := 13} = [] ∧
    run {sample with particle := {word := "apa",related := [3]}} = [] ∧
    run {sample with particle := {word := "upa",related := [5]}} = [] ∧
    run {sample with time := {sample.time with more := [⟨18,none⟩]}} = [] ∧
    AugmentBans.run AugmentBans.honor
      ⟨boundary sample .kta,⟨["apa"],true,"ciita".toList⟩⟩ = false ∧
    AugmentBans.run AugmentBans.honor
      ⟨boundary sample .kta,⟨["apa"],false,"cāyta".toList⟩⟩ = false ∧
    Striya.grounds (nominal (result .ktavatu true) ['k']) = [] := by
  decide

end Panini.Whole.HonourAugment
