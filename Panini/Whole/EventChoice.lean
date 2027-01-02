import Panini.Certified.ActionNames
import Panini.Whole.StackSearch

/-!
# A preverb span and the competing action-noun suffixes of 3.3.48–72

Compare the grants in this passage under bhāva and the strict nonagent
naming reading of 3.3.18–19. The comparison is local. Particular grants
supply the whole set of alternatives in their context. Otherwise the
lexical ap grant precedes the sound classes, which precede general ghañ.
Thus ni + ad keeps ap alongside ṇa, ud + śri keeps ac alongside ghañ,
but ud + yu loses ordinary ap. In the dice reading of grah the lexical
ap attachment itself feeds the fixed realization. The two mad words
require the complete preverb stack. Other preceding words are external.

The lexical entry, current sounds, denotation and complete semantic
observations are supplied. For placement use the ordinary left span of
Whole.StackSearch, with candidate prādi occurrences nearest first and
their individual references, semantic frames and event links. Recover
the upasargas in word order before testing a single nominal grant.

As in Certified.ActionNouns, results retain the marked suffix. Only
stipulated words include the complete stem. In particular, the calling
root stops at hu before guṇa. This comparison omits independent grants
outside the passage (including other ghañ exceptions), special gender
formations, subsequent grades, prefix sandhi, accent and declension.
A fallback records a surviving proposal within this comparison only.

Local readings and examples in Certified.ActionNouns, including the
contrasts under 3.3.49, 60, 66, 68, 70 and 72, and Certified.ActionNames
on the strict naming alternative. Kāśikā and Nyāsa
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.68.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.70.htm
-/

namespace Panini.Whole.EventChoice
open Certified ActionNouns

structure Output where
  product : Product
  word : Option String := none
  deriving DecidableEq

def base (x : Input) (a : Affix) : Product := ⟨x.preverbs,x.sounds,a⟩

theorem result_eq (x : Input) (p : Product) (s : String) (a : Affix) :
    Result ⟨x,p⟩ s a ↔ p = ⟨x.preverbs,s,a⟩ := by
  cases p
  simp [Result]

theorem gives_eq (x : Input) (p : Product) (a : Affix) :
    Gives ⟨x,p⟩ a ↔ p = base x a := result_eq ..

/-! ## Ordinary attachments

Search once per possible suffix. If two rules support ap, the attachment
is returned once. Completeness below requires proving that no successful
local query could have a fifth suffix or a different host.
-/

def Preserved (q : Query) :=
  Gives q .ghan ∨ Gives q .ac ∨ Gives q .ap ∨ Gives q .na

def unchanged (x : Input) (test : Query → Bool) :=
  ([base x .ghan,base x .ac,base x .ap,base x .na]).filter (fun p => test ⟨x,p⟩)

theorem unchanged_iff {test : Query → Bool} {R : Query → Prop}
    (corr : ∀ q, test q = true ↔ R q) (shape : ∀ q, R q → Preserved q)
    (x : Input) (p : Product) :
    p ∈ unchanged x test ↔ R ⟨x,p⟩ := by
  simp only [unchanged,List.mem_filter, List.mem_cons,List.not_mem_nil,or_false,corr]
  exact and_iff_right_of_imp fun h => by simpa only [Preserved,gives_eq] using shape _ h

def specific (q : Query) :=
  select riceTest [.ghan] q || upwards q || select cryOrFloatTest [.ghan,.ap] q ||
  select droughtTest [.ghan,.ap] q || select balanceTest [.ghan,.ap] q ||
  select reinTest [.ghan,.ap] q || select coveringTest [.ghan,.ap] q ||
  select contemptTest [.ghan,.ap] q || select eatingTest [.ap] q ||
  select eatingNiTest [.na,.ap] q || select pierceOrMutterTest [.ap] q ||
  select noiseOrLaughterTest [.ap,.ghan] q || select restraintTest [.ap,.ghan] q ||
  select utteranceTest [.ap,.ghan] q || select luteTest [.ap,.ghan] q ||
  select bundleTest [.ap] q || select prideTest [.ap] q ||
  select herdTest [.ap] q || select conceptionTest [.ap] q

def Specific (q : Query) :=
  RiceReading q ∨ Upwards q ∨ CryOrFloatReading q ∨ DroughtReading q ∨
  BalanceReading q ∨ ReinReading q ∨ CoveringReading q ∨ ContemptReading q ∨
  EatingReading q ∨ EatingNiReading q ∨ PierceOrMutterReading q ∨
  NoiseOrLaughterReading q ∨ RestraintReading q ∨ UtteranceReading q ∨
  LuteReading q ∨ BundleReading q ∨ PrideReading q ∨ HerdReading q ∨
  ConceptionReading q

theorem specific_iff (x : Input) (p : Product) :
    p ∈ unchanged x specific ↔ Specific ⟨x,p⟩ := by
  apply unchanged_iff
  · intro q
    simp only [specific,Bool.or_eq_true,exactRice.iff_spec,exactUpwards.iff_spec,
      exactCryOrFloat.iff_spec,exactDrought.iff_spec,exactBalance.iff_spec,
      exactRein.iff_spec,exactCovering.iff_spec,exactContempt.iff_spec,
      exactEating.iff_spec,exactEatingNi.iff_spec,exactPierceOrMutter.iff_spec,
      exactNoiseOrLaughter.iff_spec,exactRestraint.iff_spec,exactUtterance.iff_spec,
      exactLute.iff_spec,exactBundle.iff_spec,exactPride.iff_spec,exactHerd.iff_spec,
      exactConception.iff_spec,Specific,or_assoc]
  · intro q h
    apply Classical.byContradiction
    intro n
    simp only [Preserved,not_or] at n
    simp only [Specific,RiceReading,Upwards,CryOrFloatReading,DroughtReading,
      BalanceReading,ReinReading,CoveringReading,ContemptReading,EatingReading,
      EatingNiReading,PierceOrMutterReading,NoiseOrLaughterReading,RestraintReading,
      UtteranceReading,LuteReading,BundleReading,PrideReading,HerdReading,
      ConceptionReading,n.1,n.2.1,n.2.2.1,n.2.2.2,and_false,or_false] at h

def lexical (x : Input) := unchanged x (select specialApTest [.ap])

theorem lexical_iff (x : Input) (p : Product) :
    p ∈ lexical x ↔ SpecialApReading ⟨x,p⟩ :=
  unchanged_iff exactSpecialAp.iff_spec (fun _ h => .inr (.inr (.inl h.2.2))) x p

def bySound (x : Input) :=
  unchanged x fun q => select acEnding [.ac] q || select apEnding [.ap] q

theorem bySound_iff (x : Input) (p : Product) :
    p ∈ bySound x ↔ AcReading ⟨x,p⟩ ∨ ApReading ⟨x,p⟩ :=
  unchanged_iff (R := fun q => AcReading q ∨ ApReading q)
    (by intro q; simp only [Bool.or_eq_true,exactAc.iff_spec,exactAp.iff_spec])
    (by
      rintro q (h|h)
      · exact .inr (.inl h.2.2)
      · exact .inr (.inr (.inl h.2.2))) x p

/-! ## Stipulations that change the host or fix a complete word -/

def call (x : Input) : List Product :=
  let p : Product := ⟨x.preverbs,coalesce x,.ap⟩
  if calling ⟨x,p⟩ then [p] else []

theorem call_iff (x : Input) (p : Product) :
    p ∈ call x ↔ CallingReading ⟨x,p⟩ := by
  unfold call
  dsimp only
  split
  · next h =>
    simp only [List.mem_singleton]
    constructor
    · rintro rfl
      exact (exactCall.iff_spec _).mp h
    · intro k
      rw [(callChange x k.2.2.1).2]
      exact (result_eq ..).mp k.2.2.2.2
  · next h =>
    refine iff_of_false (List.not_mem_nil) fun k => h ?_
    have e : p = ⟨x.preverbs,coalesce x,.ap⟩ := by
      rw [(callChange x k.2.2.1).2]
      exact (result_eq ..).mp k.2.2.2.2
    exact (exactCall.iff_spec _).mpr (e ▸ k)

def joyWords (x : Input) : List Output :=
  (["pramada","sammada"].filter fun w => joy ⟨⟨x,base x .ap⟩,w⟩).map
    fun w => ⟨base x .ap,some w⟩

theorem joy_iff (x : Input) (o : Output) :
    o ∈ joyWords x ↔ ∃ w, o.word = some w ∧ JoyReading ⟨⟨x,o.product⟩,w⟩ := by
  simp only [joyWords,List.mem_map,List.mem_filter,exactJoy.iff_spec]
  constructor
  · rintro ⟨w,⟨_,h⟩,rfl⟩
    exact ⟨w,rfl,h⟩
  · rcases o with ⟨p,v⟩
    rintro ⟨w,rfl,h⟩
    have e : p = base x .ap := (gives_eq ..).mp h.2.2.2.2.1
    subst p
    refine ⟨w,⟨?_,h⟩,rfl⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact h.2.2.2.2.2.imp And.right And.right

/-- Reuse the preverbs, host and ap of the actual lexical attachment. -/
def change (p : Product) : Output :=
  let h := String.mk (p.host.data.map fun c => if c = 'r' then 'l' else c)
  ⟨{p with host := h},some (h ++ "a")⟩

def die (x : Input) : List Output :=
  ((lexical x).map change).filter fun o =>
    stake ⟨⟨x,o.product⟩,o.word.getD ""⟩

theorem die_iff (x : Input) (o : Output) :
    o ∈ die x ↔ ∃ w, o.word = some w ∧ StakeReading ⟨⟨x,o.product⟩,w⟩ := by
  simp only [die,List.mem_filter,List.mem_map,lexical_iff,exactStake.iff_spec]
  constructor
  · rintro ⟨⟨p,_,rfl⟩,h⟩
    exact ⟨_,rfl,h⟩
  · rcases o with ⟨p,v⟩
    rintro ⟨w,rfl,h⟩
    refine ⟨⟨base x .ap,⟨h.1,.inl h.2.1,rfl,rfl,rfl⟩,?_⟩,h⟩
    have hp : p = ⟨x.preverbs,"glah",.ap⟩ := (result_eq ..).mp h.2.2.2.2.2.1
    have hw : w = "glaha" := h.2.2.2.2.2.2
    have hs : x.sounds = "grah" := h.2.2.1
    rw [hp,hw,base,hs]
    rfl

/-! ## Competition

The blocker quantifies over all results, so a proposed wrong stem or
wrong suffix cannot escape the stronger grant.
-/

def plain (ps : List Product) : List Output := ps.map fun p => ⟨p,none⟩

theorem plain_iff (ps : List Product) (o : Output) :
    o ∈ plain ps ↔ o.word = none ∧ o.product ∈ ps := by
  simp only [plain,List.mem_map]
  constructor
  · rintro ⟨p,h,rfl⟩
    exact ⟨rfl,h⟩
  · rcases o with ⟨p,w⟩
    rintro ⟨rfl,h⟩
    exact ⟨p,h,rfl⟩

def exceptions (x : Input) :=
  plain (unchanged x specific ++ call x) ++ joyWords x ++ die x

def Particular (x : Input) (o : Output) :=
  (o.word = none ∧ (Specific ⟨x,o.product⟩ ∨ CallingReading ⟨x,o.product⟩)) ∨
  ∃ w, o.word = some w ∧
    (JoyReading ⟨⟨x,o.product⟩,w⟩ ∨ StakeReading ⟨⟨x,o.product⟩,w⟩)

theorem exceptions_iff (x : Input) (o : Output) :
    o ∈ exceptions x ↔ Particular x o := by
  simp only [exceptions,List.mem_append,plain_iff,specific_iff,call_iff,joy_iff,die_iff,
    Particular,and_or_left,exists_or,or_assoc]

def prefer (ps qs : List Output) := if ps.isEmpty then qs else ps

def Prevails (P Q : Output → Prop) (o : Output) :=
  P o ∨ ((¬ ∃ t, P t) ∧ Q o)

theorem prefer_iff {ps qs : List Output} {P Q : Output → Prop}
    (hp : ∀ o, o ∈ ps ↔ P o) (hq : ∀ o, o ∈ qs ↔ Q o) (o : Output) :
    o ∈ prefer ps qs ↔ Prevails P Q o := by
  simp only [Prevails,← hp,← hq]
  cases ps with
  | nil => simp [prefer]
  | cons p ps =>
    have yes : ∃ t, t ∈ p :: ps := ⟨p,List.mem_cons_self⟩
    simp only [prefer,List.isEmpty_cons,Bool.false_eq_true,if_false,yes,not_true,
      false_and,or_false]

def permit (x : Input) :=
  let q : Query := ⟨x,base x .ghan⟩
  action q || ActionNames.nonagentGrant (.grant q)

theorem permit_iff (x : Input) : permit x = true ↔ Ordinary x := by
  simp only [permit,Bool.or_eq_true,exactAction.iff_spec,ActionNames.exactNonagent.iff_spec,
    Event,ActionNames.NonagentReading,gives_eq, and_true]
  cases e : x.meaning with
  | participant r b =>
    cases r <;> cases b <;> simp [Ordinary,e,ActionNames.Nonagent]
  | _ => simp [Ordinary,e,ActionNames.Nonagent]

def fallback (x : Input) : Output := ⟨base x .ghan,none⟩

def choose (x : Input) : List Output :=
  if permit x then
    prefer (exceptions x)
      (prefer (plain (lexical x)) (prefer (plain (bySound x)) [fallback x]))
  else []

def Chosen (x : Input) (o : Output) :=
  Ordinary x ∧ Prevails (Particular x)
    (Prevails (fun t => t.word = none ∧ SpecialApReading ⟨x,t.product⟩)
      (Prevails (fun t => t.word = none ∧ (AcReading ⟨x,t.product⟩ ∨ ApReading ⟨x,t.product⟩))
        (fun t => t.word = none ∧ Gives ⟨x,t.product⟩ .ghan))) o

theorem choose_iff (x : Input) (o : Output) :
    o ∈ choose x ↔ Chosen x o := by
  unfold choose Chosen
  split
  · next h =>
    rw [and_iff_right ((permit_iff _).mp h)]
    apply prefer_iff (exceptions_iff x)
    apply prefer_iff
    · intro t
      rw [plain_iff,lexical_iff]
    apply prefer_iff
    · intro t
      rw [plain_iff,bySound_iff]
    · rintro ⟨p,w⟩
      simp [fallback,gives_eq,and_comm]
  · next h => simp [mt (permit_iff x).mpr h]

theorem prefer_progress (ps qs : List Output) (h : qs ≠ []) : prefer ps qs ≠ [] := by
  cases ps <;> simp [prefer,h]

theorem choose_progress (x : Input) : choose x ≠ [] ↔ Ordinary x := by
  rw [← permit_iff,choose]
  split
  · next h =>
    exact iff_of_true
      (prefer_progress _ _ (prefer_progress _ _ (prefer_progress _ _ (by simp)))) h
  · next h => simp [h]

theorem displaces {x : Input} {p : Output} (h : Particular x p) (o : Output) :
    o ∈ choose x ↔ Ordinary x ∧ Particular x o := by
  have yes : ∃ t, Particular x t := ⟨p,h⟩
  simp only [choose_iff,Chosen,Prevails,yes,not_true,false_and,or_false]

/-- Even the changed hosts preserve the full verbal history. -/
theorem chosen_stack {x : Input} {o : Output} (h : Chosen x o) :
    o.product.preverbs = x.preverbs := by
  rcases h.2 with e | ⟨_,l | ⟨_,f | ⟨_,d⟩⟩⟩
  · rcases e with ⟨_,r | c⟩ | ⟨w,_,j | t⟩
    · have k := (List.mem_filter.mp ((specific_iff _ _).mpr r)).1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at k
      rcases k with k | k | k | k <;> rw [k] <;> rfl
    · exact c.2.2.2.2.1
    · exact j.2.2.2.2.1.1
    · exact t.2.2.2.2.2.1.1
  · exact l.2.2.2.1
  · exact f.2.elim (fun k => k.2.2.1) (fun k => k.2.2.1)
  · exact d.2.1

/-! ## Occurrences and word order

The solver walks away from the verb. The relational account puts
the innermost verbal particle at the right edge of the prefix list.
An external item occupies a position in the span but supplies no prefix.
-/

def spelling : Preverb → String
  | .pra => "pra" | .paraAway => "parā" | .apa => "apa" | .sam => "sam"
  | .anu => "anu" | .ava => "ava" | .nis => "nis" | .dus => "dus" | .vi => "vi"
  | .aa => "ā" | .ni => "ni" | .adhi => "adhi" | .api => "api" | .ati => "ati"
  | .su => "su" | .ud => "ud" | .abhi => "abhi" | .prati => "prati"
  | .pari => "pari" | .upa => "upa"

structure Left where
  item : Preverb
  related : List Nat
  frame : Batch.B017.Frame := .other
  reference : Certified.Particles.Reference := .nonSubstantial

def token (l : Left) : Stack.Token :=
  ⟨spelling l.item,l.frame,l.reference,l.related⟩

structure Site where
  event : Certified.Particles.Action
  sounds : String
  left : List Left := []
  sense : Meaning := .action
  facts : List Feature := []

def entry : Certified.Particles.Root → String
  | .krn => "kṛñ" | .bhu => "bhū" | .as => "as" | .vad => "vad" | .other s => s

def read (s : Site) (ps : List Preverb) : Input :=
  ⟨entry s.event.root,s.sounds,ps,s.sense,s.facts⟩

def collect (ls : List Left) (vs : List Bool) :=
  (((ls.zip vs).filter Prod.snd).map (fun p => p.1.item)).reverse

def Covers : List Left → List Bool → List Preverb → Prop
  | [], [], ps => ps = []
  | l :: ls, true :: vs, ps => ∃ outer, Covers ls vs outer ∧ ps = outer ++ [l.item]
  | _ :: ls, false :: vs, ps => Covers ls vs ps
  | _, _, _ => False

theorem covers_iff (a : Certified.Particles.Action) (ls : List Left)
    (vs : List Bool) (ps : List Preverb) (h : Stack.Suits a true (ls.map token) vs) :
    Covers ls vs ps ↔ ps = collect ls vs := by
  induction ls generalizing vs ps with
  | nil => cases vs <;> simp_all [Covers,collect,Stack.Suits]
  | cons l ls ih =>
    cases vs with
    | nil => simp [Stack.Suits] at h
    | cons v vs =>
      have tail := h.2
      cases v <;> simp [Covers,ih vs _ tail,collect]

def Span (s : Site) (ps : List Preverb) :=
  ∃ vs, Stack.Valid .ordinary s.event true (s.left.map token) vs ∧ Covers s.left vs ps

def stacks (s : Site) :=
  (Stack.solve .ordinary s.event true (s.left.map token)).map (collect s.left)

theorem stacks_iff (s : Site) (ps : List Preverb) :
    ps ∈ stacks s ↔ Span s ps := by
  simp only [stacks,List.mem_map,Stack.exact,Span]
  exact exists_congr fun vs => and_congr_right fun h =>
    eq_comm.trans (covers_iff s.event s.left vs ps h.1).symm

def run (s : Site) := (stacks s).flatMap fun ps => choose (read s ps)

def Derives (s : Site) (o : Output) :=
  Span s o.product.preverbs ∧ Chosen (read s o.product.preverbs) o

-- connects: Panini.Whole.StackSearch | Panini.Certified.ActionNouns | sound_complete | Only a valid span supplies the word-ordered preverbs for specific grants, fixed stems and the surviving default.
theorem sound_complete (s : Site) (o : Output) :
    o ∈ run s ↔ Derives s o := by
  simp only [run,List.mem_flatMap,stacks_iff,choose_iff,Derives]
  constructor
  · rintro ⟨ps,h,k⟩
    have e : o.product.preverbs = ps := chosen_stack k
    rw [e]
    exact ⟨h,k⟩
  · exact fun ⟨h,k⟩ => ⟨_,h,k⟩

theorem progress (s : Site) :
    (∃ o, o ∈ run s) ↔ (∃ ps, Span s ps) ∧
      (s.sense = .action ∨ ∃ r, s.sense = .participant r true ∧ r ≠ .agent) := by
  constructor
  · rintro ⟨o,h⟩
    obtain ⟨u,g,_⟩ := (sound_complete s o).mp h
    exact ⟨⟨_,u⟩,g⟩
  · rintro ⟨⟨ps,u⟩,g⟩
    obtain ⟨o,h⟩ := List.exists_mem_of_ne_nil _ ((choose_progress (read s ps)).mpr g)
    exact ⟨o,List.mem_flatMap.mpr ⟨ps,(stacks_iff _ _).mpr u,h⟩⟩

/-! ## Inverting the ni + ad option

Ṇa identifies the root and the innermost verbal particle. In particular,
the ap companion also has the independent prefixed-ad licence, even
when the two grants overlap in a longer history.
-/

theorem na_iff (x : Input) (o : Output) (e : o.product.affix = .na) :
    Chosen x o ↔ Ordinary x ∧ o.word = none ∧ x.key = "ad" ∧
      With x .ni ∧ Gives ⟨x,o.product⟩ .na := by
  have g : ¬ Gives ⟨x,o.product⟩ .ghan := by simp [Gives,Result,e]
  have a : ¬ Gives ⟨x,o.product⟩ .ac := by simp [Gives,Result,e]
  have p : ¬ Gives ⟨x,o.product⟩ .ap := by simp [Gives,Result,e]
  have u (w) : ¬ Result ⟨x,o.product⟩ w .ap := by simp [Result,e]
  simp only [Chosen,Prevails,Particular,Specific,RiceReading,Upwards,CryOrFloatReading,
    DroughtReading,BalanceReading,ReinReading,CoveringReading,ContemptReading,EatingReading,
    EatingNiReading,PierceOrMutterReading,NoiseOrLaughterReading,RestraintReading,
    UtteranceReading,LuteReading,BundleReading,PrideReading,HerdReading,ConceptionReading,
    CallingReading,JoyReading,StakeReading,SpecialApReading,AcReading,ApReading,
    g,a,p,u,and_false,false_and,or_false,false_or,exists_false]
  exact ⟨fun ⟨h,n,_,k,b,t⟩ => ⟨h,n,k,b,t⟩,fun ⟨h,n,k,b,t⟩ => ⟨h,n,h,k,b,t⟩⟩

theorem companion {s : Site} {o : Output} (h : o ∈ run s) (e : o.product.affix = .na) :
    {o with product.affix := .ap} ∈ run s := by
  obtain ⟨u,c⟩ := (sound_complete ..).mp h
  let x := read s o.product.preverbs
  obtain ⟨d,n,k,j,b⟩ := (na_iff x o e).mp c
  refine (sound_complete ..).mpr ⟨u,d,.inl (.inl ⟨n,.inl ?_⟩)⟩
  have bare : x.preverbs ≠ [] := by
    obtain ⟨ps,hp⟩ := j
    simp [hp]
  have ad : EatingReading ⟨x,{o.product with affix := .ap}⟩ :=
    ⟨d,k,bare,b.1,b.2.1,rfl⟩
  change Specific ⟨x,{o.product with affix := .ap}⟩
  simp only [Specific,ad,true_or,or_true]

/-! ## Contrasts on the completed search -/

private def linked (p : Preverb) : Left := {item := p,related := [1]}
private def detached (p : Preverb) : Left := {item := p,related := [2]}

private def sample (r : String) (ls : List Left := []) (fs : List Feature := []) : Site :=
  {event := ⟨1,.other r,false⟩,sounds := r,left := ls,facts := fs}

private def letters (s : Site) := (run s).map fun o => o.product.affix

theorem eatingContrast :
    letters (sample "ad" [linked .ni]) = [.ap,.na] ∧
    letters (sample "ad" [linked .vi,linked .ni]) = [.ap] ∧
    letters (sample "ad" [detached .ni]) = [.ghan] ∧
    letters (sample "ad" [detached .vi,linked .ni]) = [] := by decide

theorem joyContrast :
    run (sample "mad" [linked .sam,detached .pra] [.joy]) =
      [⟨⟨[.sam],"mad",.ap⟩,some "sammada"⟩] ∧
    run (sample "mad" [linked .sam,linked .pra] [.joy]) =
      [⟨⟨[.pra,.sam],"mad",.ghan⟩,none⟩] ∧
    letters (sample "mad") = [.ap] := by decide

theorem upwardsContrast :
    letters (sample "śri" [linked .ud,linked .sam]) = [.ghan,.ac] ∧
    letters (sample "yu" [linked .ud]) = [.ghan] ∧
    letters (sample "yu") = [.ap] ∧
    letters (sample "plu" [linked .aa]) = [.ghan,.ap] := by decide

private def grain (k : String) (p : Preverb) (f : Feature) : Site :=
  {sample k [linked p] [f] with sounds := "vṛ",sense := .participant .object true}

theorem riceContrast :
    letters (grain "vṛṅ" .ni .wildRice) = [.ghan] ∧
    letters (grain "vṛñ" .ni .grain) = [.ap] ∧
    letters (grain "vṛñ" .pra .wrap) = [.ghan,.ap] ∧
    letters (grain "vṛṅ" .pra .wrap) = [.ap] := by decide

private def stakeSite : Site := {sample "grah" [] [.dice] with sense := .participant .object true}
private def invitational : Site := {sample "hveñ" [linked .upa] with sounds := "hvā"}

theorem changedHosts :
    run stakeSite = [⟨⟨[],"glah",.ap⟩,some "glaha"⟩] ∧
    run {stakeSite with facts := []} = [⟨⟨[],"grah",.ap⟩,none⟩] ∧
    run invitational = [⟨⟨[.upa],"hu",.ap⟩,none⟩] ∧
    run {invitational with sounds := "hve"} = run invitational := by decide

theorem lexicalContrast :
    letters (sample "jap") = [.ap] ∧
    letters (sample "has") = [.ghan,.ap] ∧
    letters (sample "yam" [linked .vi]) = [.ghan,.ap] ∧
    letters (sample "yam" [linked .pra]) = [.ghan] := by decide

theorem semanticContrast :
    letters (sample "paṇ" [] [.measure,.handful,.tied,.forTrade]) = [.ap] ∧
    letters (sample "paṇ" [] [.measure,.handful,.forTrade]) = [.ghan] ∧
    letters (sample "aj" [linked .ud] [.animals,.driving]) = [.ap] ∧
    letters (sample "aj" [linked .sam] [.animals,.driving]) = [.ghan] := by decide

private def contempt : Site :=
  {event := ⟨1,.bhu,false⟩,sounds := "bhū",left := [linked .pari],facts := [.disrespect]}

theorem namingContrast :
    letters contempt = [.ghan,.ap] ∧
    letters {contempt with facts := []} = [.ap] ∧
    letters {contempt with sense := .participant .agent true} = [] ∧
    letters {contempt with sense := .participant .object false} = [] := by decide

end Panini.Whole.EventChoice
