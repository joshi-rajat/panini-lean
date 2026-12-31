import Panini.Whole.VowelScope
import Panini.Whole.GerundStem
import Panini.Whole.YuVuStem
import Panini.Whole.Residual
import Panini.Whole.Address
import Panini.Whole.Attachment
import Panini.Whole.StriyaSlot
import Panini.Certified.RootFormation
import Panini.Certified.AugmentChoices
import Panini.Certified.StemChanges
import Panini.Derivation.AgentNouns

/-!
# The i in janitā after the loss of ṇi

Kāśikā at 6.4.53 cites janitā in a mantra (ṚV 10.82.3) and contrasts
janayitā. At 6.4.54 the examples śamitaḥ and śamayitaḥ are **vocatives**,
the first in sacrificial action (TS 6.3.10.1). Our śamitā and śamayitā
are predictions in the same masculine nominative cell as the jan pair.
The two conditions are independent. Nyāsa on 53 identifies tṛc and
separates the shortening from the loss. See also janayati and śamayati
under 92. The target of the special deletions is the causative vowel.
The i augment remains with the t of the agent suffix in every branch.

* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/04/
* https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.53.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.92.htm
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.133.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.35.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.78.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.94.htm

Scope is one unprefixed causative under the RootFormation analysis of
inducement. The graph is an input analysis, including for the examples.
It does not claim to reconstruct the participants of either Vedic passage.
Use the two lexical mit entries at their long grade before shortening.
Only the tṛc reading of the ordinary agent pair, no separate iṭ ban,
other Vedic options, competing kṛts, homonymous simple roots, address,
accent or external junction. Residual content follows prior expression
of roles. Output is unaccented SLP1 at pause. Failures concern this path.

VowelScope supplies the marked tṛc analysis, extending its direct kṛ/hṛ
contact to an augmented suffix on a derived root. GerundStem supplies
the mit site only. No lyap, śatṛ of PartNasal or aorist of AoristWitness.
All scans are on finite lists. A single causative test, grant, augment,
two lexical probes and at most one regular contact precede a single
nominal cell. The bound below includes the entire final n operation.
-/

namespace Panini.Whole.KinNasal
open Batch Certified Derivation
open StemChanges (Text NiSite)

inductive Root where | jan | sham
  deriving DecidableEq

inductive Register where | mantra | other
  deriving DecidableEq

inductive Activity where | sacrifice | other
  deriving DecidableEq

structure Input where
  root : Root
  register : Register
  activity : Activity
  instigator : Nat
  actors : List Nat
  prompts : List (Nat × Nat)
  dependencies : List (Nat × Nat) := []
  role : KrtFormation.Role := .agent
  content : List CaseOptions.Content := [.stem,.gender,.number]
  count : Nat := 1

def Root.key : Root → String
  | .jan => "jan"
  | .sham => "śam"

def Root.base : Root → Text
  | .jan => ['j','a','n']
  | .sham => ['S','a','m']

def Induced (i : Input) :=
  ∃ a, (i.instigator,a) ∈ i.prompts ∧ a ∈ i.actors ∧ ∀ y, (a,y) ∉ i.dependencies

def Domain (i : Input) :=
  Induced i ∧ i.role = .agent ∧ Residual.Intrinsic i.content ∧ i.count = 1

def Special (i : Input) :=
  (i.root = .jan ∧ i.register = .mantra) ∨
  (i.root = .sham ∧ i.activity = .sacrifice)

def situation (i : Input) : RootFormation.Causing :=
  ⟨i.root.key,.root,i.actors,i.dependencies,i.prompts,some i.instigator⟩

def verbal (r : Root) : RootFormation.Complex := ⟨r.key,[.localAffix .nic]⟩

def request (i : Input) : KrtFormation.Query :=
  let x : KrtFormation.Input :=
    {key := (verbal i.root).base ++ "+ṇic", gender := .m, vedic := i.register == .mantra,
     meaning := if i.activity = .sacrifice then .sacrifice else .unspecified}
  ⟨x,KrtFormation.assemble x i.role "tṛc"⟩

def granted (i : Input) :=
  RootFormation.run RootFormation.cause ⟨situation i,.add i.root.key .nic⟩ &&
  RootFormation.run RootFormation.giveStatus ⟨verbal i.root,.dhatu (verbal i.root)⟩ &&
  KrtFormation.run KrtFormation.agents (request i)

-- connects: Panini.Certified.RootFormation | Panini.Certified.KrtFormation | granted_iff | The instigator must prompt an independent inner actor before the derived verbal unit can grant agentive tṛc.
theorem granted_iff (i : Input) : granted i = true ↔ Induced i ∧ i.role = .agent := by
  have d : RootFormation.run RootFormation.giveStatus
      ⟨verbal i.root,.dhatu (verbal i.root)⟩ = true :=
    (RootFormation.exactRoot.iff_spec _).mpr ⟨⟨[],.nic,rfl⟩,rfl⟩
  have a : KrtFormation.run KrtFormation.agents (request i) = true ↔ i.role = .agent := by
    rw [KrtFormation.exactAgents.iff_spec]
    simp [request,KrtFormation.Parses,KrtFormation.assemble]
  rw [granted,Bool.and_eq_true,Bool.and_eq_true,and_iff_left d,a,
    RootFormation.exactCause.iff_spec]
  simp only [RootFormation.causeSpec,situation,true_and,and_true,Option.some.injEq]
  apply and_congr_left'
  exact ⟨by rintro ⟨_,x,h,rfl,p,q⟩; exact ⟨x,h,p,q⟩,
    by rintro ⟨x,h,p,q⟩; exact ⟨_,x,h,rfl,p,q⟩⟩

/-! Keep the grade before ṇi distinct from the subsequent grade of ṇi. -/

def prior : Root → GerundStem.Base
  | .jan => {front := [.p .j],penult := .aa,last := .n,root := .jan,mit := true}
  | .sham => {front := [.p .«ś»],penult := .aa,last := .m,root := .sham,mit := true}

def radical (r : Root) : Text :=
  let n := prior r
  if StemElisions.cause (GerundStem.shortening n n.current.text)
  then n.current.text else n.old.text

theorem radical_eq (r : Root) : radical r = r.base := by
  have s : StemElisions.Cause (GerundStem.shortening (prior r) (prior r).current.text) := by
    cases r <;> exact ⟨⟨rfl,rfl⟩,.inl ⟨.inr rfl,rfl⟩⟩
  simp only [radical,StemElisions.exactCause.iff_spec,s,if_true]
  cases r <;> rfl

def trc := VowelScope.suffix .trc

theorem analysis : trc.cls = .ardha ∧ trc.text = ['t','f'] ∧ trc.marks = [] := by
  have p := VowelScope.parsed .trc
  have c : Absolutives.assigns (VowelScope.designation .trc) .ardhadhatuka = true :=
    (Absolutives.exactRemainder.iff_spec _).mpr ⟨rfl,rfl,by decide,rfl⟩
  have b : VowelScope.body .trc = [.t,.«ṛ»] := congrArg Prod.fst p
  have m : VowelScope.marks .trc = [.c] := congrArg Prod.snd p
  simp [trc,VowelScope.suffix,c,b,m,B175.code]

def offer (r : Root) : AugmentChoices.Query :=
  {root := String.mk (radical r ++ ['i']), onset := trc.text.headD ' ',
   tail := trc.text.tail, category := if trc.cls = .ardha then .ardha else .other,
   out := 'i' :: trc.text}

def ending (r : Root) : StemChanges.Affix :=
  let it := AugmentChoices.defaultRun (offer r)
  {tag := .trc, sounds := if it then (offer r).out else trc.text,
   marks := (VowelScope.marks .trc).map B175.code, secondary := trc.cls == .ardha, it}

def augmented : StemChanges.Affix :=
  {tag := .trc,sounds := ['i','t','f'],marks := ['c'],secondary := true,it := true}

-- connects: Panini.Whole.VowelScope | Panini.Certified.AugmentChoices | ending_eq | Parsed t heads an ārdhadhātuka, so the vowel next to causative i is supplied by the augment.
theorem ending_eq (r : Root) : ending r = augmented := by
  have i : AugmentChoices.defaultRun (offer r) = true := by
    apply (AugmentChoices.exactDefault.iff_spec _).mpr
    simp [AugmentChoices.DefaultIt,AugmentChoices.Site,AugmentChoices.Short,
      offer,analysis.1,analysis.2.1,AugmentChoices.Val] <;> decide
  simp only [ending,i,if_true,offer,analysis.1,analysis.2.1]
  rfl

def site (i : Input) : NiSite :=
  {before := radical i.root, source := (prior i.root).source,
   following := ending i.root, root := (prior i.root).root,
   mantra := i.register == .mantra, sacrifice := i.activity == .sacrifice,
   out := radical i.root ++ (ending i.root).sounds}

/-- Project the original executable from a certificate, including when
its definition is private to the module that proved it. -/
private def test {n : String} {f : NiSite → Bool} {P : NiSite → Prop}
    (_ : RuleExact n f P) := f

def omits (i : Input) :=
  test StemChanges.exactBegetter (site i) || test StemChanges.exactPriest (site i)

theorem general_blocked (i : Input) (w : Text) :
    test StemChanges.exactNi {(site i) with out := w} = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have n := ((StemChanges.exactNi.iff_spec {(site i) with out := w}).mp h).2.1
  simp [site,ending_eq,augmented] at n

-- connects: Panini.Certified.AugmentChoices | Panini.Certified.StemChanges | omits_iff | The same augmented tṛc that excludes ordinary deletion permits the two independently conditioned exceptions.
-- connects: Panini.Whole.GerundStem | Panini.Certified.StemChanges | omits_iff | The shared mit site supplies the short pre-ṇi base to the tṛc exceptions without borrowing any lyap effect.
theorem omits_iff (i : Input) : omits i = true ↔ Special i := by
  rw [omits,Bool.or_eq_true]
  refine Iff.trans (or_congr (StemChanges.exactBegetter.iff_spec _)
    (StemChanges.exactPriest.iff_spec _)) ?_
  cases h : i.root <;>
    simp [StemChanges.Begetter,StemChanges.Priest,StemChanges.Ni,site,ending_eq,
      radical_eq,prior,Root.base,augmented,Special,h]

/-! At a retained ṇi the same iṭ supplies the second vowel of the contact. -/

def grade (x : NiSite) : VerbAlternation.Site :=
  {left := x.before, trial := 'i', right := [],
   a := {trc with text := x.following.sounds},
   out := x.before ++ B175.guna 'i'}

def expansion := [Sandhi.basic .a,Sandhi.basic .y]

def regular (x : NiSite) : Text :=
  let g := grade x
  let b := x.following.sounds
  if VerbAlternation.regularRun g &&
      Sandhi.beforeVowel Sandhi.ec (YuVuStem.window g.out b expansion)
  then g.out.dropLast ++ YuVuStem.write expansion ++ b
  else []

theorem grade_ok (i : Input) : VerbAlternation.regularRun (grade (site i)) = true := by
  apply (VerbAlternation.exactRegular.iff_spec _).mpr
  refine ⟨?_,rfl,['e'],.inl ⟨.inl rfl,rfl⟩,rfl⟩
  simp [VerbAlternation.Free,VerbAlternation.Verbal,grade,analysis.1,analysis.2.2]

theorem contact (b : Text) :
    Sandhi.beforeVowel Sandhi.ec
      (YuVuStem.window (b ++ ['e']) augmented.sounds expansion) = true := by
  rw [Sandhi.exactExpansion.iff_spec]
  have e : (b ++ ['e']).getLast? = some 'e' := by simp
  simp only [YuVuStem.window,e]
  exact ⟨rfl,.inl (by decide),.e,expansion,rfl,by decide,rfl⟩

-- connects: Panini.Certified.VerbAlternation | Panini.Whole.YuVuStem | retained_eq | The final guṇa e and the onset of iṭ-bearing tṛc feed the ec contact on the regular path.
theorem retained_eq (i : Input) :
    regular (site i) = i.root.base ++ ['a','y','i','t','f'] := by
  have g : (grade (site i)).out = i.root.base ++ ['e'] := by
    simp only [grade,site,radical_eq]
    rfl
  have f : (site i).following = augmented := ending_eq _
  have d : (i.root.base ++ ['e']).dropLast = i.root.base := by simp
  simp only [regular,grade_ok,g,f,contact,Bool.and_self,if_true,d,List.append_assoc]
  rfl

theorem no_bare_contact (b w : Text) :
    ¬ YuVuStem.Contact (b ++ ['e']) trc.text w := by
  rw [YuVuStem.contact_iff,analysis.2.1]
  exact fun h => Bool.false_ne_true h.1

inductive Route where | loss | retained
  deriving DecidableEq

def Chosen (i : Input) : Route → Prop
  | .loss => Special i
  | .retained => ¬ Special i

def front (r : Root) : Route → Text
  | .loss => r.base ++ ['i']
  | .retained => r.base ++ ['a','y','i']

def stem (r : Root) (k : Route) := front r k ++ ['t','f']
def word (r : Root) (k : Route) := String.mk (front r k ++ ['t','A'])

def winner (i : Input) : Route × Text :=
  if omits i then (.loss,(site i).out) else (.retained,regular (site i))

theorem priority (i : Input) (k : Route) (s : Text) :
    winner i = (k,s) ↔ Chosen i k ∧ s = stem i.root k := by
  have e : (site i).out = stem i.root .loss := by
    simp [site,radical_eq,ending_eq,augmented,stem,front]
  have a : regular (site i) = stem i.root .retained := by
    simp [retained_eq,stem,front]
  by_cases h : Special i <;> cases k <;>
    simp [winner,omits_iff,h,e,a,Chosen] <;> exact eq_comm

def inflect (i : Input) (s : Text) :=
  if Residual.plain i.content .sg && Nominal.acceptsNumber .nom i.count .sg &&
      (Striya.ending ⟨String.mk s,.stem⟩ .nom .sg).any Address.strip
  then AgentNouns.nNominal s true else []

-- connects: Panini.Whole.Residual | Panini.Derivation.AgentNouns | nominative | Only intrinsic content reaches the plain singular su path through anaṅ, length and final loss.
theorem nominative (i : Input) (k : Route) (w : String) :
    w ∈ inflect i (stem i.root k) ↔
      Residual.Intrinsic i.content ∧ i.count = 1 ∧ w = word i.root k := by
  have h (s : Text) : (Striya.ending ⟨String.mk s,.stem⟩ .nom .sg).any Address.strip = true := by
    rw [Striya.once _ _ _ (.inl rfl)]
    exact (Address.stripped _).mpr rfl
  simp only [inflect,List.mem_ite_nil_right,h,Bool.and_eq_true,and_true,Residual.plain_iff,
    Nominal.number_iff,Nominal.Numbered,stem,(AgentNouns.n_endings _).1,
    List.mem_singleton,word,and_assoc]

abbrev Trace := Route × Text

def run (i : Input) : List (Trace × String) :=
  if granted i then
    let t := winner i
    (inflect i t.2).map fun w => (t,w)
  else []

def Path (i : Input) (t : Trace) (w : String) :=
  Domain i ∧ Chosen i t.1 ∧ t.2 = stem i.root t.1 ∧ w = word i.root t.1

-- connects: Panini.Certified.KrtFormation | Panini.Certified.StemChanges | run_iff | A derived agent grant feeds a single prioritized ṇi history with the independently computed augmented suffix.
-- connects: Panini.Certified.StemChanges | Panini.Derivation.AgentNouns | run_iff | Both surviving and deleted ṇi paths transmit their different pre-t material into the same masculine nominative operation.
theorem run_iff (i : Input) (t : Trace) (w : String) :
    (t,w) ∈ run i ↔ Path i t w := by
  rcases t with ⟨k,b⟩
  simp only [run,List.mem_ite_nil_right,granted_iff,List.mem_map,Prod.mk.injEq,
    exists_eq_right,Path,Domain]
  constructor
  · rintro ⟨⟨d,r⟩,_,h,e,rfl⟩
    obtain ⟨c,rfl⟩ := (priority ..).mp e
    rw [e] at h
    obtain ⟨a,n,z⟩ := (nominative ..).mp h
    exact ⟨⟨d,r,a,n⟩,c,rfl,z⟩
  · rintro ⟨⟨d,r,a,n⟩,c,rfl,z⟩
    have e := (priority i k _).mpr ⟨c,rfl⟩
    refine ⟨⟨d,r⟩,w,?_,e,rfl⟩
    rw [e]
    exact (nominative ..).mpr ⟨a,n,z⟩

theorem possible (i : Input) : ∃ k, Chosen i k := by
  by_cases h : Special i
  · exact ⟨.loss,h⟩
  · exact ⟨.retained,h⟩

def grammar : Pass Input Trace String where
  accepts := Domain
  allows := Path
  run := run
  checked := run_iff
  progress i := by
    obtain ⟨k,h⟩ := possible i
    exact ⟨fun d => ⟨(k,stem i.root k),word i.root k,d,h,rfl,rfl⟩,fun ⟨_,_,p⟩ => p.1⟩

def Reading (i : Input) (w : String) :=
  Domain i ∧ ((Special i ∧ w = word i.root .loss) ∨
              (¬ Special i ∧ w = word i.root .retained))

-- connects: Panini.Whole.VowelScope | Panini.Derivation.AgentNouns | derive_iff | The marker-free trc suffix gains i and reaches the an-stem nominative with ay precisely off the two exceptional readings.
theorem derive_iff (i : Input) (w : String) :
    w ∈ grammar.outputs i ↔ Reading i w := by
  rw [Pass.realizes]
  change (∃ t, Path i t w) ↔ _
  constructor
  · rintro ⟨⟨k,_⟩,d,h,_,z⟩
    cases k
    · exact ⟨d,.inl ⟨h,z⟩⟩
    · exact ⟨d,.inr ⟨h,z⟩⟩
  · rintro ⟨d,⟨h,z⟩|⟨h,z⟩⟩
    · exact ⟨(.loss,stem i.root .loss),d,h,rfl,z⟩
    · exact ⟨(.retained,stem i.root .retained),d,h,rfl,z⟩

theorem progress (i : Input) : Domain i ↔ ∃ w, w ∈ grammar.outputs i := by
  change grammar.accepts i ↔ _
  rw [grammar.progress]
  simp only [Pass.realizes]
  exact exists_comm

theorem bound (i : Input) : (run i).length ≤ 1 := by
  obtain ⟨k,h⟩ := possible i
  have e := (priority i k _).mpr ⟨h,rfl⟩
  simp only [run,e,inflect,stem,(AgentNouns.n_endings _).1]
  split
  · split <;> simp
  · decide

theorem distinguish (r : Root) : word r .loss ≠ word r .retained := by
  cases r <;> decide

theorem loss_iff (i : Input) :
    word i.root .loss ∈ grammar.outputs i ↔ Domain i ∧ Special i := by
  simp [derive_iff,Reading,distinguish]

theorem retained_iff (i : Input) :
    word i.root .retained ∈ grammar.outputs i ↔ Domain i ∧ ¬ Special i := by
  simp [derive_iff,Reading,Ne.symm (distinguish i.root)]

def exampleOf (r : Root) (m : Register) (a : Activity) : Input :=
  {root := r, register := m, activity := a, instigator := 1, actors := [2], prompts := [(1,2)]}

theorem contrasts :
    grammar.outputs (exampleOf .jan .mantra .other) = ["janitA"] ∧
    grammar.outputs (exampleOf .jan .other .sacrifice) = ["janayitA"] ∧
    grammar.outputs (exampleOf .sham .other .sacrifice) = ["SamitA"] ∧
    grammar.outputs (exampleOf .sham .mantra .other) = ["SamayitA"] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem controls :
    let i := exampleOf .jan .mantra .sacrifice
    run {i with dependencies := [(2,3)]} = [] ∧
    run {i with role := .object} = [] ∧
    run {i with content := [.address]} = [] ∧
    run {i with count := 2} = [] ∧
    "janayitA" ∉ grammar.outputs i ∧ "jantA" ∉ grammar.outputs i := by
  exact ⟨rfl,rfl,rfl,rfl,by decide,by decide⟩

end Panini.Whole.KinNasal
