import Panini.Whole.AffixScope
import Panini.Whole.VoicePrefix
import Panini.Certified.ItMarkers
import Panini.Certified.RootChanges
import Panini.Certified.Sibilants
import Panini.Derivation.VerbalReplacements

/-!
# Two consequences of the origin of desiderative gam

VerbalReplacements.wish_eq supplies the series of study and gives the
third person. Here we compute the series from the ṅ of the *old* entry,
test the *new* gam for obligatory iṭ, and pass the lengthened host to
CopyStem before reducing the copy. An erased marker would affect both the
ending and the internal onset. Erasing only the lexical provenance affects
length even with the same unaugmented suffix.

Ordinary agentive laṭ, single adhi, simple iṅ, synthetic wish, one
controller and at most one associate. Assume ordinary aniṭ in the absence
of the 7.2.58 override, marker-free sa, thematic śap and internal saṃhitā.
No other voice grounds, inner ṇic, accent, Vedic exceptions or external
contact. Controls with evidence erased are counterfactuals only.

Kāśikā 2.4.48 gives the three third-person words. Nyāsa and Bālamanoramā
connect the original marker to 1.3.62 and the absence of iṭ. The other
six cells are predictions. Follow the same-word reading at 7.2.58 and
the iṅ restriction and order before doubling at 6.4.16.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.48.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.3.62.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.58.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.62.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.4.79.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.24.htm
-/

namespace Panini.Whole.StudySan
open Batch Certified Grammar Derivation
open B126 (Phone Form)

structure Input where
  actor : Personal.Party
  desirer : Nat
  pronoun : Option B018.Associate := none
  root : RootChanges.Root := .iNg
  preverbs : List String := ["adhi"]
  causative : Bool := false
  role : RootFormation.Relation := .object
  sense : RootFormation.PredicateKind := .want

def wish (x : Input) : RootFormation.Context :=
  {word := "i",unit := .root,agent := x.desirer,innerAgent := x.actor.id,
   relation := x.role,predicate := x.sense}

def granted (x : Input) :=
  RootFormation.run RootFormation.desire ⟨wish x,.add (wish x).word .san⟩

def site (x : Input) : RootChanges.Query :=
  {root := x.root,ardha := AffixScope.secondary .wish,edit := .gam,
   first := if x.causative then .nic else if granted x then .san else .other,
   following := if x.causative && granted x then [.san] else []}

def admitSite (x : Input) :=
  x.preverbs == ["adhi"] && RootChanges.study .san (site x)

def Eligible (x : Input) :=
  x.preverbs = ["adhi"] ∧ x.root = .iNg ∧ x.causative = false ∧
  x.sense = .want ∧ x.desirer = x.actor.id ∧ x.role = .object

-- connects: Panini.Whole.AffixScope | Panini.Certified.RootChanges | site_iff | Only the intended directly adjacent wish suffix exposes iṅ to the gam edit.
theorem site_iff (x : Input) : admitSite x = true ↔ Eligible x := by
  have g : granted x = true ↔
      x.sense = .want ∧ x.desirer = x.actor.id ∧ x.role = .object := by
    simp [granted,RootFormation.exactDesire.iff_spec,RootFormation.verbalWish,
      RootFormation.OptionOf,wish]
  rw [admitSite,Bool.and_eq_true,beq_iff_eq,RootChanges.exactStudySan.iff_spec,
    RootChanges.studySan,Eligible,← g]
  cases h : x.causative <;> cases k : granted x <;>
    simp [site,AffixScope.class_iff,h,k]

/- Carry the teaching marker through san. The default is tested after
inheritance at the specific personal slot. -/
def signal (marked : Bool) : ItMarkers.RootSelection :=
  ⟨B008.analyse .root (B008.oral .i ::
    if marked then [.c (.stop .velar .nasal)] else []),⟨.series,.atmanepada⟩⟩

def prior (m : Bool) : RemainingVoices.Record :=
  {occurrence := 0, facts := if m then [.itMarker .«ṅ»] else [],
   grounds := if ItMarkers.inherent (signal m) then [⟨0,0,.atmane,[.itMarker .«ṅ»]⟩]
              else []}

def inherited (m : Bool) (a : Personal.Agreement) :=
  RemainingVoices.copySan ⟨prior m,.san,SanVoice.test a .atmane⟩

open RemainingVoices in
-- connects: Panini.Certified.ItMarkers | Panini.Certified.RemainingVoices | inherited_iff | The surviving ṅ marker of iṅ supplies the prior grant at every slot, even though gam bears no such marker.
theorem inherited_iff (m : Bool) (a : Personal.Agreement) :
    inherited m a = true ↔ m = true := by
  have h : ItMarkers.inherent (signal m) = m := by
    apply Bool.eq_iff_iff.mpr
    rw [ItMarkers.exactInherent.iff_spec]
    cases m <;> simp [ItMarkers.inherentSpec,signal,B008.analyse,B008.scan,
      B008.oral,B008.slot,B008.mark,B008.Domain.inflection,ItMarkers.middle]
  rw [inherited,exactInherit.iff_spec,copySpec]
  simp only [prior,h,SanVoice.allowsM,true_and,and_true]
  cases m
  · simp [valid]
  · refine iff_of_true ⟨⟨0,0,.atmane,[.itMarker .«ṅ»]⟩,?_⟩ rfl
    simp [valid,supported,survives]

def series (m : Bool) (a : Personal.Agreement) :=
  SanVoice.choose a (SanVoice.later 0 (inherited m a) false false)

theorem series_eq (m : Bool) (a : Personal.Agreement) :
    series m a = if m then .atmane else .parasmai := by
  cases m <;> simp [series,SanVoice.choose,SanVoice.later_default,inherited_iff]

def augment (e : RootChanges.Edit) (p : B018.Pada) : AugmentChoices.Query :=
  {AffixScope.offer (if e == .gam then "gam" else "") (AffixScope.secondary .wish)
    ['i','s','a'] with pada := if p == .atmane then .atma else .para}

def insert (e : RootChanges.Edit) (m : Bool) (a : Personal.Agreement) :=
  AugmentChoices.gamSRun (augment e (series m a))

-- connects: Panini.Whole.SanVoice | Panini.Certified.AugmentChoices | insert_iff | The inherited middle in the same word deprives the new gam of the positive iṭ override.
theorem insert_iff (e : RootChanges.Edit) (m : Bool) (a : Personal.Agreement) :
    insert e m a = true ↔ e = .gam ∧ m = false := by
  rw [insert,AugmentChoices.exactGamS.iff_spec,series_eq]
  have atSite (p : B018.Pada) : AugmentChoices.SSite (augment e p) :=
    (AugmentChoices.sSite_iff _).mp rfl
  rw [AugmentChoices.GamS,and_iff_right (atSite _)]
  cases m <;> simp [AugmentChoices.Short,
    AugmentChoices.body,augment,AffixScope.offer]

def growth (origin it : Bool) : StemLength.Verbal :=
  {stem := ⟨['g'],'a',['m'],['g',B151.lengthen 'a','m']⟩,
   affix := ⟨.san,(if it then ['i','s','a'] else ['s','a']).head?,['n']⟩,
   replacesIN := origin}

def host (origin it : Bool) : B123.Host :=
  let v := if StemLength.sanRun (growth origin it) then B123.V.aa else .a
  if it then .many [.g] v [.m] .i [.s] (some (.a,[]))
  else .two [.g] v [.m,.s] .a []

theorem length_iff (origin it : Bool) :
    StemLength.SanLong (growth origin it) ↔ origin = true ∧ it = false := by
  rw [← StemLength.exactSan.iff_spec]
  cases origin <;> cases it <;> decide

def copied (q : RootChanges.Query) (a : Personal.Agreement) :=
  let m := q.root == .iNg
  CopyStem.witness AffixScope.trigger (host (m && q.edit == .gam) (insert q.edit m a))

def longHost := B123.Host.two [.g] .aa [.m,.s] .a []

-- connects: Panini.Certified.RootChanges | Panini.Whole.CopyStem | transfer | Both the origin and the series are recovered from the same accepted replacement. The copied input is already long.
-- connects: Panini.Certified.StemLength | Panini.Whole.CopyStem | transfer | The long second occurrence and the shortened first one come from one host after the iṭ decision.
theorem transfer (q : RootChanges.Query) (a : Personal.Agreement)
    (h : RootChanges.study .san q = true) :
    let d := copied q a
    CopyStem.Derivation (AffixScope.trigger,.root 0 longHost) d.1 d.2 ∧
    AffixScope.reduced d = [.p .g,.p .a] ∧
    d.2 = [.p .g,.p .a,.p .g,.aa,.p .m,.p .s,.p .a] := by
  obtain ⟨_,r,_,e⟩ := (RootChanges.exactStudySan.iff_spec q).mp h
  have bare := Bool.eq_false_iff.mpr (mt (insert_iff .gam true a).mp (by simp))
  have long := (StemLength.exactSan.iff_spec _).mpr ((length_iff true false).mpr ⟨rfl,rfl⟩)
  simp only [copied,r,e,beq_self_eq_true,Bool.and_self,bare,host,long,if_true,
    Bool.false_eq_true,if_false]
  refine ⟨?_,rfl,rfl⟩
  rw [← CopyStem.sound_complete,CopyStem.progress _ _ _ (.inl ⟨rfl,.inl rfl⟩)]
  exact List.mem_singleton.mpr rfl

def pal (d : AffixScope.Record) : RepeatedBase.Site :=
  let u := AffixScope.reduced d
  {trigger := d.1.2.1.why,root := "gam",focus := u.headD (.p .a),rest := u.tail,
   out := .p .j :: u.tail}

def changeA (d : AffixScope.Record) : RepeatedBase.Copy :=
  let u := (pal d).out
  {trigger := d.1.2.1.why,root := "gam",form := u,base := d.2.drop u.length,
   out := u.dropLast ++ [.p .i]}

def seam (d : AffixScope.Record) : Sibilants.Contact :=
  let u := (changeA d).base
  {Sibilants.propose (.plain (u[2]?.getD (.p .a))) (.plain (u[3]?.getD (.p .a)))
    .anusvara with endPada := false,startPada := false}

def spell : Phone → Char
  | .p .j => 'j' | .p .i => 'i' | .p .g => 'g' | .aa => 'ā' | .p .a => 'a'
  | _ => '?'

def front (d : AffixScope.Record) : String :=
  let c := changeA d
  if RepeatedBase.toPalatal (pal d) && RepeatedBase.sanA c &&
      Sibilants.internal (seam d) && PresentGrade.coalesces (VoicePrefix.lastSound c.base)
  then String.mk ((c.out ++ c.base.take 2).map spell) ++ "ṃ" ++
    VerbalReplacements.sAfter .otherAnusvara
  else ""

-- connects: Panini.Certified.RepeatedBase | Panini.Certified.Sibilants | edits_iff | The copy edits leave the same base whose internal nasal contacts the surviving san onset.
theorem edits_iff (d : AffixScope.Record) :
    front d ≠ "" ↔ RepeatedBase.PalatalSpec (pal d) ∧
      RepeatedBase.SanASpec (changeA d) ∧ Sibilants.InternalSpec (seam d) ∧
      VoicePrefix.lastSound (changeA d).base = .a := by
  rw [← RepeatedBase.exactPalatal.iff_spec,← RepeatedBase.exactSanA.iff_spec,
    ← Sibilants.exactInternal.iff_spec,← PresentGrade.coalesces_iff]
  unfold front
  dsimp only
  split
  · next h =>
    simp only [Bool.and_eq_true,and_assoc] at h
    refine iff_of_true ?_ h
    intro bad
    have l := congrArg (fun s => s.toList.length) bad
    simp at l
  · next h =>
    simp only [Bool.and_eq_true,and_assoc] at h
    simp [h]

-- connects: Panini.Whole.CopyStem | Panini.Certified.RepeatedBase | front_eq | Only ga is sent through palatalization and i substitution. The remaining long vowel survives at the nasal contact.
theorem front_eq (q : RootChanges.Query) (a : Personal.Agreement)
    (h : RootChanges.study .san q = true) : front (copied q a) = "jigāṃs" := by
  have valid := (transfer q a h).1
  rw [← CopyStem.sound_complete,CopyStem.progress _ _ _ (.inl ⟨rfl,.inl rfl⟩),
    List.mem_singleton] at valid
  have eq : copied q a = CopyStem.witness AffixScope.trigger longHost := valid
  rw [eq]
  rfl

def word (x : Input) (a : Personal.Agreement) :=
  let p := series ((site x).root == .iNg) a
  String.join x.preverbs ++ front (copied (site x) a) ++
    VerbalStem.boundary (VoicePrefix.material (SanVoice.written a p))

def expected (a : Personal.Agreement) :=
  "adhijigāṃs" ++ VerbalStem.expected .lat a .atmane

-- connects: Panini.Whole.VoicePrefix | Panini.Derivation.VerbalStem | word_eq | The same series used at gam supplies the personal boundary in every cell.
theorem word_eq (x : Input) (a : Personal.Agreement) (ok : Eligible x) :
    word x a = expected a := by
  have h := (Bool.and_eq_true _ _).mp ((site_iff x).mpr ok)
  have m : (site x).root = .iNg := ok.2.1
  simp only [word,ok.1,front_eq _ a h.2,m,beq_self_eq_true,series_eq,if_true,
    VoicePrefix.recover,(VerbalStem.boundary_grid ..).2.2,expected]
  rfl

def run (x : Input) : List (Personal.Agreement × String) :=
  if admitSite x then (Personal.controller x.actor x.pronoun).toList.map
    fun a => (a,word x a) else []

def Derives (x : Input) (a : Personal.Agreement) (w : String) :=
  Eligible x ∧ a.person = B018.agree x.actor.id x.pronoun ∧
    Personal.CountFits x.actor.count a.number ∧ w = expected a

-- connects: Panini.Grammar.Personal | Panini.Certified.RootChanges | sound_complete | Exactly the counted coreferential wish with direct san reaches the inherited middle paradigm.
theorem sound_complete (x : Input) (a : Personal.Agreement) (w : String) :
    (a,w) ∈ run x ↔ Derives x a w := by
  obtain ⟨p,n⟩ := a
  simp only [run,List.mem_ite_nil_right,site_iff,List.mem_map,Option.mem_toList,
    Prod.mk.injEq,Derives]
  constructor
  · rintro ⟨h,_,hc,rfl,rfl⟩
    obtain ⟨i,k⟩ := (Personal.controller_iff ..).mp hc
    exact ⟨h,i,k,word_eq _ _ h⟩
  · rintro ⟨h,i,k,rfl⟩
    exact ⟨h,⟨p,n⟩,(Personal.controller_iff ..).mpr ⟨i,k⟩,rfl,word_eq _ _ h⟩

def Domain (x : Input) := Eligible x ∧ x.actor.count ≠ 0

theorem progress (x : Input) (h : Domain x) :
    ∃ a, run x = [(a,expected a)] := by
  cases hc : Personal.controller x.actor x.pronoun with
  | none => exact (h.2 ((Personal.controller_missing ..).mp hc)).elim
  | some a => exact ⟨a,by simp [run,site_iff,h.1,hc,word_eq x a h.1]⟩

def grammar : Pass Input Personal.Agreement String where
  accepts := Domain
  allows := Derives
  run := run
  checked := sound_complete
  progress x := by
    constructor
    · intro h
      obtain ⟨a,k⟩ := progress x h
      exact ⟨a,expected a,(sound_complete ..).mp (by rw [k]; simp)⟩
    · rintro ⟨⟨p,n⟩,_,h,u,v,_⟩
      have k := (Personal.controller_iff x.actor x.pronoun p n).mpr ⟨u,v⟩
      exact ⟨h,fun z => by rw [(Personal.controller_missing ..).mpr z] at k; contradiction⟩

/-- A single controller, a fixed sequence of finite tests, one copy and
one boundary. No operation feeds back into the wish. -/
theorem bound (x : Input) : (run x).length ≤ 1 := by
  unfold run
  split <;> cases Personal.controller x.actor x.pronoun <;> simp

def exampleInput : Input := {actor := ⟨4,1⟩,desirer := 4}

theorem cited :
    grammar.outputs exampleInput = ["adhijigāṃsate"] ∧
    grammar.outputs {exampleInput with actor := ⟨4,2⟩} = ["adhijigāṃsete"] ∧
    grammar.outputs {exampleInput with actor := ⟨4,3⟩} = ["adhijigāṃsante"] :=
  ⟨rfl,rfl,rfl⟩

theorem predictions :
    grammar.outputs {exampleInput with pronoun := some ⟨.asmad,4,.understood⟩} =
      ["adhijigāṃse"] ∧
    grammar.outputs {exampleInput with pronoun := some ⟨.yusmad,4,.understood⟩} =
      ["adhijigāṃsase"] := ⟨rfl,rfl⟩

theorem controls :
    grammar.outputs {exampleInput with causative := true} = [] ∧
    grammar.outputs {exampleInput with root := .iN} = [] ∧
    grammar.outputs {exampleInput with desirer := 5} = [] ∧
    grammar.outputs {exampleInput with actor := ⟨4,0⟩} = [] ∧
    insert .gam false ⟨.uttama,.eka⟩ = true ∧
    StemLength.sanRun (growth true true) = false ∧
    StemLength.sanRun (growth false false) = false := by decide

end Panini.Whole.StudySan
