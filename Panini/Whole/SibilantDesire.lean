import Panini.Whole.AffixScope
import Panini.Whole.MakerBase
import Panini.Whole.NasalPlace
import Panini.Certified.LexicalChanges
import Panini.Certified.SibilantLimits
import Panini.Certified.Sandhi
import Panini.Grammar.Phonemes

/-!
# When the two sibilants of a causative desiderative disagree

Unprefixed ṣanj in attachment (underlying n before j) and ṣah in enduring.
The causer wants to cause the inner action. We take the synthetic branch
of 3.1.7 and the cited kartari parasmaipada laṭ third singular reading,
with ordinary internal saṃhitā. No voice prediction, other uses of ṇic,
separate iṭ exceptions, stacked wishes, preverbs, accent or external sandhi.
Take the usual original-root view for copying before the changes at ṇi.
Marker-free sa is supplied. The parsed ṇic is MakerBase.ni.

Kāśikā at 8.3.61 cites **siṣañjayiṣati**. Nyāsa ad loc. identifies
the root and 7.4.79. At 8.3.62 Kāśikā cites **sisāhayiṣati** and
explains retention of dental s. Nyāsa traces it to the initial change.
The negative spellings below are tests, not further attestations.
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.61.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.62.htm
* https://ashtadhyayi.com/dhatu/01.1142
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.64.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.26.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.51.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.116.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.59.htm

VetoRetro treats a preverb route for sic. Here only the copy supplies
the radical trigger. AffixScope's outer iṭ calculation is reusable, but
the inner affix is ṇic. We preserve its history through audible ay.
-/

namespace Panini.Whole.SibilantDesire

open Batch Certified Derivation
open B126 (Form Phone)
open Retroflexion (Letter)

inductive Root where | sanj | sah
  deriving DecidableEq

def Root.key : Root → String
  | .sanj => "sañj"
  | .sah => "sah"

def Root.coda : Root → List B123.C
  | .sanj => [.n,.j]
  | .sah => [.h]

def chars (w : Form) := (w.map Grammar.Phonemes.from126).map Integration.Strong.slp

def dentalSite (r : Root) : LexicalChanges.Initial :=
  let t := Phone.p .a :: CopyStem.render (B123.consonants r.coda)
  ⟨.lexicalRoot,.p .«ṣ»,t,.p .s :: t⟩

def changed (r : Root) := LexicalChanges.lowerS (dentalSite r)

theorem changed_eq (r : Root) : changed r = true := by
  apply (LexicalChanges.exactDentalS.iff_spec _).mpr
  cases r <;> simp [LexicalChanges.DentalS,dentalSite,B126.sthiv,
    LexicalChanges.sthivDental,B126.svask,LexicalChanges.svakk,
    Root.coda,CopyStem.render,B123.consonants,CopyStem.transfer,CopyStem.consSound]

structure Input where
  entry : Root
  scene : MakerBase.Prompt
  causer : Nat
  desirer : Nat
  relation : RootFormation.Relation := .object
  sense : RootFormation.PredicateKind := .want

def Instigates (x : Input) :=
  ∃ a, (x.causer,a) ∈ x.scene.urges ∧ a ∈ x.scene.actors ∧ a ≠ x.causer ∧
    ∀ y, (a,y) ∉ x.scene.depends

def Domain (x : Input) :=
  Instigates x ∧ x.sense = .want ∧ x.desirer = x.causer ∧ x.relation = .object

def prompting (x : Input) : RootFormation.Causing :=
  {MakerBase.cause x.scene x.causer with word := x.entry.key}

def ni (x : Input) := RootFormation.run RootFormation.cause
  ⟨prompting x,.add x.entry.key .nic⟩

theorem ni_iff (x : Input) : ni x = true ↔ Instigates x := by
  simp [ni,RootFormation.exactCause.iff_spec,RootFormation.causeSpec,prompting,
    MakerBase.cause,Instigates,and_assoc]
  constructor
  · rintro ⟨_,p,m,rfl,u⟩
    exact ⟨p,m,u⟩
  · rintro ⟨p,m,u⟩
    exact ⟨x.causer,p,m,rfl,u⟩

def source (r : Root) (n : Bool) : RootFormation.Complex :=
  ⟨r.key,if n then [.localAffix .nic] else []⟩

def verbal (r : Root) (n : Bool) :=
  let b := source r n
  RootFormation.run RootFormation.giveStatus ⟨b,.dhatu b⟩

theorem verbal_iff (r : Root) (n : Bool) : verbal r n = true ↔ n = true := by
  rw [verbal,RootFormation.exactRoot.iff_spec]
  cases n <;> simp [RootFormation.stateSpec,RootFormation.FinalSanadi,source]
  exact ⟨[],.nic,rfl⟩

def base (r : Root) := String.mk (chars (dentalSite r).out ++ MakerBase.ni.text)

def wish (x : Input) : RootFormation.Context :=
  {word := base x.entry,agent := x.desirer,innerAgent := x.causer,
   relation := x.relation,predicate := x.sense,
   unit := if verbal x.entry (ni x) then .root else .other}

def synthetic (x : Input) := RootFormation.run RootFormation.desire
  ⟨wish x,.add (base x.entry) .san⟩

theorem synthetic_iff (x : Input) : synthetic x = true ↔ Domain x := by
  simp [synthetic,RootFormation.exactDesire.iff_spec,RootFormation.verbalWish,
    RootFormation.OptionOf,wish,verbal_iff,ni_iff,Domain]

/- The i of ṇic is exposed to deletion only without the augment.
   This test uses the actual iṭ decision, independently of root spelling. -/
def cut (r : Root) (i : Bool) : StemChanges.NiSite :=
  let b := chars (dentalSite r).out
  {before := b,source := .nic,out := b,
   following := {
     tag := .san,marks := ['n'],secondary := AffixScope.secondary .wish,
     sounds := if i then ['i','s','a'] else ['s','a'],it := i}}

def loses (r : Root) (i : Bool) := StemChanges.niRun
  (fun q => !q.following.it && ![StemChanges.Tag.kta,.ktavatu].contains q.following.tag)
  [[]] (cut r i)

theorem loses_iff (r : Root) (i : Bool) : loses r i = true ↔ i = false := by
  have h : loses r i = true ↔ StemChanges.PlainNi (cut r i) :=
    StemChanges.exactNi.iff_spec _
  rw [h]
  simp [StemChanges.PlainNi,StemChanges.Ni,StemChanges.Nistha,cut,AffixScope.class_iff]

structure Seed where
  entry : Root
  fromSubstitute : Bool
  withNi : Bool
  inserted : Bool
  deriving DecidableEq

def issue (x : Input) : Seed :=
  let i := AffixScope.withIt .wish (base x.entry)
  ⟨x.entry,changed x.entry,ni x && !loses x.entry i,i⟩

def full (r : Root) : Seed := ⟨r,true,true,true⟩

-- connects: Panini.Whole.AffixScope | Panini.Certified.StemChanges | survives | The synthetic wish receives iṭ and the expressed initiator's ṇi survives the aniṭ deletion test.
theorem survives (x : Input) (h : Domain x) : issue x = full x.entry := by
  simp [issue,full,changed_eq,(ni_iff x).mpr h.1,AffixScope.augment_iff,
    ← Bool.not_eq_true,loses_iff]

def host (b : Seed) : B123.Host :=
  let start := if b.fromSubstitute then B123.C.s else .ss
  let san : B123.Text := [.con .s,.vow .a]
  .many [start] .a b.entry.coda .i (if b.inserted then [] else [.s])
    (if b.inserted then some (.i,san) else some (.a,[]))

def context : CopyStem.Context := {inside := .san}

def copied (b : Seed) := CopyStem.witness context (host b)

def copySite (b : Seed) : RepeatedBase.Copy :=
  let d := copied b
  let p := d.1.2.2.2
  {trigger := d.1.2.1.why,root := b.entry.key,form := p,
   base := d.2.drop p.length,out := p.dropLast ++ [.p .i]}

def repeatPart (b : Seed) :=
  let q := copySite b
  if RepeatedBase.sanA q then q.out else q.form

def si : Form := [.p .s,.p .i]

-- connects: Panini.Whole.CopyStem | Panini.Certified.RepeatedBase | copy_eq | The actual first occurrence ends in short a and 7.4.79 supplies the governing i for the root contact.
theorem copy_eq (r : Root) : repeatPart (full r) = si := by
  let b := full r
  have ok : CopyStem.Licensed context := .inl ⟨rfl,.inl rfl⟩
  have h : CopyStem.Derivation (context,.root 0 (host b)) (copied b).1 (copied b).2 := by
    rw [← CopyStem.sound_complete,CopyStem.progress _ _ _ ok]
    exact List.mem_singleton.mpr rfl
  have trig : (copySite b).trigger = .san := h.1.2.1
  have use : RepeatedBase.sanA (copySite b) = true := by
    apply (RepeatedBase.exactSanA.iff_spec _).mpr
    exact ⟨trig,[.p .s],by cases r <;> rfl,by cases r <;> rfl⟩
  rw [repeatPart,if_pos use]
  cases r <;> rfl

/- Two disjoint focused windows. The input to 61 and 62 includes the
   result of the first window, never a lexical flag for a retroflex san. -/
def edge (left : Form) (z : Sound) : Retroflexion.Site :=
  {before := left.map Letter.simple,
   out := left.map Letter.simple ++ [Retroflexion.lit z]}

def suffixSite (i : Bool) : SibilantLimits.Source :=
  {site := edge (if i then [.p .i] else []) .«ṣ»,inAffix := true}

def onset (b : Seed) : Sound :=
  if SibilantLimits.suffixS (suffixSite b.inserted) then .«ṣ» else .s

theorem onset_eq (b : Seed) : onset b = if b.inserted then .«ṣ» else .s := by
  have h : SibilantLimits.suffixS (suffixSite b.inserted) = true ↔ b.inserted = true := by
    rw [SibilantLimits.exactSuffixS.iff_spec,SibilantLimits.SuffixSSpec,
      ← SibilantLimits.triggered_iff]
    unfold Retroflexion.Input Retroflexion.Result
    cases b.inserted <;> decide
  simp only [onset,h]

def ask (b : Seed) (p : Form) (initial z : Sound) : SibilantLimits.Desire :=
  {origin := {
     site := edge p z,root := b.entry.key,inRoot := true,
     substituted := b.fromSubstitute},afterCopy := !p.isEmpty,
   sanInitial := some initial,endsInNi := b.withNi}

def proposes (b : Seed) (p : Form) (initial : Sound) :=
  let q := ask b p initial .«ṣ»
  SibilantLimits.suffixS q.origin && SibilantLimits.restrictDesire q

def protects (b : Seed) (p : Form) (initial : Sound) :=
  SibilantLimits.keepDesire (ask b p initial .s)

def resolve (b : Seed) : Option Sound :=
  let p := repeatPart b
  let initial := onset b
  if protects b p initial then some .s
  else if proposes b p initial then some .«ṣ»
  else none

theorem offers (r : Root) : proposes (full r) si .«ṣ» = true := by
  rw [proposes,Bool.and_eq_true,SibilantLimits.exactSuffixS.iff_spec,
    SibilantLimits.exactRestrictDesire.iff_spec]
  constructor
  · exact ⟨⟨rfl,rfl,rfl⟩,(SibilantLimits.triggered_iff _).mp rfl,.inl rfl,rfl⟩
  · exact ⟨⟨rfl,rfl,rfl⟩,(SibilantLimits.fromCopy_iff _).mp rfl,
      .inl ⟨.inr rfl,rfl⟩⟩

theorem except_iff (r : Root) : protects (full r) si .«ṣ» = true ↔ r = .sah := by
  rw [protects,SibilantLimits.exactKeepDesire.iff_spec]
  constructor
  · rintro ⟨_,_,_,key,_⟩
    cases r <;> simp [ask,full,Root.key] at key ⊢
  · rintro rfl
    exact ⟨⟨rfl,rfl,rfl⟩,(SibilantLimits.fromCopy_iff _).mp rfl,rfl,
      .inr (.inr rfl),rfl⟩

def radical (r : Root) : Sound := if r = .sah then .s else .«ṣ»

-- connects: Panini.Certified.RepeatedBase | Panini.Certified.SibilantLimits | priority | A copied si and an independently retroflexed san support the general grant on both roots. The positive dental instruction outranks that grant for sah.
theorem priority (r : Root) : resolve (full r) = some (radical r) := by
  simp only [resolve,copy_eq,onset_eq,show (full r).inserted = true from rfl,
    if_true,offers,except_iff]
  cases r <;> rfl

/- The oral vowel inside the radical and the expansion of ṇi are
   separate. The internal n + j contact is disjoint from both s sites.
   Resolve this contact once when rendering the coda. -/
def lengthSite (r : Root) : VerbAlternation.Site :=
  let c := chars (CopyStem.render (B123.consonants r.coda))
  {left := ['s'],trial := 'a',right := c,a := MakerBase.ni,out := ['s','A'] ++ c}

def nucleus (r : Root) : Char :=
  if VerbAlternation.penultRun (lengthSite r) then 'A' else 'a'

theorem nucleus_eq (r : Root) : nucleus r = if r.coda.length = 1 then 'A' else 'a' := by
  have h : VerbAlternation.penultRun (lengthSite r) = true ↔ r.coda.length = 1 := by
    rw [VerbAlternation.exactPenult.iff_spec,VerbAlternation.Penult]
    have k := MakerBase.marker.2
    cases r <;> simp [lengthSite,k,Root.coda,chars,B123.consonants,CopyStem.render]
  simp only [nucleus,h]

def ending (r : Root) : List Char :=
  let f := CopyStem.render (B123.consonants r.coda)
  match f with
  | [.p first,.p second] =>
    match NasalPlace.assimilate first second with
    | some (.bare nasal) => chars [.p nasal,.p second]
    | _ => chars f
  | _ => chars f

def audible : Root → List Char
  | .sanj => ['Y','j']
  | .sah => ['h']

theorem ending_eq (r : Root) : ending r = audible r := by
  have pal : NasalPlace.assimilate .n .j = some (.bare .«ñ») := by
    apply (NasalPlace.assimilate_iff ..).mpr
    rw [← Sibilants.exactInternal.iff_spec,← Consonants.exactAnusvara.iff_spec]
    decide
  cases r with
  | sah => rfl
  | sanj =>
    have h : CopyStem.render (B123.consonants Root.sanj.coda) = [.p .n,.p .j] := rfl
    rw [ending,h]
    simp only [pal]
    rfl

def gradeSite (i : Bool) : VerbAlternation.Site :=
  {left := [],trial := MakerBase.ni.text.headD ' ',right := [],out := ['e'],
   a := {cls := .ardha,text := if i then ['i','s','a'] else ['s','a']}}

def seam (i : Bool) : Sandhi.Window :=
  let y := if i then Sandhi.basic .i else Sandhi.basic .s
  ⟨Sandhi.basic .e,y,true,[Sandhi.basic .a,Sandhi.basic .y,y]⟩

def bridge (b : Seed) : List Char :=
  if b.withNi && VerbAlternation.regularRun (gradeSite b.inserted) &&
      Sandhi.beforeVowel Sandhi.ec (seam b.inserted) then ['a','y','i'] else []

-- connects: Panini.Certified.VerbAlternation | Panini.Certified.Sandhi | bridge_eq | The surviving i of ṇic grades to e. Its contact with iṭ produces ayi before the s of san.
theorem bridge_eq (r : Root) : bridge (full r) = ['a','y','i'] := by
  have grade : VerbAlternation.regularRun (gradeSite true) = true := by
    apply (VerbAlternation.exactRegular.iff_spec _).mpr
    exact ⟨by simp [VerbAlternation.Free,VerbAlternation.Verbal,gradeSite],
      rfl,['e'],.inl ⟨.inl rfl,rfl⟩,rfl⟩
  have join : Sandhi.beforeVowel Sandhi.ec (seam true) = true := by
    apply (Sandhi.exactExpansion.iff_spec _).mpr
    exact ⟨rfl,.inl (by decide),.e,[Sandhi.basic .a,Sandhi.basic .y],
      rfl,by decide,rfl⟩
  simp [bridge,full,grade,join]

def throughSan (b : Seed) (z : Sound) :=
  chars (repeatPart b) ++ [B165.letter z,nucleus b.entry] ++ ending b.entry ++
    bridge b ++ [B165.letter (onset b)]

def stem (b : Seed) (z : Sound) := throughSan b z ++ ['a']

theorem finite (xs : List Char) (h : SecondaryRoots.signs (xs ++ ['a']) = [.shap]) :
    SecondaryRoots.lat (xs ++ ['a']) .parasmai =
      [SecondaryRoots.iast xs ++ "a" ++ "ti"] := by
  rw [SecondaryRoots.lat,h,List.flatMap_cons,List.flatMap_nil,List.append_nil,if_pos rfl,
    B175.regularFinal xs 'a' .simple B175.sap rfl rfl]
  exact (SecondaryRoots.contacts_eq xs ['t','i']).2.2

def finish (b : Seed) : List (Sound × String) :=
  (resolve b).toList.flatMap fun z =>
    (SecondaryRoots.lat (stem b z) .parasmai).map (fun w => (z,w))

def derive (x : Input) :=
  if synthetic x then finish (issue x) else []

/-- Independent IAST description for any proposed onset and surface.
The vowel is determined by the number of coda positions. -/
def word (r : Root) (z : Sound) :=
  "si" ++ Integration.Nasal.iast (.listed z) ++
    (if r.coda.length = 1 then "ā" else "a") ++
    (if r = .sanj then "ñj" else "h") ++ "ayiṣati"

def Derives (x : Input) (z : Sound) (w : String) :=
  Domain x ∧ ((x.entry = .sah ∧ z = .s) ∨ (x.entry ≠ .sah ∧ z = .«ṣ»)) ∧
    w = word x.entry z

-- connects: Panini.Whole.NasalPlace | Panini.Derivation.SecondaryRoots | spelling | The coda and resolved root onset survive the final internal a + a junction of the laṭ form.
theorem spelling (r : Root) :
    finish (full r) = [(radical r,word r (radical r))] := by
  rw [finish,priority]
  change (SecondaryRoots.lat (stem (full r) (radical r)) .parasmai).map
    (fun w => (radical r,w)) ++ [] = _
  rw [stem,finite _ (by cases r <;> rfl)]
  simp only [throughSan,copy_eq,bridge_eq,onset_eq,show (full r).inserted = true from rfl,
    show (full r).entry = r from rfl,if_true,nucleus_eq,ending_eq]
  cases r <;> rfl

theorem progress (x : Input) (h : Domain x) :
    derive x = [(radical x.entry,word x.entry (radical x.entry))] := by
  rw [derive,if_pos ((synthetic_iff _).mpr h),survives x h,spelling]

theorem rejection (x : Input) (h : ¬Domain x) : derive x = [] :=
  if_neg (mt (synthetic_iff _).mp h)

-- connects: Panini.Certified.RootFormation | Panini.Certified.SibilantLimits | sound_complete | The causer is the desirer. The new root retains ṇi under augmented san, but only one root has its original dental substitution protected.
theorem sound_complete (x : Input) (z : Sound) (w : String) :
    (z,w) ∈ derive x ↔ Derives x z w := by
  by_cases h : Domain x
  · rw [progress x h,List.mem_singleton,Prod.mk.injEq]
    cases e : x.entry <;> simp +contextual [Derives,h,e,radical]
  · simp [rejection x h,Derives,h]

def grammar : Pass Input Sound String where
  accepts := Domain
  allows := Derives
  run := derive
  checked := sound_complete
  progress := by
    intro x
    constructor
    · intro h
      refine ⟨radical x.entry,word x.entry (radical x.entry),(sound_complete _ _ _).mp ?_⟩
      rw [progress x h]
      exact List.mem_singleton.mpr rfl
    · rintro ⟨_,_,h,_⟩
      exact h

/-- Fixed stages, one copy, two root proposals, finite list traversals. -/
theorem bound (x : Input) : (derive x).length ≤ 1 := by
  by_cases h : Domain x
  · simp [progress x h]
  · simp [rejection x h]

def sample (r : Root) : Input :=
  {entry := r,scene := ⟨[9],[],[(5,9)]⟩,causer := 5,desirer := 5}

theorem cited :
    grammar.outputs (sample .sanj) = ["siṣañjayiṣati"] ∧
    grammar.outputs (sample .sah) = ["sisāhayiṣati"] := by
  have ok (r : Root) : Domain (sample r) :=
    ⟨⟨9,.head _,.head _,by simp [sample],by simp [sample]⟩,rfl,rfl,rfl⟩
  simp only [Pass.outputs,grammar,progress _ (ok _)]
  exact ⟨rfl,rfl⟩

theorem controls :
    derive {sample .sah with desirer := 9} = [] ∧
    derive {sample .sanj with scene := ⟨[9],[(9,7)],[(5,9)]⟩} = [] ∧
    "siṣāhayiṣati" ∉ grammar.outputs (sample .sah) ∧
    "sisañjayiṣati" ∉ grammar.outputs (sample .sanj) ∧
    "sisāhayisati" ∉ grammar.outputs (sample .sah) ∧
    proposes (full .sanj) si .s = false ∧ protects (full .sah) si .s = false ∧
    loses .sah false = true := by
  rw [cited.1,cited.2]
  decide

end Panini.Whole.SibilantDesire
