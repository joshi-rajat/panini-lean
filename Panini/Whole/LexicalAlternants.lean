import Panini.Certified.AccentRemainders
import Panini.Certified.VedicLoss
import Panini.Certified.NasalPositions
import Panini.Certified.RootReplacements
import Panini.Certified.Retention
import Panini.Certified.Sandhi
import Panini.Certified.StemLength
import Panini.Certified.VrddhiBases

/-!
# Local alternatives and their continuations in 6.1

These are separate windows onto analysed formations. We follow the readings
and lexical distinctions documented in Certified.LexicalChanges, especially
the Kāśikā on 6.1.37–46 and the qualifications to the options at 50–63.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
The common question is which **intermediate** bases can feed the next
operation. No inference of lexical identity, sense or accent from spelling.
The absence of a positive reading is only relative to each window.
-/

namespace Panini.Whole.LexicalAlternants
open Batch Certified LexicalChanges
open B123 (Block C V)

/-! ## Ordinary compound gerunds

Ordered preverbs are independently identified indeclinables, outermost
first. The ktvā member must be final. We compute the root alone with
lyap in prospect. The optional vi after pari has a derived i. Thus its
v is protected and the surviving i lengthens. Compare Batch.B125.pari_lyap
and the examples of 50–51 in Certified.LexicalChanges. No tuk, joining of
preverbs or attachment of the audible ya is performed here. -/

structure Compound where
  words : List String
  finalMember : Bool
  suffix : String

def lyapTest (x : Compound) :=
  let first := (x.words.head?.map NasalPositions.LeftMember.indeclinable).getD .none
  CompoundGender.check NasalPositions.absolutive
    ⟨⟨first,x.finalMember,x.suffix⟩,("lyap",[.listed .y,.listed .a])⟩

def Gerund (x : Compound) := x.words ≠ [] ∧ x.finalMember = true ∧ x.suffix = "ktvā"

theorem lyap_iff (x : Compound) : lyapTest x = true ↔ Gerund x := by
  rw [lyapTest,NasalPositions.exactLyap.iff_spec]
  cases h : x.words <;> simp [NasalPositions.Lyap,Gerund,h,and_comm]

def va : Block := ⟨[.v],.aa,[]⟩
def vya : Block := ⟨[.v,.y],.aa,[]⟩
def vii : Block := ⟨[.v],.ii,[]⟩

/-- The last sound of each lexical e-base is exposed to 45 only on
the branch retaining that base. -/
def converts (onset : List C) (s : Suffix) :=
  lexA ⟨.upadesaRoot,B123.consonants onset,.vow .e,some s,
    B123.consonants onset ++ [.vow .aa]⟩

theorem converts_iff (onset : List C) (s : Suffix) :
    converts onset s = true ↔ s.initialIt ≠ some .sh := by
  simp [converts,exactFinalA.iff_spec,FinalA,Ec]

def protect (cells : List Cell) (o : B123.Text) := blockRepeat ⟨[],.v,cells,o⟩

theorem protected_iff (cells : List Cell) (o : B123.Text) :
    protect cells o = true ↔
    ∃ v rest, cells = .derived v :: rest ∧ o = .con .v :: .vow v :: rest.map Cell.phone := by
  simp [protect,exactNoRepeat.iff_spec,NoRepeat]

def lengthen (v : Char) :=
  StemLength.vocalRun ⟨⟨['v'],'i',[],['v',v]⟩,.fromY⟩

theorem lengthen_iff (v : Char) : lengthen v = true ↔ v = 'I' := by
  rw [lengthen,StemLength.exactVocal.iff_spec,StemLength.Vocal]
  have hv : ∃ ys c, ['v'] = ys ++ [c] ∧ StemLength.Hal c :=
    ⟨[],'v',rfl,by unfold StemLength.Hal; decide⟩
  simp [hv,StemLength.Lengthened,StemLength.Length]

def preserved (x : Compound) (b : Base) : List Block :=
  (if stay .weave .lyap ve ⟨b,x.words,.lyap,ve⟩ && converts [.v] lyap then [va] else []) ++
  (if stay .age .lyap jya ⟨b,x.words,.lyap,jya⟩ then [jya] else []) ++
  (if stay .cover .lyap vye ⟨b,x.words,.lyap,vye⟩ && converts [.v,.y] lyap then [vya] else [])

def gerunds (x : Compound) (b : Base) : List Block :=
  if lyapTest x then
    preserved x b ++
      if afterPari ⟨b,x.words,.lyap,vi⟩ &&
          protect [.derived vi.vowel] vi.text && lengthen 'I' then [vii] else []
  else []

def GerundBase (x : Compound) (b : Base) (o : Block) :=
  Gerund x ∧ ((b = .weave ∧ o = va) ∨ (b = .age ∧ o = jya) ∨
    (b = .cover ∧ o = vya) ∨
    (b = .cover ∧ (∃ ps, x.words = ps ++ ["pari"]) ∧ o = vii))

-- connects: Panini.Certified.NasalPositions | Panini.Certified.LexicalChanges | gerunds_iff | The ktvā replacement opens the three lexical vetoes and the nearest pari exception.
-- connects: Panini.Certified.LexicalChanges | Panini.Certified.StemLength | gerunds_iff | The reduced branch preserves v immediately before its derived i and feeds final lengthening.
theorem gerunds_iff (x : Compound) (b : Base) (o : Block) :
    o ∈ gerunds x b ↔ GerundBase x b o := by
  have p : protect [.derived vi.vowel] vi.text = true :=
    (protected_iff ..).mpr ⟨.i,[],rfl,rfl⟩
  simp only [gerunds,preserved,List.mem_ite_nil_right,List.mem_append,List.mem_singleton,
    Bool.and_eq_true,lyap_iff,exactWeave.iff_spec,exactAge.iff_spec,exactCover.iff_spec,
    exactPari.iff_spec,converts_iff,lengthen_iff,p,Preserved,PariForms,GerundBase]
  simp [lyap,or_assoc,and_assoc,and_left_comm,and_comm]

def ma : Block := ⟨[.m],.aa,[]⟩
def da : Block := ⟨[.d],.aa,[]⟩

def prospects (x : Compound) (e : Entry) : List Block :=
  if lyapTest x then
    [ma,da,li,la].filter fun o =>
      let q : Prospect := ⟨{entry := e,preverbs := x.words,suffix := lyap},
        if e == .miThrow then .i else .ii,o⟩
      earlyA q || chooseLi q
  else []

def Prospective (e : Entry) (o : Block) :=
  ((e = .miThrow ∨ e = .miHarm) ∧ o = ma) ∨ (e = .diDecay ∧ o = da) ∨
    ((e = .liDiv ∨ e = .liKri) ∧ (o = li ∨ o = la))

-- connects: Panini.Certified.NasalPositions | Panini.Certified.LexicalChanges | prospects_iff | Actual lyap opens early ā without any projected ec, preserving both lī choices.
theorem prospects_iff (x : Compound) (e : Entry) (o : Block) :
    o ∈ prospects x e ↔ Gerund x ∧ Prospective e o := by
  simp only [prospects,List.mem_ite_nil_right,lyap_iff,List.mem_filter,Bool.or_eq_true,
    exactEarlyA.iff_spec,exactCling.iff_spec]
  have eq : o ∈ [ma,da,li,la] ∧ Prospective e o ↔ Prospective e o := by
    refine and_iff_right_of_imp ?_
    rintro (⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl|rfl⟩) <;> simp
  rw [← eq]
  simp [EarlyA,LiForms,Scope,KhalAc,OnlyA,lyap,Prospective,ma,da,or_comm,or_assoc,or_left_comm]

theorem gerund_examples :
    gerunds ⟨["pra","pari"],true,"ktvā"⟩ .cover = [vya,vii] ∧
    gerunds ⟨["pari","pra"],true,"ktvā"⟩ .cover = [vya] ∧
    gerunds ⟨["pra"],true,"ktvā"⟩ .weave = [va] ∧
    gerunds ⟨["upa"],true,"ktvā"⟩ .age = [jya] ∧
    gerunds ⟨[],true,"ktvā"⟩ .cover = [] ∧
    protect [.plain (.vow .i)] vi.text = false ∧
    prospects ⟨["vi"],true,"ktvā"⟩ .liKri = [li,la] ∧
    prospects ⟨["upa"],true,"ktvā"⟩ .diDecay = [da] ∧
    prospects ⟨["upa"],true,"ktvā"⟩ .diFly = [] ∧
    prospects ⟨["upa"],false,"ktvā"⟩ .diDecay = [] := by decide


/-! ## Direct liṭ

The effective p history of the ending is supplied, including the p
inherited in the strong position. The only source of k considered
here is 1.2.5. See Derivation.RootChange.vay_agrees and ve_protected.
We keep the copy and root separately, before simplification and grade.
For vyeñ we also resolve the pending lexical ā on the root alone. -/

def asKit (r : Retention.Root) (m : List Sound) :=
  Retention.perfect ⟨[some r],.lit,.ordinary .a,.asK,m,[],none⟩

theorem marks_iff (r : Retention.Root) (m : List Sound) (h : ¬ Retention.FinalCluster r.tokens) :
    asKit r m = true ↔ Sound.p ∉ m := by
  have a : Retention.After ⟨[some r],.lit,.ordinary .a,.asK,m,[],none⟩
      (fun v => ¬ Retention.FinalCluster v.tokens) := ⟨[],r,rfl,h⟩
  simp only [asKit,Retention.exactPerfect.iff_spec,Retention.perfectSpec,a,true_and,and_true]

def vayKey : Retention.Root := ⟨.other,.v,[.a,.y],.other⟩
def vyeKey : Retention.Root := ⟨.other,.v,[.y,.e],.other⟩

private theorem noCluster (r : Retention.Root) (h : Retention.cluster r.tokens = false) :
    ¬ Retention.FinalCluster r.tokens := by
  rintro ⟨xs,x,last,hxy,hx,hy⟩
  have hal (z : Sound) (hz : Retention.consonant z) : Retention.hal z = true := by
    cases z <;> first | rfl | exact (hz (by decide)).elim
  simp [hxy,Retention.cluster,hal x hx,hal last hy] at h

def marks (r : Retention.Root) (m : List Sound) : List C :=
  if asKit r m then [.k] else []

theorem kit_iff (r : Retention.Root) (m : List Sound) (h : Retention.cluster r.tokens = false) :
    C.k ∈ marks r m ↔ Sound.p ∉ m := by
  simp [marks,marks_iff _ _ (noCluster r h)]

def weave (p : CompoundGender.Plan) (m : List Sound) : List (Block × Block) :=
  let k := marks vayKey m
  let grant := fun s => CompoundGender.check (CompoundGender.rootActions .weave) ⟨p,s⟩
  (if grant "veñ" && retainVe ⟨.original,.lit,[],(ve,ve)⟩ then [(ve,ve)] else []) ++
  (if grant "vay" then
    [(uy,vay),(uy,uy)].flatMap fun z =>
      if retainY ⟨.vay,.lit,k,z⟩ then
        let alt := (z.1,{ z.2 with coda := [.v] })
        z :: if varyY ⟨.vay,.lit,k,alt⟩ then [alt] else []
      else []
   else [])

def Weaving (p : CompoundGender.Plan) (m : List Sound) (o : Block × Block) :=
  p.source = .weave ∧ p.field = .ardha ∧ p.cue = .lit ∧
    (o = (ve,ve) ∨ (Sound.p ∈ m ∧ o = (uy,vay)) ∨
      (Sound.p ∉ m ∧ (o = (uy,uy) ∨ o = (uy,uv))))

-- connects: Panini.Certified.CompoundGender | Panini.Certified.LexicalChanges | weave_iff | Derive both histories of veñ and restrict the further v choice to the substituted branch.
-- connects: Panini.Certified.Retention | Panini.Certified.LexicalChanges | weave_iff | Derive kit on vay and use it for both the root vocalisation and the coda choice.
theorem weave_iff (p : CompoundGender.Plan) (m : List Sound) (o : Block × Block) :
    o ∈ weave p m ↔ Weaving p m o := by
  have k := kit_iff vayKey m rfl
  have n : uy ≠ vay := by decide
  have z : ({uy with coda := [.v]} : Block) = uv := rfl
  by_cases h : Sound.p ∈ m <;>
    simp [weave,CompoundGender.exactWeave.iff_spec,CompoundGender.rootSpec,
      CompoundGender.prescription,exactOriginal.iff_spec,Original,exactKeepY.iff_spec,KeptY,
      exactOptionalV.iff_spec,Alternating,k,h,n,Ne.symm n,z,Weaving,List.mem_ite_nil_right,
      and_assoc,and_left_comm,and_comm,and_or_left]

def coverPerfect (m : List Sound) (ps : List String) :=
  [(vi,vye),(vi,vi)].filterMap fun z =>
    if RootReplacements.copies ⟨{root := .vye,suffix := .lit,it := marks vyeKey m},z⟩ then
      let change := converts z.2.onset ⟨.lit,none,[]⟩ && z.2.vowel == .e
      let veto := stay .cover .lit vye ⟨.cover,ps,.lit,z.2⟩
      some (z.1,if change && !veto then replaceA z.2 else z.2)
    else none

-- connects: Panini.Certified.RootReplacements | Panini.Certified.LexicalChanges | cover_iff | The non-kit perfect preserves e by veto while the kit branch removes the target of ā altogether.
theorem cover_iff (m : List Sound) (ps : List String) (o : Block × Block) :
    o ∈ coverPerfect m ps ↔
      (Sound.p ∈ m ∧ o = (vi,vye)) ∨ (Sound.p ∉ m ∧ o = (vi,vi)) := by
  have k := kit_iff vyeKey m rfl
  have stop : stay .cover .lit vye ⟨.cover,ps,.lit,vye⟩ = true :=
    (exactNoCoverA.iff_spec _).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩
  unfold vye at stop
  by_cases h : Sound.p ∈ m <;>
    simp [coverPerfect,RootReplacements.exactCopies.iff_spec,RootReplacements.CopyLaw,
      RootReplacements.Perfect,RootReplacements.reading,RootReplacements.PairLaw,
      RootReplacements.RootChanged,RootReplacements.vyeRoot,converts_iff,stop,
      Preserved,k,h,vi,vye]

theorem perfect_examples :
    weave ⟨.weave,.lit,.ardha,.parasmai⟩ [.p] = [(ve,ve),(uy,vay)] ∧
    weave ⟨.weave,.lit,.ardha,.parasmai⟩ [] = [(ve,ve),(uy,uy),(uy,uv)] ∧
    weave ⟨.weave,.lit,.sarva,.parasmai⟩ [] = [] ∧
    coverPerfect [.p] ["sam"] = [(vi,vye)] ∧
    coverPerfect [] ["sam"] = [(vi,vi)] := by decide


/-! ## After ordinary grade

Take the five examples of Batch.B125 at their *graded* stage, as
required by Certified.LexicalChanges. The analyses fix khed in liṭ,
gor in ṇamul and cai, sphor, vai in ṇic. Their ordinary grade, lexical
identity and suffix grant are inputs. We resolve only the optional
ā of 52–55 and subsequent general puk (7.3.36). The result displays
the root and a possible final p separately. No suffix is printed. -/

inductive GradedRoot where
  | khid | gur | ci | sphur | vi
  deriving DecidableEq

def GradedRoot.key : GradedRoot → Entry
  | .khid => .khidDistress | .gur => .gurRaise | .ci => .ci | .sphur => .sphurMove | .vi => .vi

def GradedRoot.ordinary : GradedRoot → Block
  | .khid => ⟨[.kh],.e,[.d]⟩ | .gur => gor | .ci => ⟨[.c],.ai,[]⟩
  | .sphur => sphor | .vi => ⟨[.v],.ai,[]⟩

def GradedRoot.affix : GradedRoot → Suffix
  | .khid => ⟨.lit,none,[]⟩ | .gur => namul | _ => ni

structure Context where
  verb : GradedRoot
  left : List String := []
  usage : Use := .other
  verse : Bool := false

def licenseA (x : Context) :=
  let e : Environment :=
    {entry := x.verb.key,suffix := x.verb.affix,
     meaning := x.usage,preverbs := x.left,vedic := x.verse}
  let g := x.verb.ordinary
  let q : Grade := ⟨e,g,replaceA g⟩
  gradeRun khid true q || gradeRun raised true q ||
    gradeRun pairNi true q || gradeRun conceive true q

def CanChange (x : Context) : Prop :=
  match x.verb with
  | .khid => x.verse = true
  | .gur => ∃ ps, x.left = ps ++ ["apa"]
  | .ci | .sphur => True
  | .vi => x.usage = .conception

theorem license_iff (x : Context) : licenseA x = true ↔ CanChange x := by
  simp only [licenseA,Bool.or_eq_true,exactKhid.iff_spec,exactRaise.iff_spec,
    exactPairNi.iff_spec,exactConceive.iff_spec]
  cases h : x.verb <;>
    simp [Graded,Realizes,Ec,replaceA,Khid,Raised,PairNi,Conceive,CanChange,
      GradedRoot.key,GradedRoot.affix,GradedRoot.ordinary,ni,namul,gor,sphor,h]

/-- SLP1 transcription, on the two possible vowels of each of
these graded roots. Split off the actual last sound for puk. -/
def expansion (r : GradedRoot) (v : V) : VrddhiBases.Verb :=
  let (key,l,ecChar,tail) := match r with
    | .khid => ("Kid",['K'],'e',['d'])
    | .gur => ("gur",['g'],'o',['r'])
    | .ci => ("ci",['c'],'E',[])
    | .sphur => ("sPur",['s','P'],'o',['r'])
    | .vi => ("vI",['v'],'E',[])
  let t := l ++ (if v == .aa then 'A' else ecChar) :: tail
  {key := key,stem := t.dropLast,final := t.getLast?.getD ' ',
   affix := match r.affix.kind with
     | .ni => ⟨.nic,['R','c'],"Ric"⟩
     | .namul => ⟨.krt,['R','l'],"Ramul"⟩
     | _ => ⟨.nal,['R','l'],"Ral"⟩
   out := t ++ ['p']}

def grades (x : Context) :=
  let g := x.verb.ordinary
  (g :: if licenseA x then [replaceA g] else []).map fun b =>
    (b,VrddhiBases.pukRun (expansion x.verb b.vowel))

def GradeOutput (x : Context) (b : Block) (p : Bool) :=
  (b = x.verb.ordinary ∨ (CanChange x ∧ b = replaceA x.verb.ordinary)) ∧
  (p = true ↔ b.vowel = .aa ∧ b.coda = [] ∧ x.verb.affix.kind = .ni)

private theorem puk_iff (r : GradedRoot) (b : Block)
    (h : b = r.ordinary ∨ b = replaceA r.ordinary) :
    VrddhiBases.pukRun (expansion r b.vowel) = true ↔
      b.vowel = .aa ∧ b.coda = [] ∧ r.affix.kind = .ni := by
  rw [VrddhiBases.exactPuk.iff_spec,VrddhiBases.Puk,VrddhiBases.Effect]
  rcases h with rfl|rfl <;> cases r <;> decide

-- connects: Panini.Certified.LexicalChanges | Panini.Certified.VrddhiBases | grades_iff | Only final ā created on the ci and vī causative branches licenses puk.
theorem grades_iff (x : Context) (b : Block) (p : Bool) :
    (b,p) ∈ grades x ↔ GradeOutput x b p := by
  simp only [grades,List.mem_map,List.mem_cons,List.mem_ite_nil_right,List.mem_singleton,
    Prod.mk.injEq,license_iff,GradeOutput,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨_,h,rfl,rfl⟩
    exact ⟨h,puk_iff _ _ (h.imp_right And.right)⟩
  · rintro ⟨h,t⟩
    exact ⟨b,h,rfl,Bool.eq_iff_iff.mpr ((puk_iff _ _ (h.imp_right And.right)).trans t.symm)⟩

theorem grade_examples :
    grades {verb := .khid,verse := true} =
      [(⟨[.kh],.e,[.d]⟩,false),(⟨[.kh],.aa,[.d]⟩,false)] ∧
    grades {verb := .gur,left := ["apa","pra"]} = [(gor,false)] ∧
    grades {verb := .gur,left := ["apa"]} = [(gor,false),(replaceA gor,false)] ∧
    grades {verb := .sphur} = [(sphor,false),(replaceA sphor,false)] ∧
    grades {verb := .ci} = [(⟨[.c],.ai,[]⟩,false),(⟨[.c],.aa,[]⟩,true)] ∧
    grades {verb := .vi,usage := .conception} = [(⟨[.v],.ai,[]⟩,false),(va,true)] ∧
    grades {verb := .vi,usage := .motion} = [(⟨[.v],.ai,[]⟩,false)] := by decide


/-! ## Vedic hveñ

Certified.VedicLoss compares words with the chosen text convention
**before** the 6.1.108 decision. Keep that evidence attached to the
pre-contraction root. At the following local stage the optional Vedic
non-contraction of 108 is visible as well. No claim that each resulting
continuation will match the final word. We stop before further sandhi. -/
section
open VedicLoss (Invocation Comparison Cited InitialSh callText)
open Sandhi (basic)

def mergeU (next : Sandhi.Letter) (out : List Sandhi.Letter) :=
  Sandhi.vocalized ⟨⟨basic .u,next,true,out⟩,some .v,.atVocalization,true⟩

theorem merge_iff (next : Sandhi.Letter) (out : List Sandhi.Letter)
    (v : Sandhi.Ac next) :
    mergeU next out = true ↔ out = [basic .u] ∨ out = [basic .u,next] := by
  have w : Sandhi.WasGlide ⟨⟨basic .u,next,true,out⟩,some .v,.atVocalization,true⟩ :=
    .inr (.inl ⟨rfl,rfl⟩)
  simp only [mergeU,Sandhi.exactVocalized.iff_spec,Sandhi.Vocalized,w,v,Sandhi.Previous,true_and]

def continuations (r : List Char) :=
  if r == "hue".data || r == "huā".data then
    let next := if r == "hue".data then basic .e else Sandhi.aa
    (if mergeU next [basic .u] then ["hu".data] else []) ++
    (if mergeU next [basic .u,next] then [r] else [])
  else [r]

def invocations (w : VedicLoss.Window Invocation) (a : Invocation) (m : Comparison) :=
  (VedicLoss.calls ⟨w,a,m,[]⟩).flatMap fun r => (continuations r).map (r,·)

def InvocationPath (w : VedicLoss.Window Invocation) (a : Invocation) (m : Comparison)
    (r o : List Char) :=
  w.register = .vedic ∧ a.root = "hveñ" ∧ Cited w a (callText a m r) ∧
  ((InitialSh a ∧ (r = "hue".data ∨ r = "hve".data)) ∨
    (¬InitialSh a ∧ (r = "huā".data ∨ r = "hvā".data))) ∧
  (o = r ∨ ((r = "hue".data ∨ r = "huā".data) ∧ o = "hu".data))

-- connects: Panini.Certified.VedicLoss | Panini.Certified.Sandhi | invocations_iff | Preserve the witnessed live vowel through the separate Vedic contraction choice.
theorem invocations_iff (w : VedicLoss.Window Invocation) (a : Invocation) (m : Comparison)
    (r o : List Char) :
    (r,o) ∈ invocations w a m ↔ InvocationPath w a m r o := by
  have go (s : List Char) :
      s ∈ VedicLoss.calls ⟨w,a,m,[]⟩ ↔ VedicLoss.Calling ⟨w,a,m,s⟩ := by
    rw [← VedicLoss.exactVedicCall.iff_spec,VedicLoss.call,List.contains_iff_mem]
    rfl
  have cont : o ∈ continuations r ↔
      o = r ∨ ((r = "hue".data ∨ r = "huā".data) ∧ o = "hu".data) := by
    unfold continuations
    simp only [Bool.or_eq_true,beq_iff_eq]
    split
    · rename_i h
      have v : Sandhi.Ac (if r = "hue".data then basic .e else Sandhi.aa) := by
        split <;> exact .inr (.inl (by simp))
      simp [merge_iff _ _ v,h,or_comm]
    · rename_i h
      simp [h]
  simp only [invocations,List.mem_flatMap,List.mem_map,Prod.mk.injEq,exists_eq_right,
    exists_eq_right',go,cont,VedicLoss.Calling,InvocationPath]
  simp [cont,and_assoc,and_comm,and_left_comm]

theorem cited_examples :
    invocations VedicLoss.indra.frame VedicLoss.middle .joinedPresent =
      [("huā".data,"hu".data),("huā".data,"huā".data)] ∧
    invocations VedicLoss.maruts.frame VedicLoss.active .joinedPresent =
      [("hve".data,"hve".data)] ∧
    invocations VedicLoss.indra.frame VedicLoss.active .joinedPresent = [] := by decide
end


/-! ## ṛ before a final consonant

For a direct, non-kit jhal branch compute am and the subsequent yaṇ
at the internal junction (Batch.B125.am_obligatory and am_optional).
A low accent never makes the two named roots optional. The other
constructor takes the rest of the lexicon, with the original accent.
The input affix already includes any actual iṭ. An empty list means
no offer by 58–59. Further grade and final consonant edits are outside. -/
section
open B126 (Form Phone)
open Sandhi (basic)

inductive Rhotic where
  | release | see
  | other (front : Form) (last : Phone) (accent : Accent)

def Rhotic.front : Rhotic → Form
  | .release => [.p .s] | .see => [.p .d] | .other xs _ _ => xs

def Rhotic.last : Rhotic → Phone
  | .release => .p .j | .see => .p .«ś» | .other _ c _ => c

def Rhotic.key : Rhotic → Identity
  | .release => .srjRelease | .see => .drsSee | .other .. => .other

def Rhotic.old (r : Rhotic) := r.front ++ [.p .«ṛ»,r.last]
def Rhotic.added (r : Rhotic) := r.front ++ [.p .«ṛ»,.p .a,r.last]
def Rhotic.joined (r : Rhotic) := r.front ++ [.p .r,.p .a,r.last]

def admitAm (r : Rhotic) (a : Approach) (o : Form) :=
  match r with
  | .other xs c pitch => optionalAm ⟨.other,pitch,xs,.p .«ṛ»,c,a,o⟩
  | _ => compulsory ⟨r.key,a,o⟩

def LowOther : Rhotic → Prop
  | .other _ _ pitch => pitch = .low
  | _ => False

def Eligible : Rhotic → Prop
  | .other _ _ pitch => pitch = .low
  | _ => True

theorem am_iff (r : Rhotic) (a : Approach) (o : Form) (h : r.last.hal = true) :
    admitAm r a o = true ↔ AmSite a ∧
      ((Eligible r ∧ o = r.added) ∨ (LowOther r ∧ o = r.old)) := by
  have hv : r.last.vowel = false := by
    cases e : r.last with
    | p sym => rw [e] at h; cases sym <;> first | rfl | contradiction
    | _ => rw [e] at h; contradiction
  cases r <;>
    simp [admitAm,exactCompulsory.iff_spec,exactOptionalAm.iff_spec,FreeAm,Compulsory,
      Rhotic.key,Eligible,LowOther,Rhotic.added,Rhotic.old,Rhotic.front,Rhotic.last] at *
  simp [h,hv,and_assoc,and_left_comm,and_comm,or_comm,and_or_left]

def glideR (next : Phone) :=
  Sandhi.beforeVowel Sandhi.yan
    ⟨basic .«ṛ»,.ordinary next,true,[basic .r,.ordinary next]⟩

theorem glide_iff (next : Phone) :
    glideR next = true ↔ Sandhi.Ac (.ordinary next) := by
  rw [glideR,Sandhi.exactGlide.iff_spec,Sandhi.BeforeVowel]
  exact (and_iff_right rfl).trans
    (and_iff_left ⟨.«ṛ»,[basic .r],rfl,by simp [Sandhi.yanRows],rfl⟩)

def augmented (r : Rhotic) (a : Approach) : List Form :=
  if r.last.hal then
    (if admitAm r a r.old then [r.old] else []) ++
    (if admitAm r a r.added && glideR (.p .a) then [r.joined] else [])
  else []

-- connects: Panini.Certified.LexicalChanges | Panini.Certified.Sandhi | augmented_iff | Only an inserted a supplies the internal vowel contact for ṛ to r.
theorem augmented_iff (r : Rhotic) (a : Approach) (o : Form) :
    o ∈ augmented r a ↔ r.last.hal = true ∧ AmSite a ∧
      ((LowOther r ∧ o = r.old) ∨ (Eligible r ∧ o = r.joined)) := by
  have d : r.old ≠ r.added := by
    intro eq
    have l := congrArg List.length eq
    simp [Rhotic.old,Rhotic.added] at l
  have g : glideR (.p .a) = true := (glide_iff _).mpr (.inl (by simp [Sandhi.basic]))
  by_cases h : r.last.hal = true
  · simp [augmented,h,am_iff r a _ h,g,d,Ne.symm d,List.mem_ite_nil_right,and_assoc,and_or_left]
  · simp [augmented,h]

def trp : Rhotic := .other [.p .t] (.p .p) .low

theorem am_examples :
    augmented .release tumun = [[.p .s,.p .r,.p .a,.p .j]] ∧
    augmented .see tumun = [[.p .d,.p .r,.p .a,.p .«ś»]] ∧
    augmented trp tumun = [trp.old,trp.joined] ∧
    augmented .see {tumun with level := .outer} = [] ∧
    augmented trp {tumun with suffix.markers := [.k]} = [] ∧
    augmented trp {tumun with suffix.body := .p .i :: tumun.suffix.body} = [] := by decide
end


/-! ## Two histories of śīrṣan

The dictionary may already license either spelling of 'head'.
Project only these two entries. Before the proposed secondary affix,
only a lexical śiras can supply a **substitution**. The unchanged
śīrṣan history remains independent of that trigger. We include the
identity fallback for śiras when neither 61 nor 62 has a target.
See the introduction to those rules in Certified.LexicalChanges on
elided interveners and the special hair reading. -/
section
open B126 (Form Affix shiras shiirshan shiirsha)

structure Head where
  register : B125.Register
  lexicon : B125.Lexicon
  left : Form
  between : List Affix
  next : Affix
  hair : Bool

def site (x : Head) (b : Form) : HeadSite :=
  ⟨x.left,shiras,x.between,x.next,x.hair,x.left ++ b⟩

def heads (x : Head) : List (String × Form) :=
  let source := fun stem => lookup ⟨x.register,x.lexicon,"head",stem⟩
  let yRule := chooseHead (site x shiirshan)
  let vowelRule := vowelHead (site x shiirsha)
  (if source "śīrṣan" then [("śīrṣan",x.left ++ shiirshan)] else []) ++
  (if source "śiras" then
    (if yRule then [("śiras",x.left ++ shiirshan)] else []) ++
    (if vowelRule then [("śiras",x.left ++ shiirsha)] else []) ++
    (if chooseHead (site x shiras) || !(yRule || vowelRule) then
      [("śiras",x.left ++ shiras)] else [])
   else [])

def BeforeY (x : Head) :=
  x.between = [] ∧ x.next.family = .taddhita ∧ x.next.body.head? = some (.p .y)

def BeforeVowel (x : Head) :=
  x.between = [] ∧ x.next.family = .taddhita ∧
    (∃ v tail, x.next.body = v :: tail ∧ v.vowel = true)

def HeadReading (x : Head) (lemma : String) (o : Form) :=
  ((lemma = "śīrṣan" ∧ ("śīrṣan" ∈ x.lexicon "head" ∨ x.register = .vedic)) ∧
      o = x.left ++ shiirshan) ∨
  ("śiras" ∈ x.lexicon "head" ∧ lemma = "śiras" ∧
    ((BeforeY x ∧ o = x.left ++ shiirshan) ∨
     (BeforeVowel x ∧ o = x.left ++ shiirsha) ∨
     (((BeforeY x ∧ x.hair = true) ∨ ¬(BeforeY x ∨ BeforeVowel x)) ∧
        o = x.left ++ shiras)))

theorem heads_iff (x : Head) (lemma : String) (o : Form) :
    (lemma,o) ∈ heads x ↔ HeadReading x lemma o := by
  have d : shiras ≠ shiirshan := by decide
  have hy : chooseHead (site x shiirshan) = true ↔ BeforeY x := by
    simp [exactHeadY.iff_spec,HeadY,site,BeforeY]
  have hr : chooseHead (site x shiras) = true ↔ BeforeY x ∧ x.hair = true := by
    simp [exactHeadY.iff_spec,HeadY,site,BeforeY,d,and_assoc]
  have hv : vowelHead (site x shiirsha) = true ↔ BeforeVowel x := by
    simp [exactHeadVowel.iff_spec,HeadVowel,site,BeforeVowel]
  simp only [heads,List.mem_append,List.mem_ite_nil_right,List.mem_singleton,Prod.mk.injEq,
    Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,hy,hr,hv,
    exactLexicon.iff_spec,LicensedStem,HeadReading]
  simp [and_or_left,and_assoc,and_comm,and_left_comm,or_assoc]

def hairSite : Head := ⟨.vedic,fun _ => ["śiras"],[],[],yat,true⟩

theorem head_examples :
    heads hairSite = [("śīrṣan",shiirshan),("śiras",shiirshan),("śiras",shiras)] ∧
    heads {hairSite with register := .ordinary,hair := false} = [("śiras",shiirshan)] ∧
    heads {hairSite with next := inj} = [("śīrṣan",shiirshan),("śiras",shiirsha)] ∧
    heads {hairSite with between := [inj]} = [("śīrṣan",shiirshan),("śiras",shiras)] ∧
    heads {hairSite with lexicon := fun _ => []} = [("śīrṣan",shiirshan)] := by decide
end


/-! ## The weak stem as evidence for a case accent

The thirteen keys and āsya reading are those of 6.1.63 in
Certified.LexicalChanges. We keep both stems and report whether the
**particular** accent proposal of 6.1.171 succeeds. That reading
uses just the first six substitutes, as in Certified.AccentRemainders.
The analyst supplies the live SLP1 stem, ending, strong designation
and pitches at the accent stage for each branch. For example a further
deletion may have affected the stem. The key for 171 is recovered
from the earlier substitution, never from that later spelling.
No jhal prohibition or final pitch selection here. -/

structure Tier where
  stem : String
  ending : String
  strong : Bool
  prior : B132.Pattern
  result : B132.Pattern

structure Inflection where
  key : WeakKey
  row : Fin 7
  column : Fin 3
  evidence : String → Tier

/-- Transliteration on the inventory of replacement stems only. -/
def slpKey (s : String) := String.mk (s.data.map fun c => match c with
  | 'ā' => 'A' | 'ṛ' => 'f' | 'ś' => 'S' | 'ṣ' => 'z' | 'ū' => 'U' | _ => c)

def accentAsk (x : Inflection) (s : String) : AccentBases.Ask :=
  let t := x.evidence s
  ⟨{base := t.stem,ending := t.ending,caseNo := x.row.val + 1,
    key := slpKey s,strong := t.strong},t.result⟩

def additional (x : Inflection) (s : String) :=
  s != x.key.text && AccentRemainders.additional
    ⟨accentAsk x s,.substitution63,(x.evidence s).prior⟩

def weakAccents (x : Inflection) :=
  (weakProposals ⟨x.key,some (x.row,x.column),""⟩).map fun s => (s,additional x s)

def WeakReading (x : Inflection) (s : String) :=
  ((x.row.val = 1 ∧ x.column.val = 2) ∨ 2 ≤ x.row.val) ∧
  ∃ alt, Corresponds x.key alt ∧ (s = x.key.text ∨ s = alt)

def CaseAccent (x : Inflection) (s : String) :=
  s ≠ x.key.text ∧ s ∈ ["pad","dat","nas","mās","hṛd","niś"] ∧
  (x.evidence s).strong = false ∧
  (∃ pre, (x.evidence s).prior = pre ++ [.udatta]) ∧
  AccentBases.EndingHigh (accentAsk x s)

theorem replacement_range (k : WeakKey) (s : String) (h : Corresponds k s) :
    (slpKey s = "pad" ∨ slpKey s = "dat" ∨ slpKey s = "nas" ∨
     slpKey s = "mAs" ∨ slpKey s = "hfd" ∨ slpKey s = "niS") ↔
     s ∈ ["pad","dat","nas","mās","hṛd","niś"] := by
  cases k <;> simp only [Corresponds] at h <;> first | contradiction | subst s; decide

theorem accent_iff (x : Inflection) (s : String) (h : WeakReading x s) :
    additional x s = true ↔ CaseAccent x s := by
  rw [additional,Bool.and_eq_true,bne_iff_ne,AccentRemainders.exactAdditional.iff_spec,
    CaseAccent]
  apply and_congr_right
  intro d
  obtain ⟨alt,ha,hs⟩ := h.2
  have r := replacement_range x.key s (by rw [hs.resolve_left d]; exact ha)
  have sup : AccentBases.Sup (accentAsk x s).f := by
    simp only [AccentBases.Sup,accentAsk]
    omega
  simp only [AccentRemainders.Additional,AccentRemainders.Weak,sup,true_and,
    AccentRemainders.FinalHigh,AccentRemainders.NamedBase]
  simp [accentAsk,r,and_assoc,and_left_comm,and_comm]

-- connects: Panini.Certified.LexicalChanges | Panini.Certified.AccentRemainders | weakAccents_iff | Recover the substitution history and use its key for the pad through niś range at the accent stage.
theorem weakAccents_iff (x : Inflection) (s : String) (b : Bool) :
    (s,b) ∈ weakAccents x ↔ WeakReading x s ∧ (b = true ↔ CaseAccent x s) := by
  have proposals : s ∈ weakProposals ⟨x.key,some (x.row,x.column),""⟩ ↔ WeakReading x s := by
    change s ∈ weakProposals ⟨x.key,some (x.row,x.column),s⟩ ↔ _
    rw [← List.contains_iff_mem]
    change weakRun ⟨x.key,some (x.row,x.column),s⟩ = true ↔ _
    simp [exactWeak.iff_spec,WeakLaw,WeakReading]
    intros
    exact ⟨by rintro ⟨_,_,⟨rfl,rfl⟩,he⟩; exact he,fun he => ⟨_,_,⟨rfl,rfl⟩,he⟩⟩
  simp only [weakAccents,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,rfl,rfl⟩
    exact ⟨proposals.mp h,accent_iff _ _ (proposals.mp h)⟩
  · rintro ⟨h,t⟩
    exact ⟨s,proposals.mpr h,rfl,Bool.eq_iff_iff.mpr ((accent_iff _ _ h).trans t.symm)⟩

/-- Contrast tests hold the accent evidence fixed across the two
origins, even giving the unaltered history the very same spelling.
The tier illustrates the substitute, as in the pad and asn tests
of Certified.AccentRemainders. This tests resistance to homophony,
without predicting the realization of the original stem. -/
def instrumental (k : WeakKey) (stem : String) : Inflection :=
  ⟨k,2,0,fun _ => ⟨stem,"A",false,[.udatta],[.low,.udatta]⟩⟩

theorem accent_examples :
    weakAccents (instrumental .pada "pad") = [("pāda",false),("pad",true)] ∧
    weakAccents (instrumental .nisa "niS") = [("niśā",false),("niś",true)] ∧
    weakAccents (instrumental .asrj "asn") = [("asṛj",false),("asan",false)] ∧
    weakAccents (instrumental .asya "Asn") = [("āsya",false),("āsan",false)] ∧
    weakAccents (instrumental .asana "Asn") = [] ∧
    weakAccents {instrumental .pada "pad" with
      evidence := fun _ => ⟨"pad","A",false,[.low],[.low,.udatta]⟩} =
        [("pāda",false),("pad",false)] ∧
    weakAccents {instrumental .pada "pad" with row := 1,column := 1} = [] := by decide

end Panini.Whole.LexicalAlternants
