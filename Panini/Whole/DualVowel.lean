import Panini.Whole.Attachment
import Panini.Certified.VowelJunctions
import Panini.Batch.B008

/-!
# Direct dual and accusative contrasts on high-vowel stems

Take an analyzed ordinary nominal, segmented before i, u, ī or ū.
The two short classes have masculine or feminine agreement. The two
long finals here are regular feminine stems like kumārī and brahmabandhū.
The body is opaque. Its lexical legitimacy, regular declension and the
assigned case are inputs. This excludes roots with special alternations,
strī, pronouns, neuters, address, compounds requiring further edits and
the short-a and āP studies. The output is a word at pause without accent.

Classical nominative and accusative dual plus accusative singular and
plural. Vedic mode is limited to the direct dual under 6.1.106 with
ordinary au or auṭ. It predicts local options, not textual attestation
or other Vedic endings. No jas, ṅit, 6.1.108–113 or external sandhi.
The independent 6.1.104 bar cannot arise on these four finals.

Kāśikā on 6.1.77, 102–107, especially agnī, vāyū, kumāryau, the two
vārāhī readings, agnim versus agnīn and the feminine contrast to 103.
The numeral and recital come from Whole.Attachment. B008 distinguishes
the final ṭ marker of auṭ from protected m and s, and removes initial ś.
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/6/01/
* https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/1/03/
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.2.htm
-/

namespace Panini.Whole.DualVowel
open Batch Certified
open B063 (Case Count)
open Sandhi (Letter basic ii uu)
open VowelJunctions (CaseSite CaseForm)

inductive Series where | i | u
  deriving DecidableEq

inductive Class where | shortM | shortF | longF
  deriving DecidableEq

structure Stem where
  body : String
  series : Series
  cls : Class
  deriving DecidableEq

def Stem.large (s : Stem) := s.cls == .longF
def Stem.male (s : Stem) := s.cls == .shortM
def Stem.strong (s : Stem) := if s.series == .i then ii else uu
def Stem.weak (s : Stem) := if s.series == .i then basic .i else basic .u
def Stem.last (s : Stem) := if s.large then s.strong else s.weak
def Stem.glide (s : Stem) := if s.series == .i then basic .y else basic .v

def Stem.lengthened (s : Stem) : Char := if s.series == .i then 'ī' else 'ū'
def Stem.original (s : Stem) : Char :=
  if s.large then s.lengthened else if s.series == .i then 'i' else 'u'
def Stem.semi (s : Stem) : Char := if s.series == .i then 'y' else 'v'
def Stem.withTail (s : Stem) (cs : List Char) := String.mk (s.body.toList ++ cs)

structure Request where
  stem : Stem
  cas : Case
  count : Nat
  vedic : Bool := false

inductive Ending where
  | dual (acc vedic : Bool)
  | am | shas
  deriving DecidableEq

def Ending.cas : Ending → Case
  | .dual false _ => .nom
  | _ => .acc

def Ending.num : Ending → Count
  | .dual .. => .du
  | .am => .sg
  | .shas => .pl

def Ending.verse : Ending → Bool
  | .dual _ v => v
  | _ => false

def Ending.form : Ending → CaseForm
  | .dual false _ => .au
  | .dual true _ => .aut
  | .am => .am
  | .shas => .shas

def Ending.taught : Ending → List B008.Phone
  | .dual false _ => [B008.oral .au]
  | .dual true _ => [B008.oral .au,.c (.stop .retroflex .voiceless)]
  | .am => [B008.oral .a,.c (.stop .labial .nasal)]
  | .shas => [.c .sh,B008.oral .a,.c .s]

/-- Only the four overt phones can survive these scripts. An unexpected
phone makes the contact fail instead of supplying a default vowel. -/
def translate : B008.Phone → Letter
  | .v .a .unspecified false => basic .a
  | .v .au .unspecified false => basic .au
  | .c .s => basic .s
  | .c (.stop .labial .nasal) => basic .m
  | _ => .accessory

def Ending.exposed (e : Ending) :=
  (B008.surface (.affix false true) e.taught).map translate

def Ending.spoken : Ending → List Letter
  | .dual .. => [basic .au]
  | .am => [basic .a,basic .m]
  | .shas => [basic .a,basic .s]

theorem exposure (e : Ending) : e.exposed = e.spoken := by
  cases e with
  | dual a _ => cases a <;> rfl
  | _ => rfl

structure Contact where
  stem : Stem
  ending : Ending
  deriving DecidableEq

/-- The index, citation and exposed phones are all retained as evidence. -/
abbrev Mark := Nat × String × List Letter

def Fits (x : Request) (e : Ending) :=
  x.cas = e.cas ∧ Nominal.Numbered x.count e.num ∧ x.vedic = e.verse

def pick : Case → Count → Bool → Option Ending
  | .nom,.du,v => some (.dual false v)
  | .acc,.du,v => some (.dual true v)
  | .acc,.sg,false => some .am
  | .acc,.pl,false => some .shas
  | _,_,_ => none

theorem pick_iff (c : Case) (n : Count) (v : Bool) (e : Ending) :
    pick c n v = some e ↔ c = e.cas ∧ n = e.num ∧ v = e.verse := by
  cases e with
  | dual a b =>
    cases a <;> cases c <;> cases n <;> cases v <;>
      simp [pick,Ending.cas,Ending.num,Ending.verse]
  | _ => cases c <;> cases n <;> cases v <;> decide

def choose (x : Request) :=
  (Integration.NumberCase.number? x.count).bind fun n => pick x.cas n x.vedic

theorem choose_iff (x : Request) (e : Ending) : choose x = some e ↔ Fits x e := by
  simp only [choose,Option.bind_eq_some,Nominal.column,pick_iff,Fits]
  exact ⟨fun ⟨_,k,h,rfl,v⟩ => ⟨h,k,v⟩,fun ⟨h,k,v⟩ => ⟨_,k,h,rfl,v⟩⟩

def record (x : Request) (e : Ending) : Mark :=
  ((Nominal.cellIndex x.cas e.num).val,
   Nominal.notationOf (Nominal.recorded x.cas e.num),e.exposed)

def mark (x : Request) (e : Ending) : Mark :=
  (Feminines.index x.cas e.num,B063.sup x.cas e.num,e.spoken)

def attach (x : Request) : Option (Mark × Contact) := do
  let e ← choose x
  let b := x.stem.withTail [x.stem.original]
  let r := record x e
  guard (Nominal.acceptsNumber x.cas x.count e.num)
  guard (Feminines.inflect ⟨.stem,b,x.cas,e.num,b,r.2.1⟩)
  return (r,⟨x.stem,e⟩)

def Attached (x : Request) (r : Mark) (c : Contact) :=
  Fits x c.ending ∧ c.stem = x.stem ∧ r = mark x c.ending

-- connects: Panini.Whole.Attachment | Panini.Certified.Feminines | attach_iff | Select the indexed suP cell from the count, check its citation and retain the actually unmarked contact.
theorem attach_iff (x : Request) (r : Mark) (c : Contact) :
    (r,c) ∈ (attach x).toList ↔ Attached x r c := by
  have eq (e : Ending) : record x e = mark x e := by
    obtain ⟨i,u,_⟩ := Nominal.recitations x.cas e.num
    rw [record,i,u,exposure,mark]
  have selected : attach x = (choose x).map (fun e => (mark x e,⟨x.stem,e⟩)) := by
    unfold attach
    cases h : choose x with
    | none => rfl
    | some e =>
      have hn := (Nominal.number_iff x.cas x.count e.num).mpr ((choose_iff _ _).mp h).2.1
      simp [eq,mark,hn,Feminines.exactSup.iff_spec,Feminines.isInflection,
        Feminines.Nominal,guard]
  rw [selected]
  rcases c with ⟨s,e⟩
  simp only [Option.mem_toList,Option.mem_def,Option.map_eq_some',choose_iff,
    Prod.mk.injEq,Contact.mk.injEq,Attached]
  constructor
  · rintro ⟨_,k,h,t,rfl⟩
    exact ⟨k,t.symm,h.symm⟩
  · rintro ⟨k,rfl,rfl⟩
    exact ⟨_,k,rfl,rfl,rfl⟩

def attachment : Pass Request Mark Contact where
  accepts x := ∃ e, Fits x e
  allows := Attached
  run x := (attach x).toList
  checked := attach_iff
  progress x :=
    ⟨fun ⟨e,h⟩ => ⟨mark x e,⟨x.stem,e⟩,h,rfl,rfl⟩,fun ⟨_,c,h⟩ => ⟨c.ending,h.1⟩⟩

/-! The same source positions feed the proposed merger, the prohibition
(which leaves both positions intact), and yaṇ on that released contact. -/

def site (s : Stem) (e : Ending) (out : List Letter) : CaseSite :=
  ⟨e.form,⟨s.last,e.exposed.headD .accessory,true,out⟩,e.verse⟩

def merged (s : Stem) (e : Ending) := site s e [s.strong]
def intact (s : Stem) (e : Ending) :=
  site s e [s.last,e.exposed.headD .accessory]

theorem direct (s : Stem) (e : Ending) :
    VowelJunctions.contraction (merged s e) = true := by
  rw [VowelJunctions.exactDirect.iff_spec]
  refine ⟨⟨rfl,?_,?_,?_⟩,s.strong,?_,rfl⟩
  · cases e with
    | dual a _ => cases a <;> simp [merged,site,VowelJunctions.FirstTwo,Ending.form]
    | _ => simp [merged,site,VowelJunctions.FirstTwo,Ending.form]
  · change Sandhi.Ak s.last
    rcases s with ⟨_,p,k⟩
    cases p <;> cases k <;>
      simp [Stem.last,Stem.large,Stem.strong,Stem.weak,Sandhi.Ak,Sandhi.Family,
        Sandhi.Long,Sandhi.Letter.base,B126.Phone.radical,Sandhi.basic,ii,uu,Sandhi.aa,Sandhi.rr]
  · change Sandhi.Ac (e.exposed.headD .accessory)
    rw [exposure]
    cases e with
    | dual _ _ => exact Or.inr (Or.inl (by decide : Sandhi.Long (basic .au)))
    | _ => exact Or.inl (by decide)
  · change Sandhi.Family s.last s.strong
    rcases s with ⟨_,p,k⟩
    cases p <;> cases k <;>
      simp [Stem.last,Stem.large,Stem.strong,Stem.weak,Sandhi.Ak,Sandhi.Family,
        Sandhi.Long,Sandhi.Letter.base,B126.Phone.radical,Sandhi.basic,ii,uu,Sandhi.aa,Sandhi.rr]

theorem blocked (s : Stem) (a v : Bool) :
    VowelJunctions.noLong (intact s (.dual a v)) = true ↔ s.cls = .longF := by
  rw [VowelJunctions.exactNoLong.iff_spec]
  have hs := ((VowelJunctions.exactDirect.iff_spec _).mp (direct s (.dual a v))).1
  have ic : VowelJunctions.Ic (intact s (.dual a v)).w.y := by
    refine ⟨.au,?_,by decide⟩
    cases a <;> rfl
  have h : Sandhi.Long s.last ↔ s.cls = .longF := by
    rcases s with ⟨_,p,k⟩
    cases p <;> cases k <;>
      simp [Stem.last,Stem.large,Stem.strong,Stem.weak,Sandhi.Ak,Sandhi.Family,
        Sandhi.Long,Sandhi.Letter.base,B126.Phone.radical,Sandhi.basic,ii,uu,Sandhi.aa,Sandhi.rr]
  exact ⟨fun t => h.mp t.1.2.1, fun k => ⟨⟨hs,h.mpr k,Or.inr ic⟩,rfl⟩⟩

theorem restored (s : Stem) (a v : Bool) :
    VowelJunctions.verseLong (merged s (.dual a v)) = true ↔
      v = true ∧ s.cls = .longF := by
  rw [VowelJunctions.exactVerseLong.iff_spec]
  have b := (VowelJunctions.exactNoLong.iff_spec (intact s (.dual a v))).symm.trans
    (blocked s a v)
  have m := ((VowelJunctions.exactDirect.iff_spec _).mp (direct s (.dual a v))).2
  exact ⟨fun ⟨hv,k,_⟩ => ⟨hv,b.mp ⟨k,rfl⟩⟩,
    fun ⟨hv,k⟩ => ⟨hv,(b.mpr k).1,Or.inr m⟩⟩

def released (s : Stem) (a v : Bool) :=
  let w := (intact s (.dual a v)).w
  {w with out := [s.glide,w.y]}

theorem glide (s : Stem) (a v : Bool) :
    Sandhi.beforeVowel Sandhi.yan (released s a v) = true := by
  rw [Sandhi.exactGlide.iff_spec]
  refine ⟨rfl,Or.inr (Or.inl ?_),?_⟩
  · cases a <;> exact (by decide : Sandhi.Long (basic .au))
  · rcases s with ⟨_,p,k⟩
    cases p
    · refine ⟨.i,[basic .y],?_,by decide,rfl⟩
      cases k <;> rfl
    · refine ⟨.u,[basic .v],?_,by decide,rfl⟩
      cases k <;> rfl

def retained (s : Stem) : Sandhi.Nominal :=
  ⟨(site s .am [s.last]).w,.am,false⟩

theorem keep (s : Stem) : Sandhi.accusative (retained s) = true := by
  rw [Sandhi.exactAm.iff_spec]
  have h := ((VowelJunctions.exactDirect.iff_spec _).mp (direct s .am)).1
  exact ⟨rfl,h.2.2.1,rfl,rfl,Or.inl rfl⟩

def nasal (s : Stem) : VowelJunctions.FinalS :=
  let m := merged s .shas
  ⟨m,.purva,if s.male then .masculine else .feminine,
    Ending.shas.exposed.tail,m.w.out ++ [basic .n]⟩

theorem nasal_iff (s : Stem) :
    VowelJunctions.changeS (nasal s) = true ↔ s.cls = .shortM := by
  rw [VowelJunctions.exactFinalN.iff_spec]
  obtain ⟨hs,z,f,hz⟩ := (VowelJunctions.exactDirect.iff_spec _).mp (direct s .shas)
  have gender : (nasal s).gender = .masculine ↔ s.cls = .shortM := by
    simp [nasal,Stem.male]
  constructor
  · intro h
    exact gender.mp h.2.2.2.1
  · intro h
    refine ⟨rfl,hs,rfl,gender.mpr h,rfl,z,f,hz,?_⟩
    change (merged s .shas).w.out ++ [basic .n] = _
    rw [hz]
    rfl

/-- The restricted transcription is used only on the emitted windows.
Every call below is proved to realize the precise letters of the reading. -/
def letters (xs : List Letter) : List Char :=
  xs.flatMap fun x => match x with
  | .ordinary (.p .i) => ['i']
  | .ordinary (.p .u) => ['u']
  | .ordinary .ii => ['ī']
  | .ordinary .uu => ['ū']
  | .ordinary (.p .y) => ['y']
  | .ordinary (.p .v) => ['v']
  | .ordinary (.p .au) => ['a','u']
  | .ordinary (.p .m) => ['m']
  | .ordinary (.p .n) => ['n']
  | _ => []

inductive Move where
  | joint | yan | original | nasalN | finalS
  deriving DecidableEq

def finish (c : Contact) : List (Move × String) :=
  let s := c.stem
  let m := merged s c.ending
  match c.ending with
  | .dual a v =>
    let openPair := VowelJunctions.noLong (intact s c.ending)
    let g := released s a v
    if VowelJunctions.contraction m then
      (if !openPair || VowelJunctions.verseLong m then
        [(.joint,s.withTail (letters m.w.out))] else []) ++
      (if openPair && Sandhi.beforeVowel Sandhi.yan g then
        [(.yan,s.withTail (letters g.out))] else [])
    else []
  | .am =>
    if Sandhi.accusative (retained s) then
      [(.original,s.withTail (letters ((retained s).w.out ++ c.ending.exposed.tail)))]
    else []
  | .shas =>
    if VowelJunctions.contraction m && c.ending.exposed.tail == [basic .s] then
      if VowelJunctions.changeS (nasal s) then
        [(.nasalN,s.withTail (letters (nasal s).result))]
      else
        (Conflict.Transfer.Trace.finish (s.body.toList ++ letters m.w.out)).toList.map
          fun w => (.finalS,w)
    else []

/-- Independent criterion on grammatical quantity, gender, ending and
register. No Boolean proposal, competition procedure or script occurs here. -/
def Reading (c : Contact) (t : Move) (w : String) : Prop :=
  let s := c.stem
  match c.ending with
  | .dual _ v =>
    ((s.cls ≠ .longF ∨ v = true) ∧ t = .joint ∧ w = s.withTail [s.lengthened]) ∨
    (s.cls = .longF ∧ t = .yan ∧ w = s.withTail [s.semi,'a','u'])
  | .am => t = .original ∧ w = s.withTail [s.original,'m']
  | .shas =>
    (s.cls = .shortM ∧ t = .nasalN ∧ w = s.withTail [s.lengthened,'n']) ∨
    (s.cls ≠ .shortM ∧ t = .finalS ∧ w = s.withTail [s.lengthened,'ḥ'])

private theorem long_text (s : Stem) (e : Ending) :
    letters (merged s e).w.out = [s.lengthened] := by
  rcases s with ⟨_,p,_⟩
  cases p <;> rfl

private theorem glide_text (s : Stem) (a v : Bool) :
    letters (released s a v).out = [s.semi,'a','u'] := by
  rcases s with ⟨_,p,_⟩
  cases a <;> cases p <;> rfl

theorem dual (s : Stem) (a v : Bool) :
    finish ⟨s,.dual a v⟩ =
    (if s.cls ≠ .longF ∨ v = true then [(.joint,s.withTail [s.lengthened])] else []) ++
    (if s.cls = .longF then [(.yan,s.withTail [s.semi,'a','u'])] else []) := by
  by_cases h : s.cls = .longF <;> cases v <;>
    simp [finish,direct,glide,blocked,restored,← Bool.not_eq_true,h,glide_text,long_text]

theorem singular (s : Stem) :
    finish ⟨s,.am⟩ = [(.original,s.withTail [s.original,'m'])] := by
  simp only [finish,keep,if_true]
  rcases s with ⟨_,p,k⟩
  cases p <;> cases k <;> rfl

theorem plural (s : Stem) :
    finish ⟨s,.shas⟩ =
    if s.cls = .shortM then [(.nasalN,s.withTail [s.lengthened,'n'])]
    else [(.finalS,s.withTail [s.lengthened,'ḥ'])] := by
  have n : letters (nasal s).result = [s.lengthened,'n'] := by
    rcases s with ⟨_,p,_⟩
    cases p <;> rfl
  have t : Ending.shas.exposed.tail = [basic .s] := rfl
  by_cases h : s.cls = .shortM <;>
    simp [finish,t,direct,nasal_iff,h,n,long_text,Conflict.Transfer.Trace.final_s,
      Stem.withTail]

-- connects: Panini.Certified.VowelJunctions | Panini.Certified.Sandhi | finish_iff | Carry the dual prohibition into yaṇ or the Vedic restoration, and compare am and gender-sensitive śas at pause.
theorem finish_iff (c : Contact) (t : Move) (w : String) :
    (t,w) ∈ finish c ↔ Reading c t w := by
  rcases c with ⟨s,e⟩
  cases e with
  | dual a v => simp [dual,List.mem_ite_nil_right,Reading]
  | am => simp [singular,Reading]
  | shas =>
    by_cases h : s.cls = .shortM <;> simp [plural,Reading,h]

theorem width (c : Contact) : (finish c).length =
    if c.ending.verse = true ∧ c.stem.cls = .longF then 2 else 1 := by
  rcases c with ⟨s,e⟩
  cases e with
  | dual a v =>
    by_cases h : s.cls = .longF <;> cases v <;> simp [dual,Ending.verse,h]
  | am => simp [singular,Ending.verse]
  | shas => by_cases h : s.cls = .shortM <;> simp [plural,Ending.verse,h]

def junction : Pass Contact Move String where
  accepts _ := True
  allows := Reading
  run := finish
  checked := finish_iff
  progress c := by
    refine ⟨fun _ => ?_,fun _ => trivial⟩
    have n := width c
    cases h : finish c with
    | nil => rw [h] at n; split at n <;> contradiction
    | cons z zs => exact ⟨z.1,z.2,(finish_iff _ _ _).mp (by simp [h])⟩

abbrev History := Mark × Contact × Move

def grammar : Pass Request History String :=
  attachment.chain junction (fun _ _ _ _ => trivial)

def License (x : Request) (h : History) (w : String) :=
  Attached x h.1 h.2.1 ∧ Reading h.2.1 h.2.2 w

def Domain (x : Request) :=
  (x.count = 2 ∧ (x.cas = .nom ∨ x.cas = .acc)) ∨
  (x.vedic = false ∧ x.cas = .acc ∧ (x.count = 1 ∨ 3 ≤ x.count))

theorem domain_iff (x : Request) : Domain x ↔ ∃ e, Fits x e := by
  constructor
  · rintro (⟨n,h|h⟩|⟨v,h,n|n⟩)
    · exact ⟨.dual false x.vedic,h,n,rfl⟩
    · exact ⟨.dual true x.vedic,h,n,rfl⟩
    · exact ⟨.am,h,n,v⟩
    · exact ⟨.shas,h,n,v⟩
  · rintro ⟨e,h,k,v⟩
    cases e with
    | dual a _ =>
      cases a
      · exact Or.inl ⟨k,Or.inl h⟩
      · exact Or.inl ⟨k,Or.inr h⟩
    | am => exact Or.inr ⟨v,h,Or.inl k⟩
    | shas => exact Or.inr ⟨v,h,Or.inr k⟩

-- connects: Panini.Whole.Attachment | Panini.Certified.VowelJunctions | sound_complete | From arbitrary count to checked citation, actual residue, winning contact and written pausal word for every history.
theorem sound_complete (x : Request) (h : History) (w : String) :
    (h,w) ∈ grammar.run x ↔ License x h w :=
  grammar.checked x h w

theorem progress (x : Request) : Domain x ↔ ∃ h w, (h,w) ∈ grammar.run x := by
  simp only [grammar.checked]
  exact (domain_iff x).trans (grammar.progress x)

/-- One optional selection and one finite contact pass. The unique
two-result environment is a long feminine in the Vedic dual. -/
theorem bound (x : Request) :
    (grammar.run x).length ≤ 2 ∧
    ((grammar.run x).length = 2 ↔
      Domain x ∧ x.vedic = true ∧ x.stem.cls = .longF) := by
  change (((attach x).toList.flatMap fun p =>
    (finish p.2).map fun z => ((p.1,p.2,z.1),z.2)).length ≤ 2) ∧ _
  have domain : Domain x ↔ (attach x).toList ≠ [] :=
    (domain_iff x).trans (attachment.productive x)
  change _ ∧ (((attach x).toList.flatMap fun p =>
    (finish p.2).map fun z => ((p.1,p.2,z.1),z.2)).length = 2 ↔ _)
  cases h : attach x with
  | none => simp [domain,h]
  | some p =>
    obtain ⟨⟨_,_,v⟩,s,_⟩ := (attach_iff x p.1 p.2).mp (by simp [h])
    simp only [domain,h,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_map,width,s,← v]
    split <;> rename_i k <;> simp [k]

def agni : Stem := ⟨"agn",.i,.shortM⟩
def kumari : Stem := ⟨"kumār",.i,.longF⟩

theorem samples :
    grammar.outputs ⟨agni,.nom,2,false⟩ = ["agnī"] ∧
    grammar.outputs ⟨agni,.acc,2,false⟩ = ["agnī"] ∧
    grammar.outputs ⟨agni,.acc,1,false⟩ = ["agnim"] ∧
    grammar.outputs ⟨agni,.acc,12,false⟩ = ["agnīn"] ∧
    grammar.outputs ⟨kumari,.acc,2,false⟩ = ["kumāryau"] ∧
    grammar.outputs ⟨kumari,.acc,3,false⟩ = ["kumārīḥ"] ∧
    grammar.outputs ⟨⟨"brahmabandh",.u,.longF⟩,.nom,2,false⟩ = ["brahmabandhvau"] ∧
    grammar.outputs ⟨⟨"vārāh",.i,.longF⟩,.nom,2,true⟩ = ["vārāhī","vārāhyau"] := by
  decide

theorem controls :
    "agnyau" ∉ grammar.outputs ⟨agni,.nom,2,false⟩ ∧
    "agnīm" ∉ grammar.outputs ⟨agni,.acc,1,false⟩ ∧
    "kumārī" ∉ grammar.outputs ⟨kumari,.acc,2,false⟩ ∧
    "kumārīn" ∉ grammar.outputs ⟨kumari,.acc,3,false⟩ ∧
    grammar.outputs ⟨kumari,.gen,2,false⟩ = [] ∧
    grammar.outputs ⟨agni,.acc,0,false⟩ = [] ∧
    grammar.outputs ⟨kumari,.acc,1,true⟩ = [] := by
  decide

/-- Equal spellings cannot substitute for a correct technical history. -/
theorem marker_control :
    let x : Request := ⟨agni,.acc,2,false⟩
    let c : Contact := ⟨agni,.dual true false⟩
    (((4,"auṭ",[basic .au]),c,Move.joint),"agnī") ∈ grammar.run x ∧
    (((4,"au",[basic .au]),c,Move.joint),"agnī") ∉ grammar.run x := by
  decide

end Panini.Whole.DualVowel
