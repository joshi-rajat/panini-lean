import Panini.Whole.DyeCalendar
import Panini.Certified.WordIdentity
import Panini.Certified.Genitives
import Panini.Whole.Lexical

/-!
# From a lunar conjunction to the two outer endings of 2.3.45

The instrumental in the paraphrase and the case of the resulting temporal
locus are different decisions. The inner frame has actual suP positions
and occurrence links. The outer argument uses the retained source token
of DyeCalendar. A lexical register relates mansion identities to their
IAST keys and grammatical features. These lexical facts, the astronomical
analysis, the separate time features and the predicate analysis are inputs.
Neither affix treatment nor an outer case or number is supplied.

Scope here is the unnamed reading. This excludes the special naming of
portions in 4.2.5. A whole interval can undergo lup, a portion such as a
night retains its suffix, and a stellar coordination takes cha instead.
Only the first can continue to this exceptional case pair. Rejection does
not veto an ordinary locative on other grounds. The comparison and adjective
constructions of 2.3.42–44 are outside this temporal reading.

* Kāśikā and Nyāsa on 2.3.45, including puṣya and maghā, and the inherited
  locus condition. https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.45.htm
* Kāśikā on 4.2.3–6, including the contrast with a specified part.
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/4/02/
* The earlier teachers' ordinary gender and number transfer of 1.2.51,
  outside both exceptional groups, as in Certified.WordIdentity.
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.2.51.htm

All three genders reach technical endings. The last spelling projection
is for ordinary masculine and neuter short-a entries only, before external
sandhi. Its lexical class, like the catalogue itself, is assumed.
-/

namespace Panini.Whole.StarCase

open Batch Certified
open B063 (Case Count)
open Associations (Frame Mark)
open WordIdentity (Features)
open CaseAssignment (Argument Unexpressed)
open Grammar.Paradigm (Cell Gender)

structure Input where
  frame : Frame
  sky : DyeCalendar.Sky
  catalogue : List (Nat × String × Features)
  star : Features
  time : Features
  outer : Argument

def Input.job (x : Input) : DyeCalendar.Request :=
  ⟨x.frame,"kāla",.lunar x.sky⟩

def Known (x : Input) (k : String) :=
  ∃ id, x.sky.source = .single (.mansion id) ∧ (id,k,x.star) ∈ x.catalogue

def known (x : Input) (k : String) :=
  x.catalogue.any fun (id,b,v) =>
    x.sky.source == .single (.mansion id) && b == k && v == x.star

theorem known_iff (x : Input) (k : String) : known x k = true ↔ Known x k := by
  simp only [known,List.any_eq_true,Prod.exists,Bool.and_eq_true,beq_iff_eq,Known]
  constructor
  · rintro ⟨i,_,_,h,⟨e,rfl⟩,rfl⟩
    exact ⟨i,e,h⟩
  · rintro ⟨i,e,h⟩
    exact ⟨i,_,_,h,⟨e,rfl⟩,rfl⟩

/-- Independent evidence at the two occurrences. No elision condition
or computed case menu occurs here. -/
def Eligible (x : Input) :=
  x.sky.named = false ∧
  x.frame.source.ending = .sup (Nominal.cellIndex .instr x.star.number) ∧
  Associations.Related x.frame 2 ∧ Known x x.frame.source.stem ∧
  x.sky.nearMoon = true ∧ x.sky.span = .undivided ∧
  x.outer.target.nominal = x.frame.source.token ∧
  Unexpressed x.outer ∧ x.outer.target.role = .locus

def controller (x : Input) (m : Mark) : WordIdentity.Lup :=
  ⟨if m.mode == .lup then .lup else .overt,x.star,x.time,.other,false⟩

def dependent (x : Input) (m : Mark) : Genitives.Star :=
  ⟨known x m.base, if m.mode == .lup then some .lup else some .overt, x.outer⟩

/-- Both the agreement and case tests read the same actual mark. -/
def test (x : Input) (c : Case) (n : Count) (p : Nat × Mark) :=
  x.outer.target.nominal == p.1 &&
    WordIdentity.transferHead (controller x p.2,⟨x.star.gender,n⟩) &&
    Genitives.lunar (Cases.canonical (dependent x p.2) n c)

-- connects: Panini.Certified.WordIdentity | Panini.Certified.Genitives | test_iff | The elision that transfers the source number must also license the outer case on the very same nominal.
theorem test_iff (x : Input) (c : Case) (n : Count) (i : Nat) (m : Mark) :
    test x c n (i,m) = true ↔
      x.outer.target.nominal = i ∧ m.mode = .lup ∧ Known x m.base ∧
      Unexpressed x.outer ∧ x.outer.target.role = .locus ∧
      n = x.star.number ∧ (c = .instr ∨ c = .loc) := by
  rcases m with ⟨k,t,z⟩
  simp only [test,Bool.and_eq_true,WordIdentity.exactTransfer.iff_spec,
    Genitives.exactLunar.iff_spec,Genitives.lunarSpec,Cases.reads_iff]
  cases z <;>
    simp [WordIdentity.Transfer,controller,dependent,known_iff,Cases.canonical,
      and_assoc,and_left_comm,and_comm]

def select (x : Input) (cn : Cell) :=
  x.sky.named == false &&
    x.frame.source.ending == .sup (Nominal.cellIndex .instr x.star.number) &&
    (DyeCalendar.derive.outputs x.job).any (test x cn.1 cn.2)

-- connects: Panini.Whole.DyeCalendar | Panini.Certified.Genitives | select_iff | An actual aṇ deletion at an instrumental source opens both outer rows precisely on the unexpressed time locus.
theorem select_iff (x : Input) (c : Case) (n : Count) :
    select x (c,n) = true ↔ Eligible x ∧ n = x.star.number ∧ (c = .instr ∨ c = .loc) := by
  simp only [select,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,Prod.exists,test_iff]
  constructor
  · rintro ⟨⟨nm,src⟩,i,⟨k,t,z⟩,mem,ident,mode,lex,free,role,num,row⟩
    change z = .lup at mode
    subst z
    obtain ⟨hi,hk,_⟩ := (DyeCalendar.complete ..).mp mem
    change k = x.job.key at hk
    rw [hi] at mem ident
    subst k
    obtain ⟨ground,_,loss⟩ := (DyeCalendar.lup_iff x.job t).mp mem
    have whole : x.sky.span = .undivided := by
      rcases loss.2 with h | ⟨_,_,named⟩
      · exact h
      · exact False.elim (Bool.false_ne_true (nm.symm.trans named))
    exact ⟨⟨nm,src,ground.1,lex,ground.2.2.1,whole,ident,free,role⟩,num,row⟩
  · rintro ⟨⟨nm,src,rel,lex,near,whole,ident,free,role⟩,num,row⟩
    obtain ⟨j,hs,entry⟩ := lex
    have stellar : Associations.StarSource x.sky.source := by
      rw [hs]
      exact ⟨j,rfl⟩
    have actual := (DyeCalendar.lup_iff x.job "aṇ").mpr
      ⟨⟨rel,stellar,near,.inl whole⟩,rfl,⟨_,hs⟩,.inl whole⟩
    exact ⟨⟨nm,src⟩,x.job.id,⟨x.job.key,"aṇ",.lup⟩,actual,ident,rfl,
      ⟨j,hs,entry⟩,free,role,num,row⟩

/-- Enumerate each cell once even if the catalogue repeats a witness. -/
def endings (x : Input) : List (Cell × String) :=
  (B063.allCells.filter (select x)).map fun cn =>
    (cn,Nominal.notationOf (Nominal.recorded cn.1 cn.2))

def Licensed (x : Input) (cn : Cell) (a : String) :=
  Eligible x ∧ cn.2 = x.star.number ∧ (cn.1 = .instr ∨ cn.1 = .loc) ∧
    cn ∈ B063.readSup a

theorem complete (x : Input) (c : Case) (n : Count) (a : String) :
    ((c,n),a) ∈ endings x ↔ Licensed x (c,n) a := by
  have all : (c,n) ∈ B063.allCells := by cases c <;> cases n <;> decide
  simp only [endings,List.mem_map,Prod.mk.injEq,List.mem_filter,Licensed,B063.readSupIff]
  constructor
  · rintro ⟨_,⟨_,h⟩,rfl,e⟩
    obtain ⟨ok,num,row⟩ := (select_iff ..).mp h
    exact ⟨ok,num,row,(Nominal.recitations c n).2.1.symm.trans e⟩
  · rintro ⟨ok,num,row,e⟩
    exact ⟨(c,n),⟨all,(select_iff ..).mpr ⟨ok,num,row⟩⟩,rfl,
      (Nominal.recitations c n).2.1.trans e⟩

def inflection : Pass Input Cell String where
  accepts := Eligible
  allows := Licensed
  run := endings
  checked := by rintro x ⟨c,n⟩ a; exact complete x c n a
  progress x := by
    constructor
    · intro h
      exact ⟨(.instr,x.star.number),_,h,rfl,.inl rfl,(B063.readSupIff _ _ _).mpr rfl⟩
    · rintro ⟨_,_,h,_⟩
      exact h

theorem productive (x : Input) : endings x ≠ [] ↔ Eligible x :=
  (inflection.productive x).symm

/-- A finite scan of the 21 cells. Each test reads the two acyclic
calendar passes and finite lexical and expression records. No output
can feed back into a previous test. -/
theorem pair (x : Input) (h : Eligible x) :
    endings x = [((.instr,x.star.number),B063.sup .instr x.star.number),
                 ((.loc,x.star.number),B063.sup .loc x.star.number)] := by
  have eq : select x = fun cn =>
      decide (cn.2 = x.star.number ∧ (cn.1 = .instr ∨ cn.1 = .loc)) := by
    funext ⟨c,n⟩
    apply Bool.eq_iff_iff.mpr
    simp [select_iff,h]
  rw [endings,eq]
  cases x.star.number <;> decide

theorem bounded (x : Input) : (endings x).length ≤ 2 := by
  by_cases h : endings x = []
  · simp [h]
  · rw [pair x ((productive x).mp h)]
    simp

/-! Preserve both the technical ending and the outer case in the
surface result. One positive cardinal represents each number column. -/

def ordinary : WordIdentity.Gender → Option Gender
  | .masc => some .masc
  | .neuter => some .neuter
  | .fem => none

def spell (s : Bool) (x : Input) (cn : Cell) :=
  (ordinary x.star.gender).toList.flatMap fun g =>
    (Nominal.grammar s).outputs ⟨x.frame.source.stem,g,cn.1,Lexical.representative cn.2⟩

def words (s : Bool) (x : Input) : List ((Cell × String) × String) :=
  (inflection.run x).flatMap fun entry =>
    (spell s x entry.1).map fun w => (entry,w)

-- connects: Panini.Whole.Lexical | Panini.Whole.Nominal | word_iff | Read the assigned column and ending back from a complete word at the same mansion stem.
theorem word_iff (s : Bool) (x : Input) (c : Case) (n : Count) (a w : String) :
    (((c,n),a),w) ∈ words s x ↔ Licensed x (c,n) a ∧
      ∃ g, ordinary x.star.gender = some g ∧
        (c,n) ∈ Grammar.Paradigm.analyze x.frame.source.stem g w := by
  simp only [words,List.mem_flatMap,List.mem_map,Prod.mk.injEq,spell,
    Option.mem_toList,Option.mem_def,Nominal.words,Nominal.inverse]
  constructor
  · rintro ⟨_,mem,_,⟨g,h,m,hm,read⟩,rfl,rfl⟩
    have e : m = n := Construction.number_unique hm (Lexical.represents n)
    subst m
    exact ⟨(complete ..).mp mem,g,h,read⟩
  · rintro ⟨ok,g,h,read⟩
    exact ⟨((c,n),a),(complete ..).mpr ok,w,⟨g,h,n,Lexical.represents n,read⟩,rfl,rfl⟩

theorem continues (s : Bool) (x : Input) (c : Case) (n : Count) (a : String)
    (mem : ((c,n),a) ∈ endings x) :
    (∃ w, (((c,n),a),w) ∈ words s x) ↔
      (∃ g, ordinary x.star.gender = some g) ∧
      ∃ b, Nominal.BaseOf x.frame.source.stem b := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨_,g,hg,read⟩ := (word_iff ..).mp h
    obtain ⟨_,⟨b,_,hb,_⟩,_⟩ :=
      (Nominal.inverse ⟨x.frame.source.stem,g,c,Lexical.representative n⟩ w).mpr
        ⟨n,Lexical.represents n,read⟩
    exact ⟨⟨g,hg⟩,b,hb⟩
  · rintro ⟨⟨g,hg⟩,base⟩
    let q : Nominal.Request := ⟨x.frame.source.stem,g,c,Lexical.representative n⟩
    have pos : 0 < Lexical.representative n := by cases n <;> decide
    obtain ⟨⟨t,w⟩,run⟩ := List.exists_mem_of_ne_nil _
      ((Nominal.total_iff s q).mpr ⟨base,pos⟩)
    obtain ⟨m,hm,read⟩ := (Nominal.inverse q w).mp ⟨t,(Nominal.sound_complete ..).mp run⟩
    have e : m = n := Construction.number_unique hm (Lexical.represents n)
    subst m
    exact ⟨w,(word_iff ..).mpr ⟨(complete ..).mp mem,g,hg,read⟩⟩

/-- On the ordinary spelling domain both case choices reach exactly
one complete spelling each, independently of the site convention. -/
theorem word_count (s : Bool) (x : Input) (e : Eligible x)
    {g : Gender} (hg : ordinary x.star.gender = some g)
    {b : String} (hb : Nominal.BaseOf x.frame.source.stem b) :
    (words s x).length = 2 := by
  have one (c : Case) (hne : c ≠ .abl) :
      (spell s x (c,x.star.number)).length = 1 := by
    let q : Nominal.Request := ⟨x.frame.source.stem,g,c,Lexical.representative x.star.number⟩
    have k := Nominal.multiplicity s q b x.star.number hb (Lexical.represents _)
    simpa [spell,hg,Pass.outputs,q,hne] using k
  have menu : inflection.run x = _ := pair x e
  simp [words,menu,one .instr (by decide),one .loc (by decide)]

private def register : List (Nat × String × Features) :=
  [(1,"puṣya",⟨.masc,.sg⟩),(2,"maghā",⟨.fem,.pl⟩)]

private def pusya : Input :=
  ⟨⟨⟨7,"puṣya",.sup 6⟩,9,[7,9],[(7,9)]⟩,⟨.single (.mansion 1),true,.undivided,false⟩,
    register,⟨.masc,.sg⟩,⟨.masc,.sg⟩,⟨⟨12,7,.locus⟩,[]⟩⟩

private def magha : Input :=
  {pusya with
    frame := ⟨⟨7,"maghā",.sup 8⟩,9,[7,9],[(7,9)]⟩
    sky := {pusya.sky with source := .single (.mansion 2)}
    star := ⟨.fem,.pl⟩}

example : words false pusya =
    [(((.instr,.sg),"ṭā"),"puṣyeṇa"),(((.loc,.sg),"ṅi"),"puṣye")] := by decide

example : magha.time.number = .sg ∧ endings magha =
    [((.instr,.pl),"bhis"),((.loc,.pl),"sup")] := by decide

private def night : Input := {pusya with sky := {pusya.sky with span := .portion 1}}

example : DyeCalendar.derive.outputs night.job = [(7,⟨"puṣya","aṇ",.live⟩)] ∧
    endings night = [] := by decide

private def pairSky : Input :=
  {pusya with
    frame := ⟨⟨7,"rādhānurādhā",.sup 7⟩,9,[7,9],[(7,9)]⟩
    sky := {pusya.sky with source := .coordination (.mansion 3) (.mansion 4) []}
    star := ⟨.fem,.du⟩}

example : DyeCalendar.derive.outputs pairSky.job = [(7,⟨"rādhānurādhā","cha",.live⟩)] ∧
    endings pairSky = [] := by decide

example : endings {pusya with sky := {pusya.sky with nearMoon := false}} = [] ∧
    endings {pusya with sky := {pusya.sky with source := .single (.mansion 2)}} = [] ∧
    endings {pusya with frame := {pusya.frame with dependencies := [(9,7)]}} = [] := by decide

example : endings {pusya with outer := ⟨⟨12,7,.object⟩,[]⟩} = [] ∧
    endings {pusya with outer := ⟨⟨12,8,.locus⟩,[]⟩} = [] ∧
    endings {pusya with outer := ⟨⟨12,7,.locus⟩,[⟨⟨12,7,.locus⟩,some .krt⟩]⟩} = [] ∧
    endings {pusya with outer := ⟨⟨12,7,.locus⟩,[⟨⟨13,7,.locus⟩,some .krt⟩]⟩} =
      endings pusya := by decide

end Panini.Whole.StarCase
