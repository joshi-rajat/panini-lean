import Panini.Whole.Attachment
import Panini.Certified.Bases
import Panini.Certified.Feminines
import Panini.Certified.ItMarkers
import Panini.Certified.PronounScope
import Panini.Certified.Augments
import Panini.Certified.StemChanges
import Panini.Certified.ClusterChanges

/-!
# Which plural still offers a vowel to śrī, bhrū or strī?

The lexical input is one of three simple, intrinsically feminine entries.
Case is assigned. A cardinal supplies number. We cover nominative and
genitive plural only. The output is SLP1 with internal ṇatva, retaining
final s for a later word junction. No accent, external sandhi, additional
Vedic variants, compound readings or generation of the lexemes is claimed.
The register switch implements just the prescriptive reading of 7.1.56.
We keep both designation histories when they converge in Vedic śrī.

The nominal analysis of śrī as root-final and the two other lexical
identities come from the Nyāsa on 1.4.4. Establish the paradigm alternant
on an independent vowel contact. Recompute on the current contact only
after testing nuṭ. The three-way boundary is for the **base**. A strong
ending removes the 1.4.17 proposal, without preventing stem expansion.
The entire inflected word has its own 1.4.14 status.

* Kāśikā and Nyāsa on the glide class, strī exception and plural ām
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.4.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.5.htm
* The strong class, svādi and its y/ac exception
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.43.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.17.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.18.htm
* The extra n, especially the Vedic override on śrī
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.54.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.56.htm
* The Nyāsa on strīṇām gives the precedence of nuṭ over iyaṅ
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.77.htm
  https://sanskritdocuments.org/~sanskrit/learning_tools/ashtadhyayi/vyakhya/6/6.4.79.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.2.htm
-/

namespace Panini.Whole.StrongName

open Batch Certified
open B063 (Case)
open B163 (Phone Stem)
open StemChanges (Text)

inductive Base where
  | sri | bhru | stri
  deriving DecidableEq, Repr

def Base.key : Base → String
  | .sri => "śrī" | .bhru => "bhrū" | .stri => "strī"

def Base.left : Base → Text
  | .sri => ['S','r'] | .bhru => ['B','r'] | .stri => ['s','t','r']

def Base.last (b : Base) := if b = .bhru then 'U' else 'I'
def Base.body (b : Base) := b.left ++ [b.last]
def Base.glided (b : Base) := b.left ++ (if b = .bhru then ['u','v'] else ['i','y'])

def Base.phones : Base → Stem
  | .sri => [.listed .«ś»,.listed .r,.ii]
  | .bhru => [.listed .bh,.listed .r,.uu]
  | .stri => [.listed .s,.listed .t,.listed .r,.ii]

structure Input where
  base : Base
  row : Case
  count : Nat
  vedic : Bool := false

def Domain (x : Input) := 3 ≤ x.count ∧ (x.row = .nom ∨ x.row = .gen)

inductive Cell where
  | jas | am
  deriving DecidableEq, Repr

def Cell.row : Cell → Case
  | .jas => .nom | .am => .gen

def Cell.index (c : Cell) := Nominal.cellIndex c.row .pl

def recite : String → List B008.Phone
  | "jas" => [.c (.stop .palatal .voiced),B008.oral .a,.c .s]
  | "ām" => [B008.oral .aa,.c (.stop .labial .nasal)]
  | _ => []

/-- The recitation index selects the cell. Check the surviving phones,
including the protected s or m, against that same cell. -/
def parse (i : B018.Sup) (s : String) : Option Cell :=
  match B008.surface (.affix false true) (recite s) with
  | [.v .a _ false,.c .s] => if i = Cell.jas.index then some .jas else none
  | [.v .aa _ false,.c (.stop .labial .nasal)] =>
      if i = Cell.am.index then some .am else none
  | _ => none

theorem parse_iff (r : Case) (c : Cell) :
    parse (Nominal.cellIndex r .pl) (B063.sup r .pl) = some c ↔ r = c.row := by
  cases r <;> cases c <;> decide

def issue (x : Input) :=
  let name := Nominal.notationOf (Nominal.recorded x.row .pl)
  if Nominal.acceptsNumber x.row x.count .pl &&
    Feminines.inflect ⟨.stem,x.base.key,x.row,.pl,x.base.key,name⟩ then
    parse (Nominal.cellIndex x.row .pl) name
  else none

-- connects: Panini.Whole.Attachment | Panini.Certified.Feminines | issued | Attach the plural selected by the count and preserve the indexed suP identity through marker deletion.
theorem issued (x : Input) (c : Cell) :
    issue x = some c ↔ 3 ≤ x.count ∧ x.row = c.row := by
  simp [issue,Nominal.number_iff,Nominal.Numbered,(Nominal.recitations x.row .pl).2.1,
    Feminines.exactSup.iff_spec,Feminines.Nominal,Feminines.isInflection,parse_iff]

/-! The unaugmented genitive and the augmented genitive have one
underlying index. Their current edges can disagree. -/
inductive Ending where
  | jas | am | nam
  deriving DecidableEq, Repr

def Ending.origin : Ending → Cell
  | .jas => .jas | .am | .nam => .am

def Ending.sounds : Ending → Text
  | .jas => ['a','s'] | .am => ['A','m'] | .nam => ['n','A','m']

def Ending.phones : Ending → Stem
  | .jas => [.listed .a,.listed .s]
  | .am => [.aa,.listed .m]
  | .nam => [.listed .n,.aa,.listed .m]

def site (b : Base) (e : Ending) : StemChanges.Simple :=
  {left := b.left, last := b.last, out := b.glided,
   source := match b with | .sri => .root | .bhru => .bhru | .stri => .stri,
   following := {tag := .other, sounds := e.sounds}}

def expand (b : Base) (e : Ending) :=
  StemChanges.extended (site b e) || StemChanges.feminineIy (site b e)

theorem expand_iff (b : Base) (e : Ending) :
    expand b e = true ↔ e ≠ .nam := by
  rw [expand,Bool.or_eq_true,StemChanges.exactExtended.iff_spec,
    StemChanges.exactFeminineIy.iff_spec]
  cases b <;> cases e <;>
    simp [StemChanges.Extended,StemChanges.FeminineIy,StemChanges.Woman,
      StemChanges.Begins,StemChanges.IsDhatu,StemChanges.IClass,StemChanges.UClass,
      site,Base.glided,Base.last,Ending.sounds] <;> decide

/-- Assess whether the word is a site of iyaṅ/uvaṅ in its paradigm
before choosing nadī. The jas probe has no dependency on that choice. -/
def alternant (b : Base) : Bases.Alternant :=
  if expand b .jas then (if b.last = 'I' then .iy else .uv) else .other

def ask (b : Base) (c : Cell) (a : Bases.Step) : Bases.Stem :=
  {key := b.key, gender := .fixedFem, alternant := alternant b,
   next := .sup c.index, propose := a}

def nameOK (b : Base) (c : Cell) (n : Bool) :=
  if Bases.submit Bases.initialNadi [.grantNadi] (ask b c .grantNadi) then
    if Bases.submit Bases.barred [.barNadi] (ask b c .barNadi) then
      !n || Bases.optionalNadi Bases.atAm (ask b c .grantNadi)
    else n
  else !n

def Named (b : Base) (c : Cell) (n : Bool) :=
  (n = false ∧ b ≠ .stri) ∨ (n = true ∧ (b = .stri ∨ c = .am))

private theorem four (b : Base) (c : Cell) (a : Bases.Step) :
    Bases.classFour (ask b c a) ↔ b ≠ .stri := by
  cases b <;>
    simp [Bases.classFour,ask,alternant,expand_iff,Base.last,Base.key,
      ← List.getLast?_eq_some_iff] <;> decide

private theorem first_name (b : Base) (c : Cell) :
    Bases.submit Bases.initialNadi [.grantNadi] (ask b c .grantNadi) = true := by
  apply (Bases.exactNadi.iff_spec _).mpr
  cases b <;> simp [Bases.firstSpec,Bases.initialSpec,Bases.longEnd,ask,
    Base.key,exists_or,← List.getLast?_eq_some_iff] <;> decide

-- connects: Panini.Certified.StemChanges | Panini.Certified.Bases | named_iff | A productive glide in the paradigm blocks mandatory nadī except on strī, and genitive plural alone reopens the blocked choice.
theorem named_iff (b : Base) (c : Cell) (n : Bool) :
    nameOK b c n = true ↔ Named b c n := by
  have idx : (Bases.Next.sup c.index = .sup 17) ↔ c = .am := by cases c <;> decide
  have grant (l : Base) : Bases.optionalNadi Bases.atAm (ask l c .grantNadi) = true ↔
      c = .am ∧ l ≠ .stri := by
    rw [Bases.exactAm.iff_spec,Bases.amSpec,four]
    simp [ask,Bases.eitherNadi,idx]
  simp only [nameOK,first_name,if_true,Bases.exactBan.iff_spec,
    Bases.prohibitionSpec,four,show (ask b c .barNadi).propose = .barNadi from rfl]
  cases b <;> cases n <;> simp [grant,Named]

/-! Both nuṭ tests inspect the same stem, selected slot, register and
target. An overlapping grant inserts just one n. -/
def nutSite (b : Base) (v : Bool) (c : Cell) (n : Bool) : Augments.Nominal :=
  {slot := some ((match c with | .jas => .nom | .am => .gen),.pl),
   body := b.phones, reg := if v then .vedic else .ordinary,
   finalLexeme := if b = .sri then .shri else .other,
   nadi := n, result := Ending.nam.phones}

def insertN (b : Base) (v : Bool) (c : Cell) (n : Bool) :=
  let a := nutSite b v c n
  Augments.basicRun a || Augments.vedicNutRun a

def Forced (b : Base) (v : Bool) := v = true ∧ b = .sri

private theorem not_short (b : Base) : ¬ Augments.Hrasva b.phones := by
  cases b <;> simp [Augments.Hrasva,exists_comm (α := Stem),
    ← List.getLast?_eq_some_iff,Base.phones]

theorem inserted (b : Base) (v : Bool) (c : Cell) (n : Bool) :
    insertN b v c n = true ↔ c = .am ∧ (n = true ∨ Forced b v) := by
  simp only [insertN,Bool.or_eq_true,Augments.exactBasicNut.iff_spec,
    Augments.exactVedicNut.iff_spec,Augments.BasicNut,Augments.GenPl,Augments.VedicNut,
    nutSite,not_short]
  cases c <;> cases v <;> cases b <;> simp [Ending.phones,Forced]

def resolve (b : Base) (v : Bool) (c : Cell) (n : Bool) :=
  if insertN b v c n then Ending.nam
  else match c with | .jas => Ending.jas | .am => Ending.am

def Served (b : Base) (v : Bool) (c : Cell) (n : Bool) : Ending → Prop
  | .jas => c = .jas
  | .nam => c = .am ∧ (n = true ∨ Forced b v)
  | .am => c = .am ∧ n = false ∧ ¬Forced b v

theorem resolved (b : Base) (v : Bool) (c : Cell) (n : Bool) (e : Ending) :
    resolve b v c n = e ↔ Served b v c n e := by
  by_cases h : Forced b v <;> cases c <;> cases n <;> cases e <;>
    simp [resolve,inserted,Served,h]

structure Contact where
  base : Base
  index : B018.Sup
  ending : Ending
  deriving DecidableEq, Repr

abbrev Decision := Cell × Bool

def branches (x : Input) (c : Cell) :=
  ([false,true].filter (nameOK x.base c)).map fun n =>
    ((c,n),Contact.mk x.base c.index (resolve x.base x.vedic c n))

def start (x : Input) := (issue x).toList.flatMap (branches x)

def Attached (x : Input) (d : Decision) (p : Contact) :=
  (3 ≤ x.count ∧ x.row = d.1.row) ∧ Named x.base d.1 d.2 ∧
  p.base = x.base ∧ p.index = d.1.index ∧ Served x.base x.vedic d.1 d.2 p.ending

-- connects: Panini.Certified.Bases | Panini.Certified.Augments | start_iff | Characterize every selected onset including the extra Vedic n on the history without nadī.
theorem start_iff (x : Input) (d : Decision) (p : Contact) :
    (d,p) ∈ start x ↔ Attached x d p := by
  rcases d with ⟨s,n⟩
  rcases p with ⟨b,i,e⟩
  simp only [start,List.mem_flatMap,Option.mem_toList,Option.mem_def,issued,
    branches,List.mem_map,List.mem_filter,named_iff,Prod.mk.injEq,Contact.mk.injEq,
    Attached]
  constructor
  · rintro ⟨_,g,_,⟨_,h⟩,⟨rfl,rfl⟩,rfl,rfl,rfl⟩
    exact ⟨g,h,rfl,rfl,(resolved _ _ _ _ _).mp rfl⟩
  · rintro ⟨g,h,rfl,rfl,k⟩
    exact ⟨s,g,n,⟨by cases n <;> simp,h⟩,⟨rfl,rfl⟩,rfl,rfl,(resolved _ _ _ _ _).mpr k⟩

theorem continuation (x : Input) (c : Cell) (n : Bool)
    (h : 3 ≤ x.count ∧ x.row = c.row) (k : Named x.base c n) :
    ∃ p, Attached x (c,n) p :=
  ⟨⟨x.base,c.index,resolve x.base x.vedic c n⟩,h,k,rfl,rfl,(resolved _ _ _ _ _).mp rfl⟩

def first : Pass Input Decision Contact where
  accepts := Domain
  allows := Attached
  run := start
  checked := start_iff
  progress x := by
    constructor
    · rintro ⟨h,g⟩
      obtain ⟨c,hc⟩ : ∃ c : Cell, x.row = c.row := by
        rcases g with r|r
        · exact ⟨.jas,r⟩
        · exact ⟨.am,r⟩
      by_cases b : x.base = .stri
      · exact ⟨(c,true),continuation x c true ⟨h,hc⟩ (.inr ⟨rfl,.inl b⟩)⟩
      · exact ⟨(c,false),continuation x c false ⟨h,hc⟩ (.inl ⟨rfl,b⟩)⟩
    · rintro ⟨⟨c,_⟩,_,⟨h,g⟩,_⟩
      exact ⟨h,by cases c <;> first | exact .inl g | exact .inr g⟩

/-! The contact keeps both the original suP index and the present
segmental ending. A mismatched handoff is outside the second pass. -/
def Ready (p : Contact) := p.index = p.ending.origin.index

inductive Boundary where
  | strong | pada | bha
  deriving DecidableEq, Repr

def label : Ending → Boundary
  | .jas => .strong | .nam => .pada | .am => .bha

def strong (e : Ending) :=
  PronounScope.endingRule .ordinary
    ⟨.feminine,.sup ⟨match e.origin with | .jas => .nominative | .am => .genitive,
      .plural⟩⟩

theorem strong_iff (e : Ending) : strong e = true ↔ e = .jas := by
  rw [strong,PronounScope.exactSut.iff_spec]
  cases e <;> simp [PronounScope.sutSpec,Ending.origin]

def suffix (p : Contact) : Bases.Suffix :=
  {family := .sup p.index,
   onset := (p.ending.phones.headD .aa).base,
   markers := if p.ending.origin = .jas then [.j] else [],
   sarvanamasthana := strong p.ending}

def edge (p : Contact) (t : Bases.Title) : Bases.Edge :=
  ⟨p.base.phones.map Phone.base, some (suffix p), t⟩

def heading (p : Contact) : Option Boundary :=
  if Bases.classify Bases.bha (edge p .bha) then some .bha
  else if Bases.classify Bases.svadi (edge p .pada) then some .pada
  else if strong p.ending then some .strong
  else none

private theorem normal_iff (p : Contact) :
    Bases.normal (suffix p) ↔ p.ending ≠ .jas := by
  simp [Bases.normal,suffix,← Bool.not_eq_true,strong_iff]

theorem svadi_iff (p : Contact) :
    Bases.classify Bases.svadi (edge p .pada) = true ↔ p.ending ≠ .jas := by
  simp [Bases.exactSvadi.iff_spec,Bases.svadiSpec,edge,normal_iff]

theorem bha_iff (p : Contact) :
    Bases.classify Bases.bha (edge p .bha) = true ↔ p.ending = .am := by
  simp [Bases.exactBha.iff_spec,Bases.bhaSpec,edge,normal_iff]
  cases he : p.ending <;> simp [suffix,he,Ending.origin,Ending.phones,Phone.base] <;> decide

-- connects: Panini.Certified.PronounScope | Panini.Certified.Bases | heading_eq | The strong jas suppresses both base names, vowel-initial ām overrides pada and the new n lets pada survive.
theorem heading_eq (p : Contact) : heading p = some (label p.ending) := by
  simp only [heading,bha_iff,svadi_iff,strong_iff]
  cases p.ending <;> simp [label]

def whole (p : Contact) :=
  Bases.word [.material p.base.key,.affix (.sup p.index)]

theorem whole_ok (p : Contact) : whole p = true :=
  (Bases.exactWord.iff_spec _).mpr (.inl ⟨[.material p.base.key],p.index,rfl⟩)

/-- Scan after the r in the retained stem. The ending at this test is
still dental. Its target is in the same completed suP word. -/
def asLetter : Phone → ClusterChanges.Letter
  | .listed sym => ClusterChanges.lit sym
  | .aa => .plain .aa | .ii => .plain .ii | .uu => .plain .uu | .rr => .plain .rr

def span (p : Contact) : ClusterChanges.Local :=
  let rest := p.base.phones.dropWhile (· != .listed .r)
  let w := ClusterChanges.propose (asLetter (rest.headD .aa)) (rest.tail.map asLetter)
  ⟨{w with target := asLetter (p.ending.phones.headD .aa)},0,0⟩

theorem turns_iff (p : Contact) :
    ClusterChanges.separated (span p) = true ↔ p.ending = .nam := by
  rw [ClusterChanges.exactSeparated.iff_spec,ClusterChanges.SeparatedSpec,
    ← ClusterChanges.sound_iff]
  have path : ClusterChanges.soundPath (span p).w = true ↔ p.ending = .nam := by
    rcases p with ⟨b,i,e⟩
    simp only [span]
    cases b <;> cases e <;> decide
  rw [path]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h,rfl,?_,?_⟩
    · rcases p with ⟨b,i,e⟩
      cases b <;> intro he <;> contradiction
    · rcases p with ⟨b,i,e⟩
      cases b <;> rfl

/-- Only in this inventory is the surviving pada route precisely the
consonant route. The test on the other routes still uses actual sounds. -/
def finish (p : Contact) : List (Boundary × Text) :=
  if p.index = p.ending.origin.index ∧ whole p = true then
    match heading p with
    | none => []
    | some .pada =>
      if ClusterChanges.separated (span p) then
        [(.pada,p.base.body ++ ('R' :: p.ending.sounds.tail))]
      else []
    | some h =>
      if expand p.base p.ending then [(h,p.base.glided ++ p.ending.sounds)] else []
  else []

def spelling (b : Base) : Ending → Text
  | .jas => b.glided ++ ['a','s']
  | .am => b.glided ++ ['A','m']
  | .nam => b.body ++ ['R','A','m']

-- connects: Panini.Certified.StemChanges | Panini.Certified.ClusterChanges | finish_eq | On the very index checked at the contact, either expand the stem or retain its long vowel and retroflex the inserted n.
theorem finish_eq (p : Contact) :
    finish p = if p.index = p.ending.origin.index then
      [(label p.ending,spelling p.base p.ending)] else [] := by
  simp only [finish,whole_ok,and_true,heading_eq]
  rcases p with ⟨b,i,e⟩
  cases e <;> simp [label,expand_iff,turns_iff,spelling,Ending.sounds]

def Written (p : Contact) (h : Boundary) (w : Text) :=
  Ready p ∧ h = label p.ending ∧ w = spelling p.base p.ending

theorem finish_iff (p : Contact) (h : Boundary) (w : Text) :
    (h,w) ∈ finish p ↔ Written p h w := by
  rw [finish_eq]
  split <;> simp_all [Written,Ready]

def second : Pass Contact Boundary Text where
  accepts := Ready
  allows := Written
  run := finish
  checked := finish_iff
  progress p := by
    constructor
    · exact fun g => ⟨_,_,g,rfl,rfl⟩
    · rintro ⟨_,_,g,_⟩
      exact g

theorem safe : first.Feeds second := by
  rintro x ⟨c,n⟩ ⟨b,i,e⟩ (h : Attached _ _ _)
  obtain ⟨_,_,_,rfl,g⟩ := h
  change c.index = e.origin.index
  apply congrArg Cell.index
  cases e
  · exact g
  · exact g.1
  · exact g.1

def grammar := first.chain second safe

-- connects: Panini.Certified.Augments | Panini.Certified.StemChanges | sound_complete | In every supported cell and register, recover the nadī decision, live index, augmented or bare contact, designation and spelling, and construct the run from those data.
theorem sound_complete (x : Input) (d : Decision) (p : Contact) (h : Boundary) (w : Text) :
    ((d,p,h),w) ∈ grammar.run x ↔
    Attached x d p ∧ h = label p.ending ∧ w = spelling p.base p.ending := by
  rw [grammar.checked]
  change Attached x d p ∧ Written p h w ↔ _
  exact ⟨fun ⟨a,_,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨a,safe x d p a,b⟩⟩

theorem progress (x : Input) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

theorem every_choice (x : Input) (c : Cell) (n : Bool)
    (g : 3 ≤ x.count ∧ x.row = c.row) (k : Named x.base c n) :
    ∃ p h w, (((c,n),p,h),w) ∈ grammar.run x := by
  obtain ⟨p,hp⟩ := continuation x c n g k
  exact ⟨p,first.continues second safe ((start_iff _ _ _).mpr hp)⟩

/-- The output criterion needs no intermediate choice or augment test. -/
def Available (x : Input) : Ending → Prop
  | .jas => x.row = .nom
  | .nam => x.row = .gen
  | .am => x.row = .gen ∧ x.base ≠ .stri ∧ ¬(x.vedic = true ∧ x.base = .sri)

theorem reachable (x : Input) (e : Ending) :
    (∃ c n, x.row = Cell.row c ∧ Named x.base c n ∧ Served x.base x.vedic c n e) ↔
      Available x e := by
  cases e <;> cases hb : x.base <;> cases hv : x.vedic <;>
    simp [Available,Named,Served,Forced,hb,hv,Cell.row,Bool.exists_bool]

-- connects: Panini.Whole.Attachment | Panini.Certified.Augments | words | Erasing internal decisions leaves both genitive spellings exactly when the lexical and register restrictions permit the unaugmented one.
theorem words (x : Input) (w : Text) :
    w ∈ grammar.outputs x ↔
    3 ≤ x.count ∧ ∃ e, Available x e ∧ w = spelling x.base e := by
  rw [Pass.realizes]
  simp only [← grammar.checked]
  constructor
  · rintro ⟨⟨⟨c,n⟩,p,h⟩,r⟩
    obtain ⟨⟨⟨k,row⟩,a,b,_,s⟩,_,hw⟩ := (sound_complete _ _ _ _ _).mp r
    exact ⟨k,p.ending,(reachable _ _).mp ⟨c,n,row,a,s⟩,by rw [hw,b]⟩
  · rintro ⟨k,e,ha,rfl⟩
    obtain ⟨c,n,row,a,s⟩ := (reachable x e).mpr ha
    exact ⟨((c,n),⟨x.base,c.index,e⟩,label e),
      (sound_complete _ _ _ _ _).mpr ⟨⟨⟨k,row⟩,a,rfl,rfl,s⟩,rfl,rfl⟩⟩

/-- The only way two opposite nadī decisions can arrive at the very
same contact is the Vedic override. Both histories are preserved. -/
theorem convergence (x : Input) (c : Cell) (p : Contact) :
    (((c,false),p) ∈ start x ∧ ((c,true),p) ∈ start x) ↔
      3 ≤ x.count ∧ x.row = .gen ∧ x.base = .sri ∧ x.vedic = true ∧
      c = .am ∧ p = ⟨.sri,Cell.am.index,.nam⟩ := by
  rw [start_iff,start_iff]
  constructor
  · rintro ⟨⟨⟨k,row⟩,a,b,i,s⟩,_,a',_,_,s'⟩
    have pair : x.base = .sri ∧ x.vedic = true ∧ c = .am ∧ p.ending = .nam := by
      change Named x.base c false at a
      change Named x.base c true at a'
      change Served x.base x.vedic c false p.ending at s
      change Served x.base x.vedic c true p.ending at s'
      cases h : p.ending <;> simp [h,Served,Forced,Named] at s s' a a'
      · cases (a'.resolve_left a).symm.trans s
      · exact ⟨s.2.2,s.2.1,s.1,rfl⟩
    obtain ⟨hb,hv,rfl,he⟩ := pair
    refine ⟨k,row,hb,hv,rfl,?_⟩
    rcases p with ⟨l,j,e⟩
    exact Contact.mk.injEq _ _ _ _ _ _ |>.mpr ⟨b.trans hb,i,he⟩
  · rintro ⟨k,row,hb,hv,rfl,rfl⟩
    simp [Attached,Named,Served,Forced,Cell.row,k,row,hb,hv]

/-- One optional cell, one two-element scan and a single continuation
per accepted decision. All phoneme scans are structural on finite lists. -/
theorem bound (x : Input) : (grammar.run x).length ≤ 2 := by
  have short (xs : List (Decision × Contact)) :
      (xs.flatMap fun (d,p) =>
        (finish p).map fun (h,w) => ((d,p,h),w)).length ≤ xs.length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rcases a with ⟨d,p⟩
      have z : (finish p).length ≤ 1 := by rw [finish_eq]; split <;> simp
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons]
      rw [Nat.add_comm xs.length 1]
      exact Nat.add_le_add z ih
  refine Nat.le_trans (short (start x)) ?_
  cases h : issue x with
  | none => simp [start,h]
  | some c =>
    simp [start,h,branches]
    exact List.length_filter_le _ _

def sample (b : Base) (r : Case) (k : Nat) (vedic := false) : Input := ⟨b,r,k,vedic⟩

theorem witness :
    grammar.outputs (sample .sri .gen 3) = ["SriyAm".toList,"SrIRAm".toList] ∧
    grammar.outputs (sample .bhru .gen 5) = ["BruvAm".toList,"BrURAm".toList] ∧
    grammar.outputs (sample .stri .gen 4) = ["strIRAm".toList] := by decide

theorem controls :
    grammar.outputs (sample .sri .gen 3 true) = ["SrIRAm".toList,"SrIRAm".toList] ∧
    grammar.outputs (sample .bhru .gen 3 true) = ["BruvAm".toList,"BrURAm".toList] ∧
    grammar.outputs (sample .sri .nom 3 true) = ["Sriyas".toList] ∧
    grammar.outputs (sample .stri .nom 3) = ["striyas".toList] ∧
    grammar.outputs (sample .sri .gen 2) = [] ∧
    grammar.outputs (sample .sri .acc 3) = [] ∧
    grammar.outputs (sample .bhru .loc 1) = [] ∧
    finish ⟨.sri,Cell.jas.index,.nam⟩ = [] := by decide

end Panini.Whole.StrongName
