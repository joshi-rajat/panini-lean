import Panini.Whole.Attachment
import Panini.Grammar.Phonemes
import Panini.Certified.ItMarkers
import Panini.Certified.VowelStrength
import Panini.Certified.Sandhi

/-!
# Two singular obliques of ordinary short i and u stems

The caller supplies a simple classical prātipadika, split before its final
short vowel, with masculine or fixed feminine gender and case assigned.
The front is an opaque nonempty IAST string. There is a check against
misreading final ai/au and an exclusion of simple sakhi and pati. Lexical
membership, well-formedness inside the front, other exceptional processes,
compounds, neuters, accent and external sandhi lie outside the model.

Only ṅe and ṅi survive the cell filter. Their initial marker has grammatical
force even after its removal. A feminine can take nadī or remain in the
ghi residue. The dative contrasts guṇa plus ec expansion with āṭ + e and
then yaṇ. For the locative the linked a + au instruction supersedes the
general ghi grade, while short nadī secures ām. We use the effective ām
directly, abstracting from any redundant ā + ā contraction on that path.

* Kāśikā and Nyāsa on the two designations, with kṛti and dhenu
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.6.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.4.7.htm
* Dative guṇa and augmentation, including the internal āṭ junction
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.111.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.112.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.90.htm
* Short nadī and the two-part ghi instruction, following the Kāśikā split
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.117.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.119.htm
-/

namespace Panini.Whole.ObliqueGrade
open Batch Certified
open B126 (Phone Form)

inductive Short where
  | i | u
  deriving Repr, DecidableEq

inductive Suffix where
  | nge | ngi
  deriving Repr, DecidableEq

inductive Reading where
  | ghi | nadi
  deriving Repr, DecidableEq

structure Request where
  front : String
  vowel : Short
  fem : Bool
  row : B063.Case
  count : Nat
  deriving Repr, DecidableEq

def Request.key (x : Request) : String :=
  String.mk (x.front.data ++ [match x.vowel with | .i => 'i' | .u => 'u'])

def Ordinary (x : Request) :=
  x.front ≠ "" ∧ x.front.data.getLast? ≠ some 'a' ∧
  x.key ≠ "sakhi" ∧ x.key ≠ "pati"

def Domain (x : Request) :=
  Ordinary x ∧ x.count = 1 ∧ (x.row = .dat ∨ x.row = .loc)

def Suffix.row : Suffix → B063.Case
  | .nge => .dat
  | .ngi => .loc

def Suffix.index (s : Suffix) := Nominal.cellIndex s.row .sg

def velar : B008.Phone := .c (.stop .velar .nasal)

def recite : String → List B008.Phone
  | "ṅe" => [velar,B008.oral .e]
  | "ṅi" => [velar,B008.oral .i]
  | _ => []

/-- Parse the surviving vowel and retain the deleted ṅ in the analysis. -/
def parse (name : String) : Option Suffix :=
  let raw := recite name
  if ItMarkers.affixStart ItMarkers.lashaku
      {domain := .affix false true, text := raw, pos := 0, span := [velar]} then
    match B008.surface (.affix false true) raw with
    | [.v .e _ false] => some .nge
    | [.v .i _ false] => some .ngi
    | _ => none
  else none

theorem parsed (c : B063.Case) (s : Suffix) :
    parse (B063.sup c .sg) = some s ↔ c = s.row := by
  cases c <;> cases s <;> decide

def issue (x : Request) : Option Suffix :=
  let name := Nominal.notationOf (Nominal.recorded x.row .sg)
  if Nominal.acceptsNumber x.row x.count .sg &&
      Feminines.inflect ⟨.stem,x.key,x.row,.sg,x.key,name⟩ then
    parse name
  else none

-- connects: Panini.Whole.Attachment | Panini.Certified.Feminines | issued | The singular count and case index select a recited affix whose surviving vowel distinguishes the two obliques.
theorem issued (x : Request) (s : Suffix) :
    issue x = some s ↔ x.count = 1 ∧ x.row = s.row := by
  simp [issue,Nominal.number_iff,Nominal.Numbered,(Nominal.recitations x.row .sg).2.1,
    Feminines.exactSup.iff_spec,Feminines.isInflection,Feminines.Nominal,parsed]

def proposal (x : Request) (s : Suffix) (d : Reading) : Bases.Stem :=
  {key := x.key, gender := if x.fem then .fixedFem else .other,
   next := .sup s.index, takeOptional := d == .nadi,
   propose := if d == .nadi then .grantNadi else .grantGhi}

def enabled (x : Request) (s : Suffix) (d : Reading) : Bool :=
  x.front != "" && x.key != "sakhi" && x.key != "pati" &&
    match d with
    | .ghi => Bases.submit Bases.residue [.grantGhi] (proposal x s d)
    | .nadi => Bases.optionalNadi Bases.atNg (proposal x s d)

theorem short_iff (x : Request) :
    Bases.shortEnd x.key ↔ x.front.data.getLast? ≠ some 'a' := by
  rw [← (Bases.endings _).2]
  cases h : x.vowel <;>
    simp [Bases.lastIU,B013.iuFinal,Request.key,h,String.toList]

theorem marked (s : Suffix) : Bases.ngitSpec (.sup s.index) := by
  rw [← Bases.ngit_iff]
  cases s <;> decide

-- connects: Panini.Whole.Attachment | Panini.Certified.Bases | enabled_iff | Both marker-bearing cells admit feminine nadī in addition to the residual ghi analysis.
theorem enabled_iff (x : Request) (s : Suffix) (d : Reading) :
    enabled x s d = true ↔ Ordinary x ∧ (d = .ghi ∨ x.fem = true) := by
  cases d <;> cases g : x.fem <;>
    simp [enabled,Bases.exactNgit.iff_spec,Bases.exactResidue.iff_spec,
      Bases.ngSpec,Bases.ghiSpec,Bases.residual,Bases.classFour,Bases.shortFeminine,
      Bases.eitherNadi,proposal,marked,short_iff,g,Ordinary,and_assoc,and_left_comm,and_comm]

structure Port where
  front : String
  vowel : Short
  suffix : Suffix
  reading : Reading
  deriving Repr, DecidableEq

def port (x : Request) (s : Suffix) (d : Reading) : Port := ⟨x.front,x.vowel,s,d⟩

def branches (x : Request) (s : Suffix) :=
  ([Reading.ghi,.nadi].filter (enabled x s)).map fun d => (d,port x s d)

def start (x : Request) := (issue x).toList.flatMap (branches x)

def Initial (x : Request) (d : Reading) (p : Port) :=
  ∃ s, (x.count = 1 ∧ x.row = s.row) ∧
    (Ordinary x ∧ (d = .ghi ∨ x.fem = true)) ∧ p = port x s d

theorem started (x : Request) (d : Reading) (p : Port) :
    (d,p) ∈ start x ↔ Initial x d p := by
  have both (r : Reading) : r ∈ [Reading.ghi,.nadi] := by cases r <;> simp
  simp [start,branches,Initial,Option.mem_def,issued,both,enabled_iff,eq_comm (b := p)]
  constructor
  · rintro ⟨s,h,r,k,rfl,u⟩
    exact ⟨s,h,k,u⟩
  · rintro ⟨s,h,k,u⟩
    exact ⟨s,h,d,k,rfl,u⟩

theorem can_start (x : Request) : Domain x ↔ ∃ d p, Initial x d p := by
  constructor
  · rintro ⟨h,k,g|g⟩
    · exact ⟨.ghi,_,.nge,⟨k,g⟩,⟨h,.inl rfl⟩,rfl⟩
    · exact ⟨.ghi,_,.ngi,⟨k,g⟩,⟨h,.inl rfl⟩,rfl⟩
  · rintro ⟨_,_,s,⟨k,g⟩,⟨h,_⟩,_⟩
    exact ⟨h,k,by rw [g]; cases s <;> simp [Suffix.row]⟩

def first : Pass Request Reading Port :=
  ⟨Domain,Initial,start,started,can_start⟩

/-! The following step reads the inherited suP and designation, never
the original case request. The locative test runs before general guṇa. -/

def Short.phone : Short → Phone
  | .i => .p .i
  | .u => .p .u

def Suffix.body : Suffix → Phone
  | .nge => .p .e
  | .ngi => .p .i

def Short.grade : Short → VowelStrength.Edit
  | .i => VowelStrength.change .e
  | .u => VowelStrength.change .o

/-- Gender is consumed at the designation step. The four rules below
consult designation, never the unused gender field of the local query. -/
def site (v : Short) (s : Suffix) (d : Reading) (e : VowelStrength.Edit) :
    VowelStrength.Query :=
  {last := match v with | .i => .i | .u => .u
   ending := match s with | .nge => .sg .other | .ngi => .sg .ngi
   proposed := e, right := [s.body.radical],
   markers := if Bases.ngit (.sup s.index) then [.«ṅ»] else [],
   classOfStem := match d with | .ghi => .ghi | .nadi => .nadi}

open VowelStrength in
def choose (v : Short) (s : Suffix) (d : Reading) : Option Edit :=
  let q := site v s d
  if ghiAu (q pairedAu) then some pairedAu
  else if shortAm (q (replace .amLong)) then some (replace .amLong)
  else if ghiGrade (q v.grade) then some v.grade
  else if augmentNadi (q (prepose .atLong)) then some (prepose .atLong)
  else none

open VowelStrength in
theorem candidates (v : Short) (s : Suffix) (d : Reading) :
    (ghiAu (site v s d pairedAu) = true ↔ d = .ghi ∧ s = .ngi) ∧
    (shortAm (site v s d (replace .amLong)) = true ↔ d = .nadi ∧ s = .ngi) ∧
    (ghiGrade (site v s d v.grade) = true ↔ d = .ghi) ∧
    (augmentNadi (site v s d (prepose .atLong)) = true ↔ d = .nadi) := by
  rw [exactGhiAu.iff_spec,exactShortAm.iff_spec,exactGhiGrade.iff_spec,exactNadi.iff_spec]
  have ng : Bases.ngit (.sup s.index) = true := (Bases.ngit_iff _).mpr (marked s)
  cases v <;> cases d <;>
    simp [ghiAuSpec,shortAmSpec,ghiSpec,nadiSpec,NgitSup,Ghi,Nadi,ShortIU,Optionally,
      site,ng,Short.grade,pairedAu,change,replace,prepose,Sup] <;> cases s <;> simp

open VowelStrength in
theorem competition (v : Short) :
    ghiGrade (site v .ngi .ghi v.grade) = true ∧
    choose v .ngi .ghi = some pairedAu ∧ choose v .ngi .ghi ≠ some v.grade := by
  have h := candidates v .ngi .ghi
  have a : ghiAu (site v .ngi .ghi pairedAu) = true := h.1.mpr ⟨rfl,rfl⟩
  refine ⟨h.2.2.1.mpr rfl,?_,?_⟩
  · simp [choose,a]
  · simp only [choose,a,if_true]
    cases v <;> decide

structure Edge where
  left : Phone
  right : Phone
  rest : Form := []
  deriving Repr, DecidableEq

/-- Read all fields of the chosen instruction. In particular an edit
of both positions cannot be executed as just a replacement of ṅi. -/
def applyEdit (v : Short) (s : Suffix) (e : VowelStrength.Edit) : Option Edge := do
  let left ← match e.stemLast with
    | none => some v.phone
    | some .e => some (Phone.p .e)
    | some .o => some (.p .o)
    | some .a => some (.p .a)
    | _ => none
  let (right,rest) ← match e.suffix with
    | none => some (s.body,([] : Form))
    | some .amLong => some (Phone.aa,[Phone.p .m])
    | some .au => some (.p .au,[])
    | _ => none
  match e.beforeSuffix with
  | none => return ⟨left,right,rest⟩
  | some .atLong =>
    let w : Sandhi.Window := ⟨Sandhi.aa,.ordinary right,true,[Sandhi.basic .ai]⟩
    if Sandhi.augment ⟨w,.augmentAt⟩ then return ⟨left,.p .ai,rest⟩ else none
  | _ => none

def boundary (v : Short) (s : Suffix) (d : Reading) :=
  (choose v s d).bind (applyEdit v s)

def Expected : Short → Suffix → Reading → Edge
  | .i,.nge,.ghi => ⟨.p .e,.p .e,[]⟩
  | .u,.nge,.ghi => ⟨.p .o,.p .e,[]⟩
  | _,.ngi,.ghi => ⟨.p .a,.p .au,[]⟩
  | v,.nge,.nadi => ⟨v.phone,.p .ai,[]⟩
  | v,.ngi,.nadi => ⟨v.phone,.aa,[.p .m]⟩

-- connects: Panini.Certified.VowelStrength | Panini.Certified.Sandhi | boundary_eq | On the nadī dative path āṭ contracts with the surviving e before the stem can meet the ending.
theorem boundary_eq (v : Short) (s : Suffix) (d : Reading) :
    boundary v s d = some (Expected v s d) := by
  obtain ⟨a,b,c,f⟩ := candidates v s d
  have atE : Sandhi.augment
      ⟨⟨Sandhi.aa,Sandhi.basic .e,true,[Sandhi.basic .ai]⟩,.augmentAt⟩ = true := by
    rw [Sandhi.exactAt.iff_spec]
    exact ⟨rfl,rfl,rfl,.e,rfl,by decide⟩
  simp only [boundary,choose,a,b,c,f]
  cases s <;> cases d <;> cases v <;>
    simp [Expected,applyEdit,Short.grade,Short.phone,Suffix.body,VowelStrength.pairedAu,
      VowelStrength.change,VowelStrength.prepose,VowelStrength.replace,
      show Sandhi.Letter.ordinary (Phone.p .e) = Sandhi.basic .e from rfl,atE]

/-! Only the post-edit sounds enter the external stem/ending junction.
In this sublanguage the a + au site is the only joint vṛddhi site. -/

def segment (e : Edge) : Form :=
  if e.left == .p .a then [.p .au] else B126.beforeVowel e.left ++ [e.right]

def window (e : Edge) : Sandhi.Window :=
  ⟨.ordinary e.left,.ordinary e.right,true,(segment e).map .ordinary⟩

def licensed (e : Edge) :=
  Sandhi.beforeVowel Sandhi.yan (window e) ||
    (Sandhi.beforeVowel Sandhi.ec (window e) || Sandhi.elevated (window e))

theorem contact (v : Short) (s : Suffix) (d : Reading) :
    licensed (Expected v s d) = true := by
  rw [licensed,Bool.or_eq_true,Bool.or_eq_true,Sandhi.exactGlide.iff_spec,
    Sandhi.exactExpansion.iff_spec,Sandhi.exactVrddhi.iff_spec]
  cases s <;> cases d <;> cases v
  · exact .inr (.inl ⟨rfl,.inr (.inl (by decide)),.e,_,rfl,.head _,rfl⟩)
  · exact .inr (.inl ⟨rfl,.inr (.inl (by decide)),.o,_,rfl,.tail _ (.head _),rfl⟩)
  · exact .inl ⟨rfl,.inr (.inl (by decide)),.i,_,rfl,.head _,rfl⟩
  · exact .inl ⟨rfl,.inr (.inl (by decide)),.u,_,rfl,.tail _ (.head _),rfl⟩
  · exact .inr (.inr ⟨rfl,rfl,by unfold Sandhi.Ec; decide,.au,rfl,by decide⟩)
  · exact .inr (.inr ⟨rfl,rfl,by unfold Sandhi.Ec; decide,.au,rfl,by decide⟩)
  · exact .inl ⟨rfl,.inr (.inl (by decide)),.i,_,rfl,.head _,rfl⟩
  · exact .inl ⟨rfl,.inr (.inl (by decide)),.u,_,rfl,.tail _ (.head _),rfl⟩

def spell (e : Edge) :=
  Integration.Nasal.spell ((segment e ++ e.rest).map Grammar.Phonemes.from126)

def glide : Short → String
  | .i => "y"
  | .u => "v"

/-- Independent IAST characterization of the whole variable end. -/
def cadence (v : Short) : Suffix → Reading → String
  | .nge,.ghi => "a" ++ glide v ++ "e"
  | .ngi,.ghi => "au"
  | .nge,.nadi => glide v ++ "ai"
  | .ngi,.nadi => glide v ++ "ām"

theorem spelled (v : Short) (s : Suffix) (d : Reading) :
    spell (Expected v s d) = cadence v s d := by
  cases v <;> cases s <;> cases d <;> rfl

def realize (p : Port) : Option (Edge × String) := do
  let e ← boundary p.vowel p.suffix p.reading
  if licensed e then return (e,p.front ++ spell e) else none

theorem realized (p : Port) :
    realize p = some (Expected p.vowel p.suffix p.reading,
      p.front ++ cadence p.vowel p.suffix p.reading) := by
  simp [realize,boundary_eq,contact,spelled]

def Final (p : Port) (e : Edge) (w : String) :=
  e = Expected p.vowel p.suffix p.reading ∧
  w = p.front ++ cadence p.vowel p.suffix p.reading

def terminal : Pass Port Edge String where
  accepts _ := True
  allows := Final
  run p := (realize p).toList
  checked p e w := by simp [realized,Final]
  progress p := ⟨fun _ => ⟨_,_,rfl,rfl⟩,fun _ => trivial⟩

theorem safe : first.Feeds terminal := fun _ _ _ _ => trivial

def grammar := first.chain terminal safe

/-- No trace, selected designation, edit or test of the engine appears
in this relation. The additional vowel-glide realization is feminine. -/
def Surface (x : Request) (w : String) :=
  ∃ s : Suffix, x.count = 1 ∧ x.row = s.row ∧ Ordinary x ∧
    (w = x.front ++ cadence x.vowel s .ghi ∨
      x.fem = true ∧ w = x.front ++ cadence x.vowel s .nadi)

-- connects: Panini.Certified.Bases | Panini.Certified.VowelStrength | complete | The optional feminine designation and the assigned singular ending determine both the changed stem and the surviving suffix.
-- connects: Panini.Certified.VowelStrength | Panini.Certified.Sandhi | complete | The edited contact selects expansion, glide or merger and preserves the final m of the locative substitute.
theorem complete (x : Request) (w : String) :
    w ∈ grammar.outputs x ↔ Surface x w := by
  rw [Pass.realizes]
  change (∃ h : Reading × Port × Edge, Initial x h.1 h.2.1 ∧ Final h.2.1 h.2.2 w) ↔ _
  constructor
  · rintro ⟨⟨d,p,e⟩,hp,he⟩
    change Initial x d p at hp
    change Final p e w at he
    obtain ⟨s,⟨n,c⟩,⟨o,k⟩,rfl⟩ := hp
    obtain ⟨_,rfl⟩ := he
    refine ⟨s,n,c,o,?_⟩
    cases d
    · exact .inl rfl
    · exact .inr ⟨k.resolve_left (by decide),rfl⟩
  · rintro ⟨s,n,c,o,rfl|⟨f,rfl⟩⟩
    · exact ⟨(.ghi,port x s .ghi,Expected x.vowel s .ghi),
        ⟨s,⟨n,c⟩,⟨o,.inl rfl⟩,rfl⟩,rfl,rfl⟩
    · exact ⟨(.nadi,port x s .nadi,Expected x.vowel s .nadi),
        ⟨s,⟨n,c⟩,⟨o,.inr f⟩,rfl⟩,rfl,rfl⟩

theorem progress (x : Request) : grammar.run x ≠ [] ↔ Domain x :=
  (grammar.productive x).symm

/-- The loop-free second pass emits exactly one result per admitted
reading. The only list search in the first pass has two candidates. -/
theorem bound (x : Request) : (grammar.run x).length ≤ 2 := by
  rw [← List.length_map (f := Prod.snd),← Pass.outputs,grammar,Pass.outputs_chain]
  cases h : issue x with
  | none => simp [Pass.outputs,first,start,h]
  | some s =>
    cases g : enabled x s .ghi <;> cases n : enabled x s .nadi <;>
      simp [Pass.outputs,first,start,h,branches,g,n,terminal,realized]

theorem forms (x : Request) (s : Suffix) (o : Ordinary x)
    (k : x.count = 1) (c : x.row = s.row) :
    grammar.outputs x =
      [x.front ++ cadence x.vowel s .ghi] ++
        (if x.fem then [x.front ++ cadence x.vowel s .nadi] else []) := by
  have h := (issued x s).mpr ⟨k,c⟩
  have g := (enabled_iff x s .ghi).mpr ⟨o,.inl rfl⟩
  have n : enabled x s .nadi = x.fem := by
    rw [Bool.eq_iff_iff]
    simp [enabled_iff,o]
  rw [grammar,Pass.outputs_chain]
  cases f : x.fem <;>
    simp [Pass.outputs,first,start,h,branches,g,n,f,terminal,realized,port]

theorem examples :
    grammar.outputs ⟨"kṛt",.i,true,.dat,1⟩ = ["kṛtaye","kṛtyai"] ∧
    grammar.outputs ⟨"dhen",.u,true,.dat,1⟩ = ["dhenave","dhenvai"] ∧
    grammar.outputs ⟨"mat",.i,true,.loc,1⟩ = ["matau","matyām"] ∧
    grammar.outputs ⟨"dhen",.u,true,.loc,1⟩ = ["dhenau","dhenvām"] ∧
    grammar.outputs ⟨"agn",.i,false,.dat,1⟩ = ["agnaye"] ∧
    grammar.outputs ⟨"vāy",.u,false,.loc,1⟩ = ["vāyau"] := by decide +kernel

theorem controls :
    "agnyai" ∉ grammar.outputs ⟨"agn",.i,false,.dat,1⟩ ∧
    "matayi" ∉ grammar.outputs ⟨"mat",.i,true,.loc,1⟩ ∧
    "dhenvai" ∉ grammar.outputs ⟨"dhen",.u,true,.loc,1⟩ ∧
    grammar.outputs ⟨"dhen",.u,true,.dat,2⟩ = [] ∧
    grammar.outputs ⟨"mat",.i,true,.gen,1⟩ = [] ∧
    grammar.outputs ⟨"pat",.i,false,.dat,1⟩ = [] ∧
    grammar.outputs ⟨"na",.u,true,.loc,1⟩ = [] := by decide +kernel

end Panini.Whole.ObliqueGrade
