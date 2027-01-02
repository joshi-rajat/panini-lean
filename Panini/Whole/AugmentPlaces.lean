import Panini.Whole.NasalPlace
import Panini.Whole.Attachment
import Panini.Certified.AgreementEndings
import Panini.Certified.Declension
import Panini.Certified.VedicSubstitutes

/-!
# What survives at a 7.1 boundary?

Separate root, finite, absolutive and nominal boundaries. Each computation
works on an analysed occurrence. No text-wide freedom to apply a local
chandas alternative, accent assignment or full inflection is inferred.
Readings and examples follow the source notes of Certified.Augments and
Certified.VedicSubstitutes, in particular the Kāśikā on 7.1.40–50 and
57–66, and the Bahvṛca reading with v in 43.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.49.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.62.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.1.65.htm
* https://akshara.ru/sutraani/7/1/43
-/
namespace Panini.Whole.AugmentPlaces

open Batch Certified
open B163 (Stem Phone)
open Augments (Register)
open Integration.Nasal (spell)
local instance : Coe Sound Phone := ⟨Phone.listed⟩

/-!
## Roots with one jhal after the last vowel

The front can itself contain vowels and nasals. For the unnamed roots
we carry citation markers and assume no intervening change of the body.
The named entries are current aṅgas with their own lexical prescriptions.
Only positive num licenses and the explicit veto of 62 are reported.
The suffix and preverb analyses, including whether i is iṭ, are given.
In 65–66 the right side is prospective. We report just the root at
internal nasal assimilation, assuming the contact survives unchanged
to that step. In particular no selection between yat and ṇyat is made.
-/
namespace Roots
open Augments (Root Suffix Prior Site)

structure Input where
  root : Root
  front : Stem
  v : Phone
  c : Sound
  hv : B163.vowel v = true
  hc : B163.vowel (.listed c) = false
  hj : Sibilants.Jhal (Sibilants.lit c)
  marks : List String := []
  suffix : Suffix := .other
  sounds : Stem := []
  it : Bool := false
  prefixes : List Prior := []
  praise : Bool := false

def body (x : Input) := x.front ++ [x.v, .listed x.c]
def dental (x : Input) := x.front ++ [x.v, .listed .n, .listed x.c]

def atRoot (x : Input) (w : Stem) : Site :=
  ⟨x.root,body x,x.suffix,x.sounds,x.it,x.prefixes,x.praise,w⟩

def license (x : Input) (w : Stem) :=
  let q := atRoot x w
  (x.root == .other && Augments.iditRun ⟨.root,q.body,x.marks,w⟩) ||
    Augments.shaRun q || Augments.pairRun q || Augments.rabRun q ||
    Augments.labhBase q || Augments.angRun q || Augments.upaRun q || Augments.vetoRun q

def following (x : Input) : Stem :=
  if x.it then .listed .i :: x.sounds else x.sounds

def Open (x : Input) := ∃ a rest, following x = a :: rest ∧ Augments.Ac a

def Ordinary (x : Input) := Open x ∧ x.suffix ≠ .shap ∧ x.suffix ≠ .lit

def After (x : Input) (p : Prior) :=
  (∃ ps, x.prefixes = p :: ps) ∧ ∃ tail, following x = .listed .y :: tail

def Trigger (x : Input) :=
  (x.root = .other ∧ "i" ∈ x.marks) ∨
  (Augments.Mucadi x.root ∧ x.suffix = .sha) ∨
  (Open x ∧ (x.root = .jabh ∨ (x.root = .radh ∧ (x.it = false ∨ x.suffix = .lit)))) ∨
  (x.root = .rabh ∧ Ordinary x) ∨
  (x.root = .labh ∧ Ordinary x ∧ x.suffix ≠ .khal ∧ x.suffix ≠ .ghan ∧
    x.suffix ≠ .cin ∧ x.suffix ≠ .namul) ∨
  (x.root = .labh ∧ After x .ang) ∨
  (x.praise = true ∧ x.root = .labh ∧ After x .upa)

def Blocked (x : Input) := x.root = .radh ∧ x.suffix ≠ .lit ∧ x.it = true

theorem position (x : Input) : B163.num (body x) = dental x :=
  B163.num_at_last_vowel x.front [.listed x.c] x.v x.hv (by simp [x.hc])

theorem cut (x : Input) (w : Stem) : Augments.Augmented (body x) w ↔ w = dental x := by
  have h : (body x).any B163.vowel = true := by simp [body,List.any_append,x.hv]
  rw [← Augments.num_ok, and_iff_right h,position,eq_comm]

theorem blocked_open (x : Input) (h : Blocked x) : Open x :=
  ⟨.listed .i,x.sounds,by simp [following,h.2.2],by decide⟩

def Admitted (x : Input) (w : Stem) :=
  (Trigger x ∧ w = dental x) ∨ (Blocked x ∧ w = body x)

theorem license_iff (x : Input) (w : Stem) : license x w = true ↔ Admitted x w := by
  have veto : Augments.vetoRun (atRoot x w) = true ↔ Blocked x ∧ w = body x := by
    rw [Augments.exactRadhVeto.iff_spec]
    change (x.root = .radh ∧ x.suffix ≠ .lit ∧ x.it = true ∧ Open x ∧ w = body x) ↔ _
    exact ⟨fun ⟨a,b,c,_,e⟩ => ⟨⟨a,b,c⟩,e⟩, fun ⟨h,e⟩ =>
      ⟨h.1,h.2.1,h.2.2,blocked_open x h,e⟩⟩
  simp only [license,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,veto]
  simp only [Augments.exactIdit.iff_spec,Augments.exactMucadi.iff_spec,
    Augments.exactRadhJabh.iff_spec,Augments.exactRabh.iff_spec,
    Augments.exactLabhDefault.iff_spec,Augments.exactAng.iff_spec,
    Augments.exactUpa.iff_spec,Augments.IdIt,Augments.ShaNum,Augments.RadhJabh,
    Augments.RabhNum,Augments.LabhDefault,Augments.AngNum,Augments.UpaNum,
    Augments.FromPrefix,Augments.Starts,atRoot,Site.following,cut,Admitted,
    Trigger,Ordinary,After,Open,following,true_and,or_and_right,and_assoc,or_assoc]

def stems (x : Input) :=
  (body x :: (Integration.Nasal.place (body x)).toList).filter (license x)

theorem stems_iff (x : Input) (w : Stem) : w ∈ stems x ↔ Admitted x w := by
  have hv : (body x).any B163.vowel = true := by simp [body,List.any_append,x.hv]
  have hp : Integration.Nasal.place (body x) = some (dental x) := by
    rw [Integration.Nasal.place,Integration.Nasal.placement_eq,if_pos hv,← position]
    rfl
  rw [stems,List.mem_filter,license_iff,hp]
  refine and_iff_right_of_imp ?_
  rintro (⟨_,rfl⟩ | ⟨_,rfl⟩) <;> simp

/-- The right flank here is the part of the root following the nasal.
Absence of a nasal and retention of anusvāra are distinct. -/
abbrev Out := Stem × Option B200.Segment × Stem

def finish (x : Input) (w : Stem) : Out :=
  let k := x.front.length + 1
  let left := w.take k
  match w.drop k with
  | .listed .n :: .listed nextSound :: tail =>
    (left,some ((NasalPlace.assimilate .n nextSound).getD .anusvara),.listed nextSound :: tail)
  | rest => (left,none,rest)

def Nasal (nextSound : Sound) (s : B200.Segment) :=
  Consonants.NasalPartner nextSound s ∨ ((¬ ∃ z, Consonants.NasalPartner nextSound z) ∧ s = .anusvara)

theorem partner (x : Input) (s : B200.Segment) :
    NasalPlace.assimilate .n x.c = some s ↔ Consonants.NasalPartner x.c s := by
  have h : Sibilants.InternalSpec (NasalPlace.contact .n x.c) :=
    ⟨rfl,rfl,.inl rfl,x.hj,rfl⟩
  rw [NasalPlace.assimilate_iff,and_iff_right h]
  simp [Consonants.nasalSpec,NasalPlace.place]

theorem realized (x : Input) (s : B200.Segment) :
    (NasalPlace.assimilate .n x.c).getD .anusvara = s ↔ Nasal x.c s := by
  simp only [Nasal,← partner x]
  cases NasalPlace.assimilate .n x.c <;> simp [eq_comm]

private theorem split (x : Input) (tail : Stem) :
    let k := x.front.length + 1
    (x.front ++ x.v :: tail).take k = x.front ++ [x.v] ∧
    (x.front ++ x.v :: tail).drop k = tail := by
  have h : x.front.length + 1 = (x.front ++ [x.v]).length := by simp
  dsimp only
  rw [show x.front ++ x.v :: tail = x.front ++ [x.v] ++ tail by simp, h,
    List.take_left,List.drop_left]
  exact ⟨rfl,rfl⟩

def paths (x : Input) := (stems x).map fun w => (w,finish x w)

def Reading (x : Input) (w : Stem) (out : Out) :=
  (Trigger x ∧ w = dental x ∧
    ∃ s, Nasal x.c s ∧ out = (x.front ++ [x.v],some s,[.listed x.c])) ∨
  (Blocked x ∧ w = body x ∧ out = (x.front ++ [x.v],none,[.listed x.c]))

-- connects: Panini.Certified.Augments | Panini.Certified.Consonants | nasal_iff | Resolve root and suffix licensing before choosing the nasal partner of the actual final consonant.
theorem nasal_iff (x : Input) (w : Stem) (out : Out) :
    (w,out) ∈ paths x ↔ Reading x w out := by
  have hd : finish x (dental x) = (x.front ++ [x.v],
      some ((NasalPlace.assimilate .n x.c).getD .anusvara),[.listed x.c]) := by
    obtain ⟨a,b⟩ := split x [.listed .n,.listed x.c]
    simp only [finish,dental,a,b]
  have hb : finish x (body x) = (x.front ++ [x.v],none,[.listed x.c]) := by
    obtain ⟨a,b⟩ := split x [.listed x.c]
    simp only [finish,body,a,b]
    cases x.c <;> rfl
  simp only [paths,List.mem_map,Prod.mk.injEq,stems_iff,Admitted,Reading,← realized x]
  constructor
  · rintro ⟨_,⟨h,rfl⟩ | ⟨h,rfl⟩,rfl,rfl⟩
    · exact .inl ⟨h,rfl,_,rfl,hd⟩
    · exact .inr ⟨h,rfl,hb⟩
  · rintro (⟨h,rfl,_,rfl,rfl⟩ | ⟨h,rfl,rfl⟩)
    · exact ⟨_,.inl ⟨h,rfl⟩,rfl,hd⟩
    · exact ⟨_,.inr ⟨h,rfl⟩,rfl,hb⟩

end Roots

/-!
## Finite agreement and the address to a group

Four live ending types, suppressing further independent changes.
Secondary am is confined here to laṅ, luṅ, lṛṅ. The present gives
mas or te, and middle loṭ gives dhvam. A Vedic option is tried once,
on that input, never on the dental stop of a newly proposed dhvāt.
The words of the address must still be consecutive and the first must
actually contain the retained ending. A merely homophonous partition
with secondary am is insufficient. The separate output records the
boundary before any external sandhi.
-/
namespace Finite

open AgreementEndings (Cell)
open Augments (Affix)

structure Input where
  cell : Cell
  reg : Register
  host : Stem
  next : String

def am := Affix.amFromMip.sounds
def mOnly : Stem := [.listed .m]
def mas := Affix.mas.sounds
def masi : Stem := [.listed .m,.listed .a,.listed .s,.listed .i]
def te : Stem := [.listed .t,.listed .e]
def eOnly : Stem := [.listed .e]
def dhvam := Affix.dhvam.sounds
def dhvat : Stem := [.listed .dh,.listed .v,.aa,.listed .t]

def secondary (q : Cell) :=
  [AgreementEndings.Mode.lang,.lung,.lrng].contains q.mode &&
    AgreementEndings.sharedRun .four ⟨q,[.a,.m]⟩

def active (q : Cell) :=
  q.mode == .lat && AgreementEndings.test AgreementEndings.assign ⟨q,"mas"⟩

def middle (q : Cell) :=
  q.mode == .lat && AgreementEndings.middleRun .ti ⟨q,"te"⟩

def command (x : Input) :=
  x.cell.mode == (if x.reg.veda then .lotV else .lot) &&
    AgreementEndings.editRun .afterSV ⟨x.cell,[.dh,.v,.a,.m]⟩

def AmCell (q : Cell) :=
  (q.mode = .lang ∨ q.mode = .lung ∨ q.mode = .lrng) ∧
    q.pada = .para ∧ q.person = .uttama ∧ q.number = .sg

def MasCell (q : Cell) :=
  q.mode = .lat ∧ q.pada = .para ∧ q.person = .uttama ∧ q.number = .pl

def TeCell (q : Cell) :=
  q.mode = .lat ∧ q.pada = .atma ∧ q.person = .prathama ∧ q.number = .sg

def Command (x : Input) :=
  x.cell.mode = (if x.reg = .ordinary then .lot else .lotV) ∧
    x.cell.pada = .atma ∧ x.cell.person = .madhyama ∧ x.cell.number = .pl

theorem secondary_iff (q : Cell) : secondary q = true ↔ AmCell q := by
  rw [secondary,Bool.and_eq_true,AgreementEndings.exactSecondaryFour.iff_spec]
  cases h : q.mode <;>
    simp [AgreementEndings.sharedSpec,AgreementEndings.inheritance,AmCell,h]

theorem active_iff (q : Cell) : active q = true ↔ MasCell q := by
  rw [active,Bool.and_eq_true,AgreementEndings.exactTing.iff_spec]
  have h : B018.tingNames.toList[q.index]? = some "mas" ↔
      q.pada = .para ∧ q.person = .uttama ∧ q.number = .pl := by
    rcases q with ⟨l,d,p,n⟩
    change B018.tingNames.toList[(Cell.mk .lat d p n).index]? = some "mas" ↔
      d = .para ∧ p = .uttama ∧ n = .pl
    cases d <;> cases p <;> cases n <;> decide
  simp only [AgreementEndings.assignment,beq_iff_eq,h,MasCell]
  by_cases e : q.mode = .lat <;> simp [e]

theorem middle_iff (q : Cell) : middle q = true ↔ TeCell q := by
  rw [middle,Bool.and_eq_true,AgreementEndings.exactTi.iff_spec,beq_iff_eq]
  rcases q with ⟨l,d,p,n⟩
  by_cases h : l = .lat
  · subst l
    unfold AgreementEndings.middleSpec TeCell AgreementEndings.Tit
    cases d <;> cases p <;> cases n <;> decide
  · simp [TeCell,h]

theorem command_iff (x : Input) : command x = true ↔ Command x := by
  rw [command,Bool.and_eq_true,AgreementEndings.exactSV.iff_spec,beq_iff_eq]
  cases h : x.reg <;>
    simp [AgreementEndings.editSpec,AgreementEndings.scope,AgreementEndings.licensed,
      Command,Register.veda,h,and_assoc] <;>
    intro e <;> simp [e]

def accepts (x : Input) (w : Stem) :=
  (secondary x.cell && (w == am || Augments.vedicRun .mash
    ⟨x.reg,x.host,.amFromMip,.substitute "maś",w⟩)) ||
  (active x.cell && (w == mas || Augments.vedicRun .masi
    ⟨x.reg,x.host,.mas,.extend "i",w⟩)) ||
  (middle x.cell && (w == te || Augments.omitT
    ⟨x.reg,if x.cell.pada == .atma then .middle else .active,[],.listed .t,eOnly,w⟩)) ||
  (command x && (w == dhvam || Augments.vedicRun .dhvat
    ⟨x.reg,x.host,.dhvam,.substitute "dhvāt",w⟩))

def Form (x : Input) (w : Stem) :=
  (AmCell x.cell ∧ (w = am ∨ (x.reg ≠ .ordinary ∧ w = mOnly))) ∨
  (MasCell x.cell ∧ (w = mas ∨ (x.reg ≠ .ordinary ∧ w = masi))) ∨
  (TeCell x.cell ∧ (w = te ∨ (x.reg ≠ .ordinary ∧ w = eOnly))) ∨
  (Command x ∧ (w = dhvam ∨ (x.reg ≠ .ordinary ∧ w = dhvat)))

theorem accepts_iff (x : Input) (w : Stem) : accepts x w = true ↔ Form x w := by
  have loss : (middle x.cell && (w == te || Augments.omitT
      ⟨x.reg,if x.cell.pada == .atma then .middle else .active,[],.listed .t,eOnly,w⟩)) =
      true ↔ TeCell x.cell ∧ (w = te ∨ (x.reg ≠ .ordinary ∧ w = eOnly)) := by
    rw [Bool.and_eq_true,middle_iff]
    apply and_congr_right
    intro h
    simp [Augments.exactMiddleT.iff_spec,Augments.OptionalLoss,h.2.1,te,eOnly]
    by_cases m : w = [Phone.listed .t,.listed .e] <;> simp [m]
  simp only [accepts,Bool.or_eq_true,loss]
  simp [secondary_iff,active_iff,command_iff,Augments.exactMash.iff_spec,
    Augments.exactMasi.iff_spec,Augments.exactDhvat.iff_spec,Augments.Mash,Augments.Masi,
    Augments.Dhvat,Augments.VedicSite,Augments.Chosen,Form,mOnly,masi,dhvat,or_assoc]

def forms (x : Input) := [am,mOnly,mas,masi,te,eOnly,dhvam,dhvat].filter (accepts x)

-- connects: Panini.Certified.AgreementEndings | Panini.Certified.Augments | forms_iff | An agreement cell supplies am from mip, mas, te or dhvam before Vedic changes.
theorem forms_iff (x : Input) (w : Stem) : w ∈ forms x ↔ Form x w := by
  rw [forms,List.mem_filter,accepts_iff]
  refine and_iff_right_of_imp ?_
  rintro (⟨_,rfl|⟨_,rfl⟩⟩ | ⟨_,rfl|⟨_,rfl⟩⟩ | ⟨_,rfl|⟨_,rfl⟩⟩ |
    ⟨_,rfl|⟨_,rfl⟩⟩) <;> decide

inductive Output where
  | separate (first second : String)
  | joined (text : List Char)
  deriving DecidableEq

def join (x : Input) (w : Stem) :=
  let verb := spell x.host ++ spell w
  let proposal := verb.toList.dropLast.dropLast ++ ['a','i'] ++ x.next.toList.tail
  let pair := Output.separate verb x.next
  if w == dhvam && VedicSubstitutes.worship ⟨x.reg.veda,verb,x.next,proposal⟩
  then [pair,.joined proposal] else [pair]

def paths (x : Input) := (forms x).flatMap fun w => (join x w).map (w,·)

def Citation (x : Input) := x.reg ≠ .ordinary ∧ spell x.host = "yaja" ∧ x.next = "enam"

theorem dhvam_word (b : Stem) : spell b ++ spell dhvam = "yajadhvam" ↔ spell b = "yaja" := by
  constructor
  · intro h
    have e : (spell b).data ++ (spell dhvam).data = "yaja".data ++ (spell dhvam).data :=
      congrArg String.data h
    exact String.ext (List.append_cancel_right e)
  · intro h
    rw [h]
    rfl

theorem join_iff (x : Input) (w : Stem) (z : Output) :
    z ∈ join x w ↔ z = .separate (spell x.host ++ spell w) x.next ∨
      (w = dhvam ∧ Citation x ∧ z = .joined "yajadhvainam".toList) := by
  unfold join
  dsimp only
  split
  · rename_i h
    rw [Bool.and_eq_true,beq_iff_eq,VedicSubstitutes.exactWorship.iff_spec] at h
    obtain ⟨rfl,hv,hw,he,ho⟩ := h
    have hc : Citation x := ⟨(Register.veda_iff _).mp hv,(dhvam_word _).mp hw,he⟩
    dsimp only at ho
    rw [ho]
    simp [hc]
  · rename_i h
    rw [Bool.and_eq_true,beq_iff_eq,VedicSubstitutes.exactWorship.iff_spec] at h
    have absent : ¬ (w = dhvam ∧ Citation x) := by
      rintro ⟨rfl,hv,hw,he⟩
      have eq := (dhvam_word _).mpr hw
      apply h
      refine ⟨rfl,(Register.veda_iff _).mpr hv,eq,he,?_⟩
      dsimp only
      rw [eq,he]
      rfl
    simp [← and_assoc,absent]

-- connects: Panini.Certified.Augments | Panini.Certified.VedicSubstitutes | address_iff | Only retained dhvam in the cited address exposes the m for deletion and the vowel join.
theorem address_iff (x : Input) (w : Stem) (z : Output) :
    (w,z) ∈ paths x ↔ Form x w ∧
      (z = .separate (spell x.host ++ spell w) x.next ∨
        (w = dhvam ∧ Citation x ∧ z = .joined "yajadhvainam".toList)) := by
  simp only [paths,List.mem_flatMap,List.mem_map,Prod.mk.injEq,forms_iff]
  rw [← join_iff]
  constructor
  · rintro ⟨_,hf,_,hm,rfl,rfl⟩
    exact ⟨hf,hm⟩
  · rintro ⟨hf,hm⟩
    exact ⟨w,hf,z,hm,rfl,rfl⟩

end Finite

/-!
## The final vowel available to 49

As in Whole.Lyap, lyap consumes the ktvā site. Here the host is
supplied at this boundary, with separate open inventories of simple
ya citations and ordinary counterparts of the snātvī type. We keep
the right member alone, before e.g. tuk, with no claims about 48
or subsequent joining. The two additional readings are tried on
the actual suffix. Even a dictionary containing a yak-extended form
cannot turn its short final a into ī by 49.
-/
namespace Gerunds

open VedicSubstitutes (Citation Text)
open NasalPositions (Compound)

structure Input where
  reg : Register
  compound : Compound
  root : String
  body : Stem
  simple : List Citation := []
  longI : List Citation := []

inductive Ending where
  | ktva | lyap
  deriving DecidableEq

def affix : Ending → Augments.Affix
  | .ktva => .ktva
  | .lyap => .other [.listed .y,.listed .a]

def label : Ending → String
  | .ktva => "ktvā"
  | .lyap => "lyap"

def left : NasalPositions.LeftMember → VedicSubstitutes.Left
  | .none => .simple
  | .negative => .negative
  | .declined key => .declined key
  | .indeclinable key => .indeclinable key

def query (x : Input) (s : Ending) : VedicSubstitutes.Gerund :=
  ⟨x.reg.veda,left x.compound.member,x.compound.finalConstituent,
   x.root,spell x.body,x.compound.suffix,x.simple,(label s,(spell (affix s).sounds).toList)⟩

def replace (x : Input) :=
  CompoundGender.check NasalPositions.absolutive
    ⟨x.compound,(label .lyap,(affix .lyap).sounds)⟩

def select (x : Input) (s : Ending) :=
  (if s == .ktva then x.compound.suffix == "ktvā" && !replace x else replace x) ||
    VedicSubstitutes.applyApi (.suffix (query x s))

def CompoundEnd (x : Input) := (∃ k, x.compound.member = .indeclinable k) ∧
  x.compound.finalConstituent = true

def OtherYa (x : Input) := x.compound.member = .none ∧
  ∃ c ∈ Citation.mk "arc" "arcya" :: x.simple,
    c.root = x.root ∧ c.stem.toList = (spell x.body).toList ++ ['y','a']

def Available (x : Input) (s : Ending) :=
  x.compound.suffix = "ktvā" ∧
    match s with
    | .ktva => ¬ CompoundEnd x ∨ x.reg ≠ .ordinary
    | .lyap => CompoundEnd x ∨ (x.reg ≠ .ordinary ∧ OtherYa x)

theorem replace_iff (x : Input) :
    replace x = true ↔ x.compound.suffix = "ktvā" ∧ CompoundEnd x := by
  rw [replace,NasalPositions.exactLyap.iff_spec]
  simp [NasalPositions.Lyap,CompoundEnd,label,affix,Augments.Affix.sounds,and_comm,and_left_comm,and_assoc]

theorem api_iff (x : Input) (s : Ending) :
    VedicSubstitutes.applyApi (.suffix (query x s)) = true ↔
      x.reg ≠ .ordinary ∧ x.compound.suffix = "ktvā" ∧
        (CompoundEnd x ∨ (OtherYa x ∧ s = .lyap)) := by
  have reg : VedicSubstitutes.Regular (query x s) ↔ CompoundEnd x := by
    cases h : x.compound.member <;>
      simp [VedicSubstitutes.Regular,query,h,CompoundEnd,left]
  have simpUse : (query x s).left = .simple ↔ x.compound.member = .none := by
    cases h : x.compound.member <;> simp [query,h,left]
  have ly : (query x s).out = ("lyap",['y','a']) ↔ s = .lyap := by
    change (label s,(spell (affix s).sounds).toList) = _ ↔ _
    cases s <;> decide
  have kt : (query x s).out = ("ktvā",['t','v','ā']) ↔ s = .ktva := by
    change (label s,(spell (affix s).sounds).toList) = _ ↔ _
    cases s <;> decide
  rw [VedicSubstitutes.exactAlternatives.iff_spec]
  simp only [VedicSubstitutes.Api,VedicSubstitutes.Alternatives,reg,simpUse,ly,kt]
  cases s <;> simp [VedicSubstitutes.Atypical,query,OtherYa,Register.veda_iff,and_assoc]

theorem select_iff (x : Input) (s : Ending) : select x s = true ↔ Available x s := by
  cases s <;> simp only [select,Bool.or_eq_true,api_iff,beq_iff_eq,Available] <;>
    by_cases h : x.compound.suffix = "ktvā" <;> by_cases e : CompoundEnd x <;>
      simp [h,e,← Bool.not_eq_true,replace_iff]

def extended (s : Ending) : Augments.Result :=
  Augments.realize (affix s).sounds ⟨.extend "yak",[.listed .y,.listed .a,.listed .k],true⟩

def stages (x : Input) (s : Ending) :=
  let e := extended s
  let extra := Augments.vedicRun .yak ⟨x.reg,x.body,affix s,e⟩
  (affix s).sounds :: (if extra then [e.2] else [])

def ya : Stem := [.listed .y,.listed .a]
def tva := Augments.Affix.ktva.sounds
def tvaya := tva ++ ya

def Visible (x : Input) (s : Ending) (w : Stem) :=
  (s = .lyap ∧ w = ya) ∨
  (s = .ktva ∧ (w = tva ∨ (x.reg ≠ .ordinary ∧ w = tvaya)))

theorem stages_iff (x : Input) (s : Ending) (w : Stem) :
    w ∈ stages x s ↔ Visible x s w := by
  cases s <;>
    simp [stages,List.mem_ite_nil_right,Augments.exactYak.iff_spec,Augments.Yak,
      Augments.VedicSite,Augments.Chosen,Visible,affix,extended,Augments.realize,
      Augments.Affix.sounds,tva,tvaya,ya]

def ordinary (x : Input) (w : Stem) : Text :=
  (spell x.body).toList ++ (spell w).toList

def conclude (x : Input) (s : Ending) (w : Stem) :=
  let form := ordinary x w
  let trial := form.dropLast ++ ['ī']
  let citation := Citation.mk x.root (String.mk form)
  form :: (if VedicSubstitutes.snatvi ⟨x.reg.veda,citation,label s,x.longI,trial⟩
           then [trial] else [])

def Listed (x : Input) :=
  let c := Citation.mk x.root (String.mk ((spell x.body).toList ++ ['t','v','ā']))
  c = ⟨"snā","snātvā"⟩ ∨ c = ⟨"pā.drink","pītvā"⟩ ∨ c ∈ x.longI

def Spelling (x : Input) (s : Ending) (z : Text) :=
  let b := (spell x.body).toList
  (s = .lyap ∧ z = b ++ ['y','a']) ∨
  (s = .ktva ∧ (z = b ++ ['t','v','ā'] ∨
    (x.reg ≠ .ordinary ∧ Listed x ∧ z = b ++ ['t','v','ī']) ∨
    (x.reg ≠ .ordinary ∧ z = b ++ ['t','v','ā','y','a'])))

theorem conclude_iff (x : Input) (s : Ending) (w : Stem) (z : Text) :
    z ∈ conclude x s w ↔ z = ordinary x w ∨
      (x.reg ≠ .ordinary ∧ label s = "ktvā" ∧
        (let c := Citation.mk x.root (String.mk (ordinary x w))
         c = ⟨"snā","snātvā"⟩ ∨ c = ⟨"pā.drink","pītvā"⟩ ∨ c ∈ x.longI) ∧
        (ordinary x w).getLast? = some 'ā' ∧ z = (ordinary x w).dropLast ++ ['ī']) := by
  simp only [conclude,List.not_mem_nil,or_false,List.mem_cons,List.mem_ite_nil_right,List.mem_singleton,
    VedicSubstitutes.exactSnatvi.iff_spec,VedicSubstitutes.Snatvi,
    ← VedicSubstitutes.longI_iff,Register.veda_iff,String.toList,true_and,and_true,and_assoc]

def variants (x : Input) (s : Ending) := (stages x s).flatMap (conclude x s)

theorem variants_iff (x : Input) (s : Ending) (z : Text) :
    z ∈ variants x s ↔ Spelling x s z := by
  have sy : (spell ya).data = ['y','a'] := rfl
  have st : (spell tva).data = ['t','v','ā'] := rfl
  have se : (spell tvaya).data = ['t','v','ā','y','a'] := rfl
  cases s <;> simp only [variants,List.mem_flatMap,stages_iff,Visible]
  · simp [conclude_iff,ordinary,st,se,label,Spelling,Listed,or_and_right,
      exists_or,List.getLast?_append,List.dropLast_append_of_ne_nil,and_assoc,or_assoc]
  · simp [conclude_iff,ordinary,sy,label,Spelling]

def paths (x : Input) :=
  ([Ending.ktva,.lyap].filter (select x)).flatMap fun s => (variants x s).map (s,·)

-- connects: Panini.Certified.Augments | Panini.Certified.VedicSubstitutes | gerunds_iff | Retained ktvā exposes ā to a lexical ī choice while yak closes it with short a.
theorem gerunds_iff (x : Input) (s : Ending) (z : Text) :
    (s,z) ∈ paths x ↔ Available x s ∧ Spelling x s z := by
  have h : s ∈ [Ending.ktva,.lyap] := by cases s <;> simp
  simp only [paths,List.mem_flatMap,List.mem_filter,select_iff,List.mem_map,Prod.mk.injEq,
    variants_iff]
  constructor
  · rintro ⟨_,⟨_,ha⟩,_,hz,rfl,rfl⟩
    exact ⟨ha,hz⟩
  · rintro ⟨ha,hz⟩
    exact ⟨s,⟨h,ha⟩,z,hz,rfl,rfl⟩

end Gerunds

/-!
## Initial nuṭ versus final asuk on a live plural ending

The two positive Vedic domains are reported, including nonapplication
at each. Only non-neuter readings without the special numeral changes
are intended. Word, final lexical identity, gender and sarvanāman
designation are analyses. Case and an ordinary cardinal count supply
the technical affix. Following the order in Certified.Augments on 50,
jas plus asuk is no longer bare jas for 7.1.17. The result records
ending sounds before any junction with the stem or change of go.
-/
namespace Plural

structure Input where
  body : Stem
  head : Augments.Head
  gender : Declension.Gender
  cas : B063.Case
  count : Nat
  reg : Register
  sarva : Bool := false
  elided : Bool := false

def issued (x : Input) (name : String) :=
  !x.elided && x.gender != .neuter && Nominal.acceptsNumber x.cas x.count .pl &&
    Feminines.inflect ⟨.stem,spell x.body,x.cas,.pl,spell x.body,name⟩

def Live (x : Input) :=
  x.elided = false ∧ x.gender ≠ .neuter ∧ 3 ≤ x.count

theorem issued_iff (x : Input) (name : String) :
    issued x name = true ↔ Live x ∧ name = B063.sup x.cas .pl := by
  simp [issued,Live,Nominal.number_iff,Nominal.Numbered,Feminines.exactSup.iff_spec,
    Feminines.isInflection,Feminines.Nominal,and_assoc]

def bare : Stem := [.listed .a,.listed .s]
def doubleAs := bare ++ bare
def am : Stem := [.aa,.listed .m]
def nam : Stem := .listed .n :: am

def licenses (x : Input) (w : Stem) :=
  let affix : Augments.Affix := if issued x "jas" then .jas else .other []
  let slot : Option (B161.Case × B161.Count) :=
    if issued x "ām" then some (.gen,.pl) else none
  Augments.vedicRun .asuk ⟨x.reg,x.body,affix,.retain,w⟩ ||
    Augments.vedicRun .asuk ⟨x.reg,x.body,affix,.extend "asuk",w⟩ ||
    Augments.goRun {slot,body := x.body,reg := x.reg,finalLexeme := x.head,result := w}

def Jas (x : Input) := Live x ∧ x.cas = .nom ∧ x.reg ≠ .ordinary ∧ Augments.AFinal x.body
def Go (x : Input) := Live x ∧ x.cas = .gen ∧ x.reg = .rkFinal ∧ x.head = .go

def Allowed (x : Input) (w : Stem) :=
  (Jas x ∧ (w = bare ∨ w = doubleAs)) ∨ (Go x ∧ (w = am ∨ w = nam))

theorem licenses_iff (x : Input) (w : Stem) : licenses x w = true ↔ Allowed x w := by
  have hj : "jas" = B063.sup x.cas .pl ↔ x.cas = .nom := by cases x.cas <;> decide
  have ha : "ām" = B063.sup x.cas .pl ↔ x.cas = .gen := by cases x.cas <;> decide
  simp only [licenses,Bool.or_eq_true,Augments.exactAsuk.iff_spec,Augments.exactGo.iff_spec,
    Augments.Asuk,Augments.VedicSite,Augments.Chosen,Augments.GoAlternation,
    Augments.GenPl,issued_iff,hj,ha,Allowed,Jas,Go]
  simp [bare,doubleAs,am,nam,issued_iff,hj,ha]
  apply or_congr
  · rw [← and_or_left,← and_or_left]
    simp only [and_assoc,and_left_comm,and_comm]
  · simp only [and_assoc,or_comm]

def endings (x : Input) := [bare,doubleAs,am,nam].filter (licenses x)

theorem endings_iff (x : Input) (w : Stem) : w ∈ endings x ↔ Allowed x w := by
  rw [endings,List.mem_filter,licenses_iff]
  refine and_iff_right_of_imp ?_
  rintro (⟨_,rfl|rfl⟩ | ⟨_,rfl|rfl⟩) <;> decide

def pronoun (x : Input) : Declension.Plural :=
  ⟨(spell x.body).data, if x.sarva then .sarvanaman else .other,x.gender⟩

def finish (x : Input) (w : Stem) : Stem :=
  if w == bare && Declension.run .nominativePlural Declension.jas
    ⟨pronoun x,.nom,.pl,.replace "śī"⟩ then [.ii] else w

def Long (x : Input) :=
  x.sarva = true ∧ ∃ p, (spell x.body).data = p ++ ['a']

theorem bare_iff (x : Input) (h : Jas x) (z : Stem) : finish x bare = z ↔
    (Long x ∧ z = [.ii]) ∨ (¬Long x ∧ z = bare) := by
  have e : Declension.run .nominativePlural Declension.jas
      ⟨pronoun x,.nom,.pl,.replace "śī"⟩ = true ↔ Long x := by
    cases hs : x.sarva <;>
      simp [Declension.longShi.iff_spec,Declension.pronounJas,Declension.Slot,
        pronoun,Long,hs,h.1.2.1]
  by_cases k : Long x <;> simp [finish,e,k,eq_comm]

def Reading (x : Input) (w z : Stem) :=
  (Jas x ∧ ((w = doubleAs ∧ z = doubleAs) ∨
    (w = bare ∧ ((Long x ∧ z = [.ii]) ∨ (¬Long x ∧ z = bare))))) ∨
  (Go x ∧ (w = am ∨ w = nam) ∧ z = w)

def paths (x : Input) := (endings x).map fun w => (w,finish x w)

-- connects: Panini.Certified.Feminines | Panini.Certified.Augments | plural_iff | Recitation and cardinality select the actual plural cell before nuṭ or asuk.
-- connects: Panini.Certified.Augments | Panini.Certified.Declension | plural_iff | Only unextended jas remains a candidate for pronominal śī.
theorem plural_iff (x : Input) (w z : Stem) : (w,z) ∈ paths x ↔ Reading x w z := by
  simp only [paths,List.mem_map,endings_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨_,⟨h,rfl|rfl⟩ | ⟨h,rfl|rfl⟩,rfl,rfl⟩
    · exact .inl ⟨h,.inr ⟨rfl,(bare_iff x h _).mp rfl⟩⟩
    · exact .inl ⟨h,.inl ⟨rfl,rfl⟩⟩
    · exact .inr ⟨h,.inl rfl,rfl⟩
    · exact .inr ⟨h,.inr rfl,rfl⟩
  · rintro (⟨h,⟨rfl,rfl⟩ | ⟨rfl,e⟩⟩ | ⟨h,(rfl|rfl),rfl⟩)
    · exact ⟨_,.inl ⟨h,.inr rfl⟩,rfl,rfl⟩
    · exact ⟨_,.inl ⟨h,.inl rfl⟩,rfl,(bare_iff x h _).mpr e⟩
    · exact ⟨_,.inr ⟨h,.inl rfl⟩,rfl,rfl⟩
    · exact ⟨_,.inr ⟨h,.inr rfl⟩,rfl,rfl⟩

end Plural

namespace Roots

/-- Even when the vowel triggering 61 is present, its provenance can
exclude every nasal output. The ordinary result is then unique. -/
theorem veto (x : Input) (h : Blocked x) (w : Stem) (out : Out) :
    (w,out) ∈ paths x ↔
      w = body x ∧ out = (x.front ++ [x.v],none,[.listed x.c]) := by
  have absent : ¬ Trigger x := by
    simp [Trigger,h.1,h.2.2,h.2.1,Augments.Mucadi]
  simp [nasal_iff,Reading,h,absent]

theorem productive (x : Input) :
    (∃ w out, (w,out) ∈ paths x) ↔ Trigger x ∨ Blocked x := by
  constructor
  · rintro ⟨w,out,e⟩
    exact ((nasal_iff ..).mp e).imp And.left And.left
  · rintro (h|h)
    · exact ⟨_,_,(nasal_iff ..).mpr (.inl ⟨h,rfl,_,(realized ..).mp rfl,rfl⟩)⟩
    · exact ⟨_,_,(nasal_iff ..).mpr (.inr ⟨h,rfl,rfl⟩)⟩

private def radh : Input :=
  {root := .radh,front := [.listed .r],v := .listed .a,c := .dh,
   hv := rfl,hc := rfl,hj := ⟨.dh,rfl,by decide⟩,it := true,sounds := [.listed .t]}

example : let literal := {radh with it := false, sounds := [.listed .i,.listed .t]}
    following literal = following radh ∧
    paths radh = [(body radh,[.listed .r,.listed .a],none,[.listed .dh])] ∧
    paths literal = [(dental radh,[.listed .r,.listed .a],some (.bare .n),[.listed .dh])] ∧
    paths {radh with suffix := .lit} = paths literal := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def labh : Input :=
  {root := .labh,front := [.listed .l],v := .listed .a,c := .bh,
   hv := rfl,hc := rfl,hj := ⟨.bh,rfl,by decide⟩,sounds := [.listed .y,.listed .a],
   prefixes := [.upa]}

example : let nasal : List (Stem × Out) :=
      [(dental labh,[.listed .l,.listed .a],some (.bare .m),[.listed .bh])]
    paths labh = [] ∧ paths {labh with praise := true} = nasal ∧
    paths {labh with prefixes := [.ang]} = nasal ∧
    paths {labh with prefixes := [.other,.ang]} = [] ∧
    paths {labh with sounds := [.listed .a]} = nasal ∧
    paths {labh with sounds := [.listed .a],suffix := .ghan} = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

example : let grasp := {labh with
      root := .rabh,front := [.listed .r],sounds := [.listed .a],prefixes := []}
    paths grasp = [(dental grasp,[.listed .r,.listed .a],some (.bare .m),[.listed .bh])] ∧
    paths {grasp with suffix := .shap} = [] ∧ paths {grasp with suffix := .lit} = [] := by
  exact ⟨rfl,rfl,rfl⟩

example : let yawn := {labh with
      root := .jabh,front := [.listed .j],sounds := [.listed .t],prefixes := [],it := true}
    paths yawn = [(dental yawn,[.listed .j,.listed .a],some (.bare .m),[.listed .bh])] ∧
    paths {yawn with it := false} = [] := by
  exact ⟨rfl,rfl⟩

private def muc : Input :=
  {root := .muc,front := [.listed .m],v := .listed .u,c := .c,
   hv := rfl,hc := rfl,hj := ⟨.c,rfl,by decide⟩,sounds := [.listed .a],suffix := .sha}

example : paths muc =
      [(dental muc,[.listed .m,.listed .u],some (.bare .«ñ»),[.listed .c])] ∧
    paths {muc with suffix := .shap} = [] := by decide

/-- A sibilant has no homorganic nasal partner at this contact. -/
private def pish : Input :=
  {root := .pish,front := [.listed .p],v := .listed .i,c := .«ś»,
   hv := rfl,hc := rfl,hj := ⟨.«ś»,rfl,by decide⟩,sounds := [.listed .a],suffix := .sha}

example : paths pish =
    [(dental pish,[.listed .p,.listed .i],some .anusvara,[.listed .«ś»])] := rfl

private def kud : Input :=
  {root := .other,front := [.listed .k],v := .listed .u,c := .«ḍ»,
   hv := rfl,hc := rfl,hj := ⟨.«ḍ»,rfl,by decide⟩,marks := ["i"]}

example : paths kud =
      [(dental kud,[.listed .k,.listed .u],some (.bare .«ṇ»),[.listed .«ḍ»])] ∧
    paths {kud with marks := ["ir"]} = [] ∧
    paths {kud with marks := ["ī"]} = [] := by
  exact ⟨rfl,rfl,rfl⟩

end Roots

namespace Finite

theorem citation_iff (x : Input) (w : Stem) (text : List Char) :
    (w,Output.joined text) ∈ paths x ↔
      Command x ∧ Citation x ∧ w = dhvam ∧ text = "yajadhvainam".toList := by
  have f : Form x dhvam ↔ Command x := by
    simp [Form,dhvam,am,mOnly,mas,masi,te,eOnly,dhvat,Augments.Affix.sounds]
  rw [address_iff]
  by_cases h : w = dhvam <;> simp [h,f]

private def worship : Input :=
  ⟨⟨.lotV,.atma,.madhyama,.pl⟩,.vedic,[.listed .y,.listed .a,.listed .j,.listed .a],"enam"⟩

example : paths worship =
      [(dhvam,.separate "yajadhvam" "enam"),(dhvam,.joined "yajadhvainam".toList),
        (dhvat,.separate "yajadhvāt" "enam")] ∧
    paths {worship with cell := {worship.cell with mode := .lot},reg := .ordinary} =
      [(dhvam,.separate "yajadhvam" "enam")] := by decide

example : forms {worship with cell := ⟨.lung,.para,.uttama,.sg⟩} = [am,mOnly] ∧
    forms {worship with cell := ⟨.lat,.para,.uttama,.sg⟩} = [] ∧
    forms {worship with cell := ⟨.lat,.para,.uttama,.pl⟩} = [mas,masi] ∧
    forms {worship with cell := ⟨.lat,.atma,.prathama,.sg⟩} = [te,eOnly] ∧
    forms {worship with cell := ⟨.lat,.atma,.prathama,.sg⟩,reg := .ordinary} =
      [te] := by decide

end Finite

namespace Gerunds

private def bathe : Input :=
  {reg := .vedic,compound := ⟨.none,false,"ktvā"⟩,root := "snā",
   body := [.listed .s,.listed .n,.aa],longI := [⟨"snā","snātvāya"⟩]}

example : paths bathe =
      [(.ktva,"snātvā".toList),(.ktva,"snātvī".toList),(.ktva,"snātvāya".toList)] ∧
    paths {bathe with reg := .ordinary} = [(.ktva,"snātvā".toList)] ∧
    paths {bathe with root := "other",longI := []} =
      [(.ktva,"snātvā".toList),(.ktva,"snātvāya".toList)] := by decide

example : let use := {bathe with compound := ⟨.indeclinable "pra",true,"ktvā"⟩}
    paths {use with reg := .ordinary} = [(.lyap,"snāya".toList)] ∧
    paths use = paths bathe ++ [(.lyap,"snāya".toList)] ∧
    paths {use with compound := ⟨.indeclinable "pra",true,"other"⟩} = [] := by decide

end Gerunds

namespace Plural

private def purva : Input :=
  {body := [.listed .p,.uu,.listed .r,.listed .v,.listed .a],head := .other,
   gender := .masculine,cas := .nom,count := 3,reg := .vedic,sarva := true}

example : paths purva = [(bare,[.ii]),(doubleAs,doubleAs)] ∧
    paths {purva with sarva := false} = [(bare,bare),(doubleAs,doubleAs)] ∧
    paths {purva with count := 2} = [] ∧ paths {purva with cas := .acc} = [] ∧
    paths {purva with elided := true} = [] := by decide

private def cow : Input :=
  {body := [.listed .g,.listed .o],head := .go,gender := .feminine,
   cas := .gen,count := 5,reg := .rkFinal}

example : paths cow = [(am,am),(nam,nam)] ∧ paths {cow with reg := .vedic} = [] ∧
    paths {cow with head := .other} = [] ∧ paths {cow with cas := .loc} = [] := by decide

end Plural
end Panini.Whole.AugmentPlaces
