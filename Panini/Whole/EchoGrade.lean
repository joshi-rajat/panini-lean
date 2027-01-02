import Panini.Certified.Sandhi
import Panini.Certified.PronounScope
import Panini.Certified.ConsonantChoice
import Panini.Certified.EchoVowels
import Panini.Certified.RootDoubling
import Panini.Whole.BirthPlace
import Panini.Whole.Manner

/-!
# The effective stem at the suffix boundary in 7.4

The main window is 7.4.21–39. Follow the Kāśikā readings recorded in
`Certified.EchoVowels` and `Certified.RootDoubling`, and the ordering
and register contrasts exemplified in `Batch.B177` and `Batch.B178`.
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/7/04/

The input describes one analyzed constituent. Its initial cluster is
separate from any earlier prefix, copy or suṭ. The last vowel belongs
to the a/i/u/ṛ families. An optional closing h permits ūh. The caller
supplies the effective affix, lexical identifications and prefix history.
The retained marker, initial y, kṛt status and sārvadhātuka status come
from that one affix. The named liṅ context here is the y-initial kit
benedictive. Residual affixes exclude the named contexts.

The general length operation supplies the intermediate vowel seen by
7.4.24. Rules 27–33 compete for the original final vowel.
The Vedic prohibition targets two proposals individually, leaving the
stipulations available even when their effect is also lengthening.
As in B178, the sense distinctions of 34 are tested in speech. Assume
any independent augment such as asuk has already been dealt with.
The output excludes the affix and surrounding material. An unchanged
stem means only that this window makes no further change. This does
not license the affix or determine accent, copying or subsequent sandhi.
-/

namespace Panini.Whole.EchoGrade

open Certified EchoVowels
open Batch
open BirthPlace (prefer Wins prefer_iff)

private theorem outputs {α β : Type} [DecidableEq β] {id : String}
    {f : α → List β} {P : CompoundGender.Query α β → Prop}
    (h : RuleExact id (CompoundGender.check f) P) (x : α) (y : β) :
    y ∈ f x ↔ P ⟨x,y⟩ :=
  (CompoundGender.check_iff f ⟨x,y⟩).symm.trans (h.iff_spec _)

def sounds (f : B126.Form) : B177.Sounds :=
  f.map (fun p => Manner.iast [p])

inductive Vowel where
  | a | aa | i | ii | u | uu | r | rr
  deriving DecidableEq

def Vowel.phone : Vowel → B126.Phone
  | .a => .p .a | .aa => .aa | .i => .p .i | .ii => .ii
  | .u => .p .u | .uu => .uu | .r => .p .«ṛ» | .rr => .rr

def Vowel.base : Vowel → B177.Vowel
  | .a => .a | .aa => .aa | .i => .i | .ii => .ii
  | .u => .u | .uu => .uu | .r => .vocalR | .rr => .longR

def Vowel.letter : Vowel → Char
  | .a => 'a' | .aa => 'ā' | .i => 'i' | .ii => 'ī'
  | .u => 'u' | .uu => 'ū' | .r => 'ṛ' | .rr => 'ṝ'

def Vowel.long : Vowel → Vowel
  | .a | .aa => .aa | .i | .ii => .ii | .u | .uu => .uu | .r | .rr => .rr

inductive Affix where
  | cvi | kyac | yak | yang | sha
  | blessing (tail : B126.Form)
  | other (name : String) (body : B126.Form) (mark : B177.Marker) (krt sarva : Bool)
  deriving DecidableEq

def Affix.body : Affix → B126.Form
  | .cvi => []
  | .kyac | .yak | .yang => [.p .y,.p .a]
  | .sha => [.p .a]
  | .blessing t => .p .y :: t
  | .other _ f _ _ _ => f

def Affix.mark : Affix → B177.Marker
  | .kyac | .yak | .blessing _ => .kit
  | .yang => .ngit
  | .other _ _ m _ _ => m
  | _ => .other

def Affix.sarva : Affix → Bool
  | .other _ _ _ _ s => s
  | .sha => true
  | _ => false

def Affix.krt : Affix → Bool
  | .other _ _ _ k _ => k
  | _ => false

def Affix.context : Affix → B178.Context
  | .cvi => .cvi | .kyac => .kyac | .yak => .yak
  | .yang => .yang | .sha => .sha | .blessing _ => .benedictiveY
  | .other _ f m k s => .other ⟨f.head? == some (.p .y),k,s,m != .other⟩

def Affix.analysis (a : Affix) : B126.Affix :=
  ⟨if a.krt then .krt else if a = .cvi then .taddhita else .other,
   match a.mark with
   | .kit => [.k]
   | .ngit => [.«ṅ»]
   | .other => [],
   a.body⟩

def Affix.name : Affix → String
  | .cvi => "cvi" | .kyac => "kyac" | .yak => "yak" | .yang => "yaṅ"
  | .sha => "śa" | .blessing _ => "liṅ" | .other n .. => n

structure Site where
  initial : B126.Form
  inside : B126.Form := []
  last : Vowel
  closed : Bool := false
  word : Verb := .other
  arti : Bool := false
  left : Left := .noPrefix
  affix : Affix
  register : Register := .speech
  sense : B178.Sense := .ordinaryWish

def Site.front (x : Site) := x.initial ++ x.inside

def Site.base (x : Site) (v : Vowel) : B177.Base :=
  ⟨sounds x.front,v.base,if x.closed then ["h"] else []⟩

def Site.spell (x : Site) (v : Vowel) := String.join (x.base v).sounds

def Site.y (x : Site) (v : Vowel) : YSite :=
  ⟨x.word,x.base v,⟨sounds x.affix.body,x.affix.mark,x.affix.sarva⟩,x.left,
    x.affix.context == .benedictiveY⟩

def Site.nom (x : Site) : Nominal :=
  ⟨String.join (sounds x.front),x.last.letter,x.affix.context,
   if x.register = .speech then x.sense else .ordinaryWish,x.register⟩

def Site.r (x : Site) : Liquid :=
  ⟨[],sounds x.initial,sounds x.inside,x.last.base,x.arti,x.affix.context⟩

/-! The regular length proposal is evaluated at the full vowel-final
stem and projected back to the vowel. The cvi branch is keyed by the
identified affix, independently of the spelling of residual names. -/

def terminal (x : Site) : RootDoubling.Terminal :=
  ⟨x.front ++ [x.last.phone],x.affix.analysis,x.affix.sarva,x.affix.name,
   x.front ++ [x.last.long.phone]⟩

def extend (x : Site) :=
  !x.closed && (if x.affix = .cvi then RootDoubling.cviLength (terminal x)
                else RootDoubling.yLength (terminal x))

def Domain (x : Site) : Prop :=
  x.closed = false ∧ (x.affix = .cvi ∨
    ((∃ t, x.affix.body = .p .y :: t) ∧ x.affix.krt = false ∧ x.affix.sarva = false ∧
      (x.affix.mark = .kit ∨ x.affix.mark = .ngit)))

private theorem longer (x : Site) : RootDoubling.HasLength (terminal x) := by
  refine ⟨x.front,x.last.phone,x.last.long.phone,rfl,?_,rfl⟩
  cases x.last <;> unfold RootDoubling.LongForm <;> decide

theorem extend_iff (x : Site) : extend x = true ↔ Domain x := by
  have k : x.affix.analysis.family ≠ .krt ↔ x.affix.krt = false := by
    cases e : x.affix.krt <;> by_cases hc : x.affix = .cvi <;>
      simp [Affix.analysis,e,hc] at * <;> simp_all [Affix.krt]
  have m : (.k ∈ x.affix.analysis.markers ∨ .«ṅ» ∈ x.affix.analysis.markers) ↔
      x.affix.mark = .kit ∨ x.affix.mark = .ngit := by
    cases e : x.affix.mark <;> simp [Affix.analysis,e]
  by_cases h : x.affix = .cvi
  · have a := (RootDoubling.exactCvi.iff_spec (terminal x)).mpr
      ⟨by simp [terminal,h,Affix.name],longer x⟩
    simp [extend,Domain,h,a]
  · have a := RootDoubling.exactY.iff_spec (terminal x)
    simp only [RootDoubling.YLength,longer,and_true] at a
    rw [extend,if_neg h,Bool.and_eq_true,Bool.not_eq_true',a,Domain,or_iff_right h]
    simp only [terminal,k,m]
    rfl

def staged (x : Site) := if extend x then x.last.long else x.last

def Quantity (x : Site) (v : Vowel) :=
  (Domain x ∧ v = x.last.long) ∨ (¬Domain x ∧ v = x.last)

theorem staged_iff (x : Site) (v : Vowel) : v = staged x ↔ Quantity x v := by
  by_cases h : Domain x <;> simp [staged,extend_iff,Quantity,h]

/-! The target of a veto matters. In particular a specific ā, even
on a base subject to both vetoes, remains a possible lexical output. -/

def restrictStep (x : Site) (k : Step) (xs : List String) :=
  if CompoundGender.check ban ⟨x.nom,k⟩ then [] else xs

theorem restrict_iff (x : Site) (k : Step) (xs : List String) (w : String) :
    w ∈ restrictStep x k xs ↔ ¬Blocked ⟨x.nom,k⟩ ∧ w ∈ xs := by
  simp [restrictStep,List.mem_ite_nil_left,exactBan.iff_spec]

def ordinary (x : Site) (v : Vowel) :=
  prefer (restrictStep x .lengthen [x.spell v]) [x.spell x.last]

def Ordinary (x : Site) (v : Vowel) (w : String) :=
  (Blocked ⟨x.nom,.lengthen⟩ ∧ w = x.spell x.last) ∨
  (¬Blocked ⟨x.nom,.lengthen⟩ ∧ w = x.spell v)

theorem ordinary_iff (x : Site) (v : Vowel) (w : String) :
    w ∈ ordinary x v ↔ Ordinary x v w := by
  by_cases h : Blocked ⟨x.nom,.lengthen⟩ <;>
    simp [ordinary,restrictStep,prefer,exactBan.iff_spec,Ordinary,h]

def substitutes (x : Site) :=
  if x.closed then [] else
    (liquid generalR ["r","ī"] x.r).map String.join ++
    (replaceLast (ordinaryI .cvi) 'ī' x.nom ++
     restrictStep x .changeToI (replaceLast (ordinaryI .kyac) 'ī' x.nom))

def Substitution (x : Site) (w : String) :=
  x.closed = false ∧
  ((∃ u, (GeneralR x.r ∧ LiquidAnswer ⟨x.r,u⟩ ["r","ī"]) ∧ String.join u = w) ∨
    FinalI .cvi ⟨x.nom,w⟩ ∨
    (¬Blocked ⟨x.nom,.changeToI⟩ ∧ FinalI .kyac ⟨x.nom,w⟩))

theorem substitutes_iff (x : Site) (w : String) :
    w ∈ substitutes x ↔ Substitution x w := by
  simp only [substitutes,Substitution,List.mem_ite_nil_left,List.mem_append,List.mem_map,
    restrict_iff,outputs exactLongRi,outputs exactCviI,outputs exactKyacI]
  simp

def liquids (x : Site) :=
  liquid shortR ["r","i"] x.r ++
    (liquid specialR B177.arGrade x.r ++ liquid intensive B177.arGrade x.r)

def LiquidResult (x : Site) (u : B177.Sounds) :=
  (ShortR x.r ∧ LiquidAnswer ⟨x.r,u⟩ ["r","i"]) ∨
  ((SpecialR x.r ∨ (x.r.next = .yang ∧ ClusterRoot x.r)) ∧
    LiquidAnswer ⟨x.r,u⟩ ["a","r"])

theorem liquids_iff (x : Site) (u : B177.Sounds) :
    u ∈ liquids x ↔ LiquidResult x u := by
  simp only [liquids,List.mem_append,outputs exactShortRi,outputs exactSpecialR,
    outputs exactIntensive,LiquidResult,or_and_right]

def lexical (n : Nominal) :=
  replaceLast nasalRoot 'ī' n ++
    (lexemes (fun _ => true) desires n ++
    (lexemes vedic special n ++
    (lexemes vedic vedicA n ++
    (lexemes (· == .yajus true) yajusA n ++ lexemes (· == .verse) verseDrop n))))

def Lexical (q : NTest) :=
  SpecialIntensive q ∨ Desire q ∨ Stipulated q ∨ HorseAndEvil q ∨
  SpecialYajus q ∨ VerseLoss q

theorem lexical_iff (n : Nominal) (w : String) :
    w ∈ lexical n ↔ Lexical ⟨n,w⟩ := by
  simp only [lexical,List.mem_append,Lexical,outputs exactIntensiveI,outputs exactDesire,
    outputs exactStipulated,outputs exactHorse,outputs exactYajus,outputs exactVerseLoss]

def roots (x : Site) (v : Vowel) :=
  let y := x.y x.last
  sleepGrade y ++ (sleepAy y ++ (uhShort y ++ goShort (x.y v)))

def RadicalResult (x : Site) (v : Vowel) (u : B177.Sounds) :=
  let q : YTest := ⟨x.y x.last,u⟩
  SleepGrade q ∨ SleepAy q ∨ ShortUh q ∨ ShortGo ⟨x.y v,u⟩

theorem roots_iff (x : Site) (v : Vowel) (u : B177.Sounds) :
    u ∈ roots x v ↔ RadicalResult x v u := by
  simp only [roots,List.mem_append,RadicalResult,outputs exactSleep,outputs exactAy,
    outputs exactUh,outputs exactIn]

def exceptions (x : Site) (v : Vowel) :=
  (roots x v).map String.join ++
    (if x.closed then [] else (liquids x).map String.join ++ lexical x.nom)

def ExceptionAt (x : Site) (v : Vowel) (w : String) :=
  (∃ u, RadicalResult x v u ∧ String.join u = w) ∨
  (x.closed = false ∧ ((∃ u, LiquidResult x u ∧ String.join u = w) ∨ Lexical ⟨x.nom,w⟩))

theorem exceptions_iff (x : Site) (v : Vowel) (w : String) :
    w ∈ exceptions x v ↔ ExceptionAt x v w := by
  simp [exceptions,ExceptionAt,List.mem_ite_nil_left,roots_iff,liquids_iff,lexical_iff]

def grades (x : Site) :=
  let v := staged x
  prefer (exceptions x v) (prefer (substitutes x) (ordinary x v))

def Reading (x : Site) (w : String) :=
  ∃ v, Quantity x v ∧ Wins (ExceptionAt x v) (Wins (Substitution x) (Ordinary x v)) w

-- connects: Panini.Certified.RootDoubling | Panini.Certified.EchoVowels | grades_iff | Feed regular length to iṇ while resolving the stem substitutions, register vetoes and narrower lexical exceptions on the same input.
theorem grades_iff (x : Site) (w : String) : w ∈ grades x ↔ Reading x w := by
  simp only [Reading,← staged_iff,exists_eq_left]
  exact prefer_iff (exceptions_iff x _) (prefer_iff (substitutes_iff x) (ordinary_iff x _)) w

theorem has_grade (x : Site) : grades x ≠ [] := by
  apply BirthPlace.productive_prefer
  apply BirthPlace.productive_prefer
  exact BirthPlace.productive_prefer _ _ (List.cons_ne_nil _ _)

/-- On a Vedic a/ā stem outside putra, neither general ī nor ā
can reappear as a fallback. Any non-identity must be a stipulation.
The other lexical tags cannot force a radical edit on such a stem. -/
theorem vedic_residue (x : Site) (h : x.affix = .kyac) (op : x.closed = false)
    (a : x.last = .a ∨ x.last = .aa) (r : x.register ≠ .speech)
    (p : x.nom.text ≠ "putra") (w : String) :
    w ∈ grades x ↔ Lexical ⟨x.nom,w⟩ ∨
      (¬ ∃ z, Lexical ⟨x.nom,z⟩) ∧ w = x.spell x.last := by
  have banBoth (s : Step) (hs : s = .lengthen ∨ s = .changeToI) :
      Blocked ⟨x.nom,s⟩ := by
    refine ⟨by simp [Site.nom,h,Affix.context],r,?_,p,hs⟩
    rcases a with ha | ha <;> simp [Site.nom,ha,Vowel.letter]
  have sub (z : String) : ¬ Substitution x z := by
    rintro ⟨_,⟨_,⟨_,bad,_⟩,_⟩|⟨bad,_⟩|⟨bad,_⟩⟩
    · rcases a with ha | ha <;> simp [Site.r,ha,Vowel.base] at bad
    · simp [Site.nom,h,Affix.context] at bad
    · exact bad (banBoth _ (.inr rfl))
  have ex (v : Vowel) (z : String) : ExceptionAt x v z ↔ Lexical ⟨x.nom,z⟩ := by
    have noRoot (u : B177.Sounds) : ¬ RadicalResult x v u := by
      rcases a with ha | ha <;>
        simp [RadicalResult,SleepGrade,Sleeping,SleepAy,ShortUh,ShortGo,
          Site.y,Site.base,ha,Vowel.base,h,Affix.context]
    have noR (u : B177.Sounds) : ¬ LiquidResult x u := by
      rcases a with ha | ha <;> simp [LiquidResult,LiquidAnswer,Site.r,ha,Vowel.base]
    simp [ExceptionAt,noRoot,noR,op]
  simp [grades_iff,Reading,← staged_iff,Wins,ex,sub,Ordinary,banBoth _ (.inl rfl)]

def eti (l : Left) (t : B126.Form) : Site :=
  {initial := [],last := .i,word := .go,left := l,affix := .blessing t}

/-- The same kit ending first produces ī. Only an independently
visible preverb lets the subsequent shortening undo that length. -/
theorem eti_iff (l : Left) (t : B126.Form) (w : String) :
    w ∈ grades (eti l t) ↔
      ((∃ name, l = .independent name) ∧ w = "i") ∨
      (¬ (∃ name, l = .independent name) ∧ w = "ī") := by
  have q : staged (eti l t) = .ii := by
    symm
    apply (staged_iff _ _).mpr
    exact .inl ⟨⟨rfl,.inr ⟨⟨t,rfl⟩,rfl,rfl,.inl rfl⟩⟩,rfl⟩
  have a : ordinary (eti l t) .ii = ["ī"] := rfl
  have b : substitutes (eti l t) = [] := rfl
  have c (z : String) : ExceptionAt (eti l t) .ii z ↔
      (∃ name, l = .independent name) ∧ "i" = z := by
    have ey : String.join ["y"] = "y" := rfl
    have e : String.join ["i"] = "i" := rfl
    simp [ExceptionAt,RadicalResult,SleepGrade,Sleeping,SleepAy,ShortUh,ShortGo,Preceding,
      LiquidResult,LiquidAnswer,Lexical,SpecialIntensive,Desire,Stipulated,HorseAndEvil,
      SpecialYajus,VerseLoss,Site.y,Site.base,Site.nom,Site.r,eti,Affix.mark,Affix.body,
      Affix.context,Vowel.base,sounds,List.head?_eq_some_iff,Manner.iast,
      Grammar.Phonemes.from126,Integration.Nasal.spell,Integration.Nasal.iast,e,ey,Site.front,and_assoc,exists_and_left]
  simp only [grades,q,b,a]
  rw [prefer_iff (exceptions_iff _ _) (fun z => show z ∈ prefer [] ["ī"] ↔ z = "ī"
    from List.mem_singleton)]
  simp [Wins,c,eq_comm (a := "i")]

/-- Both competing realizations of intensive ṛ retain the entire
material before the vowel. The count is intrinsic to the stem. -/
theorem intensive_iff (x : Site) (h : x.affix = .yang) (op : x.closed = false)
    (a : x.last = .r) (w : String) :
    w ∈ grades x ↔
      ((x.arti = true ∨ 2 ≤ x.initial.length) ∧
        w = String.join (sounds x.front ++ ["a","r"])) ∨
      (¬(x.arti = true ∨ 2 ≤ x.initial.length) ∧
        w = String.join (sounds x.front ++ ["r","ī"])) := by
  have sub (z : String) : Substitution x z ↔
      String.join (sounds x.front ++ ["r","ī"]) = z := by
    simp [Substitution,op,GeneralR,LiquidAnswer,FinalI,Site.nom,Site.r,h,
      Affix.context,a,Vowel.base,Site.front,sounds]
  have ex (v : Vowel) (z : String) : ExceptionAt x v z ↔
      (x.arti = true ∨ 2 ≤ x.initial.length) ∧
      String.join (sounds x.front ++ ["a","r"]) = z := by
    have noRoot (u : B177.Sounds) : ¬ RadicalResult x v u := by
      simp [RadicalResult,SleepGrade,Sleeping,SleepAy,ShortUh,ShortGo,
        Site.y,Site.base,a,Vowel.base,h,Affix.context]
    simp [ExceptionAt,noRoot,op,LiquidResult,ShortR,SpecialR,← cluster_iff,clusterRoot,
      LiquidAnswer,Lexical,SpecialIntensive,Desire,Stipulated,HorseAndEvil,SpecialYajus,
      VerseLoss,Site.nom,Site.r,h,Affix.context,a,Vowel.base,Vowel.letter,Site.front,sounds,
      and_assoc,exists_and_left]
  simp [grades_iff,Reading,← staged_iff,Wins,ex,sub,eq_comm (a := w)]

/-! Controls from B177 and B178. All comparisons are on the
unaccented constituent, e.g. smar in sā-smar-ya-te. -/

private def sleep (a : Affix) : Site :=
  {initial := [.p .«ś»],last := .ii,word := .sleep,affix := a}

private def reason (l : Left) : Site :=
  {initial := [],last := .uu,closed := true,word := .reason,left := l,affix := .yak}

example :
    grades (sleep (.other "te" [.p .t,.p .e] .ngit false true)) = ["śe"] ∧
    grades (sleep (.other "ya" [.p .y,.p .a] .kit false true)) = ["śay"] ∧
    grades (reason (.independent "sam")) = ["uh"] ∧
    grades (reason .noPrefix) = ["ūh"] ∧
    grades (eti (.merged "abhi") [.aa,.p .t]) = ["ī"] ∧
    grades (eti (.independent "ud") [.aa,.p .t]) = ["i"] ∧
    grades (eti .noPrefix [.aa,.p .t]) = ["ī"] := by decide

private def simple (f : B126.Form) (v : Vowel) (a : Affix) : Site :=
  {initial := f,last := v,affix := a}

example :
    let residual := Affix.other "y" [.p .y] .other false false
    let k := [B126.Phone.p .k]
    let sm := [B126.Phone.p .s,.p .m]
    grades (simple k .i residual) = ["ki"] ∧
    grades (simple k .r residual) = ["krī"] ∧
    grades (simple k .r .yak) = ["kri"] ∧
    grades (simple k .r .yang) = ["krī"] ∧
    grades (simple sm .r .yang) = ["smar"] ∧
    grades (simple sm .r .yak) = ["smar"] ∧
    grades (simple [.p .gh,.p .r] .aa .yang) = ["ghrī"] ∧
    grades (simple [.p .gh,.p .r] .aa .yak) = ["ghrā"] := by decide

private def kyac (f : B126.Form) (v : Vowel) (r : Register) : Site :=
  {initial := [],inside := f,last := v,affix := .kyac,register := r}

example :
    let deva := kyac [.p .d,.p .e,.p .v] .a
    let kavi := kyac [.p .k,.p .a,.p .v] .i
    grades (deva (.yajus true)) = ["devā"] ∧
    grades (deva (.yajus false)) = ["deva"] ∧
    grades (deva .speech) = ["devī"] ∧
    grades (kavi .verse) = ["kav"] ∧
    grades (kavi .otherVedic) = ["kavī"] ∧
    grades (kyac [.p .p,.p .u,.p .t,.p .r] .a .verse) = ["putrī"] ∧
    grades (kyac [.p .a,.p .«ś»,.p .v] .a .verse) = ["aśvā"] ∧
    grades (kyac [.p .v,.p .«ṛ»,.p .«ṣ»] .a .verse) = ["vṛṣaṇ"] := by decide

/-! ### aṅ and the exposed junction

Focus on the three edits of 7.4.17–19, taking the affix selection
as prior. At this boundary the pronounced affix is short a. Only
one edit exposes an a adjoining it. Keep the result of 6.1.101 and
leave further phonology and any following ending outside the window.
See the Bālamanoramā readings in EchoVowels and the Kāśikā reading
of savarṇadīrgha in Certified.Sandhi. An empty result means that no
member of this three-rule family applies.
-/

def edits (x : Input) :=
  atAng .throwAs asStem (.afterStem "th") x ++
    (atAng .shvi shviStem (.replaceNucleus "a") x ++
     atAng .pat patStem (.afterVowel "p") x)

def close (u : B177.Sounds) : B177.Sounds :=
  if u.getLast? = some "a" ∧
    Sandhi.homogeneous ⟨Sandhi.basic .a,Sandhi.basic .a,true,[Sandhi.aa]⟩
  then u.dropLast ++ ["ā"] else u ++ ["a"]

def ang (x : Input) := (edits x).map close

def AngResult (x : Input) (w : B177.Sounds) :=
  x.suffix = "aṅ" ∧
    ((x.root = .throwAs ∧ x.stem = asStem ∧ w = ["a","s","th","a"]) ∨
     (x.root = .shvi ∧ x.stem = shviStem ∧ w = ["ś","v","ā"]) ∨
     (x.root = .pat ∧ x.stem = patStem ∧ w = ["p","a","p","t","a"]))

-- connects: Panini.Certified.EchoVowels | Panini.Certified.Sandhi | ang_iff | The replacement of i in śvi exposes a to contraction with the suffix while neither augment does.
theorem ang_iff (x : Input) (w : B177.Sounds) : w ∈ ang x ↔ AngResult x w := by
  have h : Sandhi.homogeneous ⟨Sandhi.basic .a,Sandhi.basic .a,true,[Sandhi.aa]⟩ = true :=
    (Sandhi.exactHomogeneous.iff_spec _).mpr
      ⟨rfl,Sandhi.aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩
  simp only [ang,List.mem_map,edits,List.mem_append,outputs exactThuk,outputs exactShvi,
    outputs exactPum,Applies,or_and_right,exists_or,and_assoc,exists_and_left]
  simp [close,h,AngResult,and_or_left,and_assoc,and_left_comm,and_comm,eq_comm (a := w)]

example :
    ang ⟨.throwAs,asStem,"aṅ"⟩ = [["a","s","th","a"]] ∧
    ang ⟨.beAs,asStem,"aṅ"⟩ = [] ∧
    ang ⟨.shvi,shviStem,"caṅ"⟩ = [] ∧
    ang ⟨.shvi,shviStem,"aṅ"⟩ = [["ś","v","ā"]] ∧
    ang ⟨.pat,patStem,"aṅ"⟩ = [["p","a","p","t","a"]] := by decide

/-! ### Dental contact and Vedic citations

Here we project the special changes of simple dhā, the hā pair and
dā before a suffix. The two dāp and daip controls test ghu. The
prefix record distinguishes an attached preverb from a preceding
compound member, stored as `otherWord`. Restrict the citations to
the kta compounds. This excludes the two finite forms and yaṅ-luk.
The entire window is shown prior to assimilation (the dath and dt
readings of 46–47 in Certified.EchoVowels), with any separate
preceding constituent kept intact. As with aṅ, an empty list leaves
other rules open. See also B179 on the two hā readings and the
Kāśikā notes at 7.4.43–47 in Certified.EchoVowels.
-/

inductive Head where
  | place | abandon | depart | give | dap | daip
  deriving DecidableEq

def Head.identity : Head → Labels.Root
  | .place => .«ḍudhāñ»
  | .give => .«ḍudāñ»
  | .dap => .«dāp»
  | .daip => .daip
  | _ => .other

def Head.key : Head → Radical
  | .place => .place
  | .abandon => .abandon
  | .depart => .depart
  | .give => .give
  | _ => .other

def Head.onset : Head → String
  | .place => "dh"
  | .abandon | .depart => "h"
  | _ => "d"

structure Dental where
  head : Head
  left : Boundary := .absent
  right : Right
  usage : Register := .speech

def Dental.site (x : Dental) : TSite :=
  {root := x.head.key,onset := x.head.onset,right := x.right,register := x.usage}

def Dental.whole (x : Dental) : WithLeft :=
  ⟨x.site,Labels.ghu x.head.identity,x.left⟩

def Dental.citation (x : Dental) : Citation :=
  ⟨x.head.key,x.usage,match x.left,x.right with
    | .otherWord p,.kta => .ktaAfter p
    | _,_ => .other⟩

def Dental.frame (x : Dental) (s : String) :=
  let l := match x.left with
    | .absent => ""
    | .otherWord p => p
    | .preverb p c => p ++ c
  l ++ s ++ String.join x.right.sounds

def giving (x : Dental) := prefer (prefixedDa x.whole) (basicDa x.whole)

def Giving (x : Dental) (s : String) :=
  x.head = .give ∧ Takit x.site ∧
    ((Prefix x.whole ∧ s = "dt") ∨ (¬Prefix x.whole ∧ s = "dath"))

theorem da_site (x : Dental) : DaSite x.whole ↔ x.head = .give ∧ Takit x.site := by
  simp only [DaSite,Dental.whole,PronounScope.exactGhu.iff_spec,PronounScope.ghuRoots]
  cases h : x.head <;> simp [Dental.site,h,Head.identity,Head.onset]

theorem giving_iff (x : Dental) (s : String) : s ∈ giving x ↔ Giving x s := by
  rw [giving,prefer_iff (outputs exactDaPrefix _) (outputs exactDa _)]
  by_cases h : Prefix x.whole <;> simp [Wins,da_site,Giving,h,and_assoc]
  exact fun hn hg ht _ => False.elim (hn hg ht)

def treatments (x : Dental) :=
  placeHi x.site ++ (abandon false x.site ++ (abandon true x.site ++ giving x))

def Treatment (x : Dental) (s : String) :=
  (x.head = .place ∧ Takit x.site ∧ s = "hi") ∨
  (x.head = .abandon ∧ x.right = .ktva ∧
    (s = "hi" ∨ (x.usage ≠ .speech ∧ s = "hā"))) ∨ Giving x s

theorem treatments_iff (x : Dental) (s : String) : s ∈ treatments x ↔ Treatment x s := by
  have a : Abandon x.site ↔ x.head = .abandon ∧ x.right = .ktva := by
    cases h : x.head <;> simp [Abandon,Dental.site,h,Head.key,Head.onset]
  have p : (x.site.intensive = false ∧ x.site.root = .place ∧ x.site.onset = "dh" ∧ s = "hi") ↔
      x.head = .place ∧ s = "hi" := by
    cases h : x.head <;> simp [Dental.site,h,Head.key,Head.onset]
  have u : x.site.register = x.usage := rfl
  simp only [treatments,List.mem_append,outputs exactPlace,outputs exactAbandon,
    outputs exactVedicChoice,giving_iff,a,p,u,Treatment]
  by_cases r : x.usage = .speech <;> simp [r,and_assoc,and_left_comm,and_comm]

def dental (x : Dental) :=
  prefer (cited x.citation) ((treatments x).map x.frame)

def CitationHere (x : Dental) (w : String) :=
  x.head = .place ∧ x.usage ≠ .speech ∧ x.right = .kta ∧
    ((x.left = .otherWord "su" ∧ w = "sudhita") ∨
     (x.left = .otherWord "vasu" ∧ w = "vasudhita") ∨
     (x.left = .otherWord "nema" ∧ w = "nemadhita"))

theorem citation_iff (x : Dental) (w : String) : w ∈ cited x.citation ↔ CitationHere x w := by
  have k : x.head.key = .place ↔ x.head = .place := by cases x.head <;> decide
  rw [outputs exactCitations]
  cases e : x.left <;> cases f : x.right <;>
    simp [Cited,CitationHere,Dental.citation,k,e,f]

def DentalResult (x : Dental) (w : String) :=
  CitationHere x w ∨ (¬∃ u, CitationHere x u) ∧ ∃ s, Treatment x s ∧ w = x.frame s

-- connects: Panini.Certified.PronounScope | Panini.Certified.EchoVowels | dental_iff | Establish ghu before choosing the dental substitute and reserve the three dhita compounds for the cited Vedic contexts.
theorem dental_iff (x : Dental) (w : String) : w ∈ dental x ↔ DentalResult x w := by
  have e (z : String) : z ∈ (treatments x).map x.frame ↔
      ∃ s, Treatment x s ∧ z = x.frame s := by simp [treatments_iff,eq_comm]
  exact prefer_iff (citation_iff x) e w

example :
    dental {head := .abandon,right := .ktva} = ["hitvā"] ∧
    dental {head := .abandon,right := .ktva,usage := .verse} = ["hitvā","hātvā"] ∧
    dental {head := .depart,right := .ktva,usage := .verse} = [] ∧
    dental {head := .place,left := .otherWord "su",right := .kta,usage := .verse} =
      ["sudhita"] ∧
    dental {head := .place,left := .otherWord "su",right := .kta} = ["suhita"] ∧
    dental {head := .give,left := .preverb "pr" "a",right := .kta} = ["pradtta"] ∧
    dental {head := .give,left := .otherWord "pra",right := .kta} = ["pradathta"] ∧
    dental {head := .dap,left := .preverb "pr" "a",right := .kta} = [] := by decide

/-! ### A different dental before bh

The two steps must agree on the very same right context. The first
can replace the final p of ap by t only at a suffix boundary. The
second takes the current consonant to its jaś in contact. The result
includes the suffix, before any treatment of the end of that suffix.
See B179 on at + bhis and the Kāśikā reading of 8.4.53 recorded in
Certified.ConsonantChoice. The input does not assert the licensing
of a particular nominal ending or cover the Vedic extensions. -/

def token (sym : Sound) := Integration.Nasal.iast (.listed sym)

def waterSite (s : B177.Sounds) (r : Option (List Sound)) : Water :=
  ⟨s,r.map (List.map token)⟩

theorem water_iff (s u : B177.Sounds) (r : Option (List Sound)) :
    u ∈ changeP (waterSite s r) ↔
      s = ["a","p"] ∧ (∃ t, r = some (.bh :: t)) ∧ u = ["a","t"] := by
  have b (sym : Sound) : token sym = "bh" ↔ sym = .bh := by cases sym <;> decide
  rw [outputs exactWater]
  match r with
  | none | some [] | some (_ :: _) => simp [WaterT,waterSite,b]

def voiced (u : B177.Sounds) (r : List Sound) : List (List Sound) :=
  if u = ["a","t"] ∧ ConsonantChoice.beforeVoiced
    {x := .t,right := r,padaEnd := false,out := .d}
  then [.a :: .d :: r] else []

def water (s : B177.Sounds) (r : Option (List Sound)) : List (List Sound) :=
  (changeP (waterSite s r)).flatMap (fun u => voiced u (r.getD []))

-- connects: Panini.Certified.EchoVowels | Panini.Certified.ConsonantChoice | water_contact | The bh-initial suffix first selects at from ap, then voices the new dental to d before that same suffix.
theorem water_contact (s : B177.Sounds) (r : Option (List Sound)) (w : List Sound) :
    w ∈ water s r ↔
      s = ["a","p"] ∧ ∃ t, r = some (.bh :: t) ∧ w = .a :: .d :: .bh :: t := by
  have v (t : List Sound) : voiced ["a","t"] (.bh :: t) = [.a :: .d :: .bh :: t] := by
    unfold voiced
    apply if_pos
    refine ⟨rfl,(ConsonantChoice.exactBeforeVoiced.iff_spec _).mpr ?_⟩
    exact ⟨⟨.bh,t,rfl,by decide⟩,by change ConsonantChoice.Voice .t .d; unfold ConsonantChoice.Voice; decide⟩
  simp only [water,List.mem_flatMap,water_iff]
  constructor
  · rintro ⟨_,⟨hs,⟨t,rfl⟩,rfl⟩,h⟩
    exact ⟨hs,t,rfl,by simpa [v] using h⟩
  · rintro ⟨hs,t,rfl,rfl⟩
    exact ⟨_,⟨hs,⟨t,rfl⟩,rfl⟩,by simp [v]⟩

example :
    water ["a","p"] (some [.bh,.i,.s]) = [[.a,.d,.bh,.i,.s]] ∧
    water ["a","p"] (some [.b,.i,.s]) = [] ∧
    water ["a","p"] none = [] := by decide

end Panini.Whole.EchoGrade
