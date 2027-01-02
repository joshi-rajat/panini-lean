import Panini.Certified.Tense
import Panini.Certified.KrtQualifications
import Panini.Certified.Absolutives
import Panini.Certified.AgreementEndings
import Panini.Certified.Mood

/-!
# Denotation, temporal source and ending in ordinary speech

We compute marked choices before stem formation, later ending changes,
accent and sandhi. Lexical identities, occurrence links, time alternatives,
agreement and voice eligibility are analyses. For past nominals distinguish
the suffix introduced in III.2 from the role it can express in III.4.
For finite reports distinguish an independently justified liṭ from laṭ
that borrows the perfect series. For a speaker deliberating or making
a request compare the liṅ and loṭ operations on the *same* agreement.

The temporal convention is that of Certified.Tense. See the readings in
Certified.KrtQualifications on the optionality of 3.2.109 and in
Certified.AgreementEndings on the paired alternatives and the position
of initial augments. Compare Derivation.PastNominals and Whole.VidWitness.
The latter excludes purā, which here may supply two additional tenses.

[Kāśikā III.2](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/02/)
[Kāśikā III.4](https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/04/)
-/

namespace Panini.Whole.VoiceTense
open Batch Certified
open Tense (Sign Calendar Past Earlier)
open Absolutives (Denoted Valency)
open B062 (Person Number Pada Sounds)

/-! ## Who or what does the past suffix denote?

Compare unfilled kṛt prescriptions with niṣṭhā. The additional independent
attestations of 3.2.101 are outside the comparison. Read jṝ as jīryati,
suñ as pressing. Take the full action rather than its inception, without
motion, ingestion, or further listed senses among the residual roots.
Companions, with their pre-compound analyses, have already been attached
to this verb. A preverb list is ordered nearest first. -/

structure Nominal where
  root : Tense.Root
  time : Calendar
  valency : Valency
  terms : List Tense.Companion := []
  preverbs : List Tense.Prefix := []
  name : Bool := false

def compound (x : Nominal) (a : Sign) : Tense.Compound :=
  {time := x.time,root := x.root,result := .give a,
    terms := x.terms,preverbs := x.preverbs,name := x.name}

def introduce (x : Nominal) (a : Sign) :=
  let c := compound x a
  Tense.named c || Tense.follows c || Tense.locative c || Tense.source c ||
  Tense.ritual c.toBase || Tense.aged c.toBase || Tense.nistha c.toBase

def Birth (x : Nominal) :=
  x.root = .jan ∧
  ((x.name = true ∧ x.preverbs ≠ []) ∨
    ((∃ rest, x.preverbs = .anu :: rest) ∧ (∃ c ∈ x.terms, c.object = true)) ∨
    (∃ c ∈ x.terms, c.ending = .seventh) ∨
    ∃ c ∈ x.terms, c.genus = false ∧ c.ending = .fifth)

def Inventory (x : Nominal) (a : Sign) :=
  Past x.time ∧
  ((Birth x ∧ a = .da) ∨ ((x.root = .sun ∨ x.root = .yaj) ∧ a = .ngvanip) ∨
    (x.root = .jr ∧ a = .atrn) ∨ a = .kta ∨ a = .ktavatu)

theorem introduce_iff (x : Nominal) (a : Sign) :
    introduce x a = true ↔ Inventory x a := by
  simp only [introduce,Bool.or_eq_true,Tense.exactName.iff_spec,
    Tense.exactAnu.iff_spec,Tense.exactPlace.iff_spec,Tense.exactSource.iff_spec,
    Tense.exactRitualRoots.iff_spec,Tense.exactAged.iff_spec,Tense.exactNistha.iff_spec,
    Tense.NameLaw,Tense.AnuLaw,Tense.PlaceLaw,Tense.SourceLaw,Tense.JanLaw,
    Tense.RitualLaw,Tense.AgingLaw,Tense.NisthaLaw,compound,Tense.Effect.give.injEq]
  by_cases t : Past x.time
  · by_cases r : x.root = .jan
    · by_cases d : a = .da
      · simp [Inventory,Birth,r,t,d,or_assoc]
      · simp [Inventory,Birth,r,t,d]
    · simp [Inventory,Birth,r,t,or_assoc]
  · simp [Inventory,t]

def assignment (x : Nominal) (a : Sign) (d : Denoted) : Absolutives.Assignment :=
  { result := d, valency := x.valency
    root := match x.root with
      | .jan => .jan
      | .jr => .jiryati
      | _ => .other
    affix := match a with
      | .kta => .kta
      | .da => .otherKrt 99
      | .ngvanip => .otherKrt 103
      | .atrn => .otherKrt 104
      | .ktavatu => .otherKrt 102
      | _ => .other 0 }

def denote (x : Nominal) (a : Sign) (d : Denoted) :=
  let q := assignment x a d
  if a = .kta then Absolutives.exclusive q || Absolutives.ktaAgent q ||
    Absolutives.locus q
  else Absolutives.fills q

def KtaMeaning (x : Nominal) (d : Denoted) :=
  (x.valency = .objectIntended ∧ d = .object) ∨
  ((x.valency = .objectUnintended ∨ x.valency = .intransitive) ∧ d = .action) ∨
  ((x.valency = .intransitive ∨ x.root = .jan ∨ x.root = .jr) ∧ d = .agent) ∨
  (x.valency = .intransitive ∧ d = .locus)

theorem kta_iff (x : Nominal) (d : Denoted) :
    denote x .kta d = true ↔ KtaMeaning x d := by
  unfold denote
  dsimp only
  rw [if_pos rfl,Bool.or_eq_true,Bool.or_eq_true,Absolutives.exactExclusive.iff_spec,
    Absolutives.exactKtaAgent.iff_spec,Absolutives.exactLocus.iff_spec]
  simp only [Absolutives.ExclusiveSpec,Absolutives.KtaAgentSpec,Absolutives.LocusSpec,
    Absolutives.Passive,Absolutives.Extended,assignment,KtaMeaning]
  cases r : x.root <;> cases v : x.valency <;>
    simp [or_assoc,or_left_comm,or_comm]

theorem role_iff (x : Nominal) (a : Sign) (d : Denoted) (h : Inventory x a) :
    denote x a d = true ↔ if a = .kta then KtaMeaning x d else d = .agent := by
  rcases h.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|rfl|rfl
  all_goals first
    | exact kta_iff x d
    | simp [denote,Absolutives.exactDefault.iff_spec,
        Absolutives.FillsSpec,Absolutives.Krt,assignment]

def nominals (x : Nominal) (d : Denoted) :=
  [Sign.da,.ngvanip,.atrn,.kta,.ktavatu].filter fun a => introduce x a && denote x a d

-- connects: Panini.Certified.Tense | Panini.Certified.Absolutives | nominals_iff | A past affix inventory passes through the role restrictions of kta while the other agent suffixes remain available.
theorem nominals_iff (x : Nominal) (d : Denoted) (a : Sign) :
    a ∈ nominals x d ↔ Inventory x a ∧
      (if a = .kta then KtaMeaning x d else d = .agent) := by
  rw [nominals,List.mem_filter,Bool.and_eq_true,introduce_iff]
  by_cases h : Inventory x a
  · have mem : a ∈ [Sign.da,.ngvanip,.atrn,.kta,.ktavatu] := by
      rcases h.2 with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|rfl|rfl <;> simp
    rw [and_iff_right mem,role_iff x a d h]
  · simp [h]

/-! ## Purā, sma and the ordinary past

At this stage compare just narrative purā and sma with the plain past
rules. No ha, śaśvat, question, memory, reply, or Vedic extension.
Nonapplication in 122 preserves the independently selected tense, with
perception of this event determining which earlier-day rule applies.
Alternatives outside the entirely non-today domain resume ordinary luṅ
if wholly past. -/

structure Report where
  time : Calendar
  event : Nat
  seen : List Nat := []
  pura : List Nat := []
  sma : List Nat := []

def scene (x : Report) (e : Tense.Effect) : Tense.Scene :=
  { time := x.time, event := x.event, result := e, perceptions := x.seen
    words := x.pura.map (·,.pura) ++ x.sma.map (·,.sma) }

def fallback (x : Report) : List Sign :=
  if Tense.perfect (scene x (.give .lit)) then [.lit]
  else if Tense.imperfect (scene x (.give .lan)).toBase then [.lan]
  else if Tense.aorist (scene x (.give .lun)).toBase then [.lun] else []

def Independent (x : Report) (s : Sign) :=
  (Earlier x.time ∧ x.event ∉ x.seen ∧ s = .lit) ∨
  (Earlier x.time ∧ x.event ∈ x.seen ∧ s = .lan) ∨
  (Past x.time ∧ ¬Earlier x.time ∧ s = .lun)

theorem fallback_iff (x : Report) (s : Sign) :
    s ∈ fallback x ↔ Independent x s := by
  have h : Tense.perfect (scene x (.give .lit)) = true ↔
      x.event ∉ x.seen ∧ Earlier x.time := by
    rw [Tense.exactPerfect.iff_spec]
    simp [Tense.PerfectLaw,Tense.Indirect,scene]
  have i : Tense.imperfect (scene x (.give .lan)).toBase = true ↔ Earlier x.time := by
    rw [Tense.exactEarlier.iff_spec]
    simp [Tense.ImperfectLaw,scene]
  by_cases e : Earlier x.time
  · by_cases p : x.event ∈ x.seen
    · simp [fallback,Independent,h,p,i,e]
    · simp [fallback,Independent,h,p,e]
  · simp [fallback,Independent,h,e,i,List.mem_ite_nil_right,Tense.exactPast.iff_spec,
      Tense.AoristLaw]
    simp [scene]

def hasSma (x : Report) :=
  Tense.smaPresent true (scene x (.give .lat)) ||
    Tense.smaPresent false (scene x (.give .lat))

theorem hasSma_iff (x : Report) :
    hasSma x = true ↔ Earlier x.time ∧ x.event ∈ x.sma := by
  rw [hasSma,Bool.or_eq_true,Tense.exactSmaDirect.iff_spec,Tense.exactSmaIndirect.iff_spec]
  by_cases p : x.event ∈ x.seen <;> simp [Tense.SmaDirect,Tense.SmaIndirect,Tense.Word,
    Tense.Indirect,scene,p,and_comm]

def WithPura (x : Report) := Earlier x.time ∧ x.event ∈ x.pura ∧ x.event ∉ x.sma

theorem old_iff (x : Report) (e : Tense.Effect) :
    Tense.oldNarrative (scene x e) = true ↔ WithPura x ∧
      (e = .give .lun ∨ e = .give .lat ∨ e = .defer) := by
  rw [Tense.exactPura.iff_spec]
  simp [Tense.PuraLaw,Tense.Word,scene,WithPura,and_assoc]

def sources (x : Report) : List Sign :=
  if hasSma x then [.lat]
  else if Tense.oldNarrative (scene x .defer) then
    [Sign.lun,.lat].filter (fun s => Tense.oldNarrative (scene x (.give s))) ++
      fallback x
  else fallback x

def Source (x : Report) (s : Sign) :=
  (Earlier x.time ∧ x.event ∈ x.sma ∧ s = .lat) ∨
  (WithPura x ∧ (s = .lun ∨ s = .lat)) ∨
  (¬(Earlier x.time ∧ x.event ∈ x.sma) ∧ Independent x s)

theorem sources_iff (x : Report) (s : Sign) : s ∈ sources x ↔ Source x s := by
  unfold sources
  split
  · rename_i h
    obtain ⟨t,p⟩ := (hasSma_iff x).mp h
    simp [Source,t,p,WithPura]
  · rename_i h
    have n := mt (hasSma_iff x).mpr h
    have no : ¬(Earlier x.time ∧ x.event ∈ x.sma ∧ s = .lat) :=
      fun k => n ⟨k.1,k.2.1⟩
    split
    · rename_i d
      have w := ((old_iff x _).mp d).1
      rw [List.mem_append,List.mem_filter,old_iff,fallback_iff]
      simp [Source,no,w,n]
    · rename_i d
      have w : ¬WithPura x := fun k => d ((old_iff ..).mpr ⟨k,.inr (.inr rfl)⟩)
      simp [Source,no,w,n,fallback_iff]

/-! ## An inherited ending and a borrowed ending

Take independently licensed parasmaipada agreement. A returned pair
records the lexical base (or āh under the paired substitution) and the
ending *citation*. The first component is not a prediction of the perfect
or aorist stem. Stop before secondary deletions and stem modifications.
The intervening pieces describe what survives at the laṭ site. -/

structure Active where
  base : B061.Base
  person : Person
  number : Number
  between : List String := []

def mode : Sign → AgreementEndings.Mode
  | .lit => .lit
  | .lan => .lang
  | .lat => .lat
  | .lun => .lung
  | _ => .outside

def cell (v : Active) (s : Sign) : AgreementEndings.Cell :=
  ⟨mode s,.para,v.person,v.number⟩

def paired (v : Active) (s : Sign) : AgreementEndings.Present :=
  ⟨v.base,v.between,cell v s⟩

open AgreementEndings in
def endings (v : Active) (s : Sign) :=
  let c := cell v s
  ((if s = .lit then perfect c else assign c).map (v.base.text,·)) ++
  ((present .know (paired v s) ++ present .say (paired v s)).filter
    fun p => p.2 != c.name)

def Borrowed (v : Active) (s : Sign) (r e : String) :=
  s = .lat ∧ v.between = [] ∧
  ((v.base = .vidKnow ∧ r = "vid") ∨
   (v.base = .bru ∧ (cell v s).index < 5 ∧ r = "āh")) ∧
  AgreementEndings.series[(cell v s).index]? = some e

def Ending (v : Active) (s : Sign) (r e : String) :=
  (s = .lit ∧ r = v.base.text ∧ AgreementEndings.series[(cell v s).index]? = some e) ∨
  ((s = .lat ∨ s = .lan ∨ s = .lun) ∧ r = v.base.text ∧
    B018.tingNames.toList[(cell v s).index]? = some e) ∨ Borrowed v s r e

private theorem tested {α β : Type} [DecidableEq β] {id : String}
    {f : α → List β} {P : AgreementEndings.Ask α β → Prop}
    (h : RuleExact id (AgreementEndings.test f) P) (x : α) (y : β) :
    y ∈ f x ↔ P ⟨x,y⟩ := by
  rw [← h.iff_spec,AgreementEndings.test_iff]

open AgreementEndings in
theorem different (v : Active) (s : Sign) (e : String)
    (h : series[(cell v s).index]? = some e) : e ≠ (cell v s).name := by
  intro he
  rw [he] at h
  rcases v with ⟨b,p,n,w⟩
  change series[(Cell.mk .lat .para p n).index]? =
    some (Cell.mk .lat .para p n).name at h
  cases p <;> cases n <;> contradiction

open AgreementEndings in
theorem borrowed_iff (v : Active) (s : Sign) (r e : String) :
    (r,e) ∈ ((present .know (paired v s) ++ present .say (paired v s)).filter
      fun p => p.2 != (cell v s).name) ↔ Borrowed v s r e := by
  have t : (cell v s).mode = .lat ↔ s = .lat := by cases s <;> simp [cell,mode]
  simp only [List.mem_filter,List.mem_append,tested exactVid,tested exactBru,
    presentSpec,paired, t, bne_iff_ne]
  constructor
  · rintro ⟨⟨w,l,_,b,h|⟨hr,he⟩⟩|⟨w,l,_,⟨b,k⟩,h|⟨hr,he⟩⟩,ne⟩
    · exact False.elim (ne (congrArg Prod.snd h))
    · exact ⟨l,w,.inl ⟨b,hr⟩,he⟩
    · exact False.elim (ne (congrArg Prod.snd h))
    · exact ⟨l,w,.inr ⟨b,k,hr⟩,he⟩
  · rintro ⟨l,w,⟨b,hr⟩|⟨b,k,hr⟩,he⟩
    · exact ⟨.inl ⟨w,l,rfl,b,.inr ⟨hr,he⟩⟩,different v s e he⟩
    · exact ⟨.inr ⟨w,l,rfl,⟨b,k⟩,.inr ⟨hr,he⟩⟩,different v s e he⟩

open AgreementEndings in
theorem endings_iff (v : Active) (s : Sign) (r e : String) :
    (r,e) ∈ endings v s ↔ Ending v s r e := by
  unfold endings
  dsimp only
  rw [List.mem_append,borrowed_iff,List.mem_map]
  by_cases l : s = .lit
  · subst s
    simp only [if_true,tested exactPerfectActive,perfectSpec,Ending]
    simp [cell,mode,eq_comm (a := r)]
    exact or_congr (by simp [and_assoc,and_left_comm,and_comm]) Iff.rfl
  · have valid : (cell v s).mode ≠ .outside ↔ s = .lat ∨ s = .lan ∨ s = .lun := by
      cases s <;> simp_all [cell,mode]
    simp [l,tested exactTing,AgreementEndings.assignment,valid,Ending,
      eq_comm (a := r),and_assoc,and_left_comm,and_comm]

def tell (x : Report) (v : Active) :=
  (sources x).flatMap fun s => (endings v s).map (s,·)

-- connects: Panini.Certified.Tense | Panini.Certified.AgreementEndings | tell_iff | The laṭ licensed by purā or sma can borrow a perfect ending while a genuine liṭ depends on the surviving ordinary tense.
theorem tell_iff (x : Report) (v : Active) (s : Sign) (r e : String) :
    (s,r,e) ∈ tell x v ↔ Source x s ∧ Ending v s r e := by
  simp [tell,sources_iff,endings_iff]

/-- The same pair of lexical citation and marked ending on both paths
pins down the narrative configuration for vid in any active slot. -/
theorem ambiguous (x : Report) (p : Person) (n : Number) (e : String) :
    let v : Active := ⟨.vidKnow,p,n,[]⟩
    ((Sign.lat,"vid",e) ∈ tell x v ∧ (Sign.lit,"vid",e) ∈ tell x v) ↔
      Earlier x.time ∧ x.event ∉ x.seen ∧ x.event ∈ x.pura ∧ x.event ∉ x.sma ∧
      AgreementEndings.series[(cell v .lit).index]? = some e := by
  intro v
  have z : (cell v .lat).index = (cell v .lit).index := rfl
  have b : v.base = .vidKnow := rfl
  have t : v.between = [] := rfl
  rw [tell_iff,tell_iff]
  simp [Source,Independent,Ending,Borrowed,z,b,t,B061.Base.text,WithPura]
  by_cases h : Earlier x.time <;> by_cases m : x.event ∈ x.sma <;>
    simp [h,m,and_assoc,and_left_comm,and_comm]
  exact fun _ _ h => .inr h

/-! ## Resolve the ordinary option of 3.2.109

Only outcomes of the three spoken agent constructions are requested.
The ordinary alternative opens the finite time selector for the verb,
without granting a finite perfect by itself. We report the lakāra at
that point. The exceptional route returns its replacement, stem pieces
and iṭ policy before preverb sandhi. As in Derivation.PastNominals use
the nominative and genitive singular comparison of strong v- with weak
u- for kvasu. The internal negative is part of the analyzed derivative,
distinct from an independent negative in a finite paraphrase. -/

inductive CaseForm where
  | nominative | genitive
  deriving DecidableEq

structure Lexeme where
  root : String
  prefixes : List String := []
  negative : Bool := false
  inflection : CaseForm := .nominative

open KrtQualifications (Augment Route)

def lex (x : Report) (l : Lexeme) (o : Route) : KrtQualifications.Perfect :=
  { time := x.time,root := l.root,prefixes := l.prefixes,internalNegation := l.negative
    vowelInitial := l.inflection == .genitive, proposed := o }

def Goes (l : Lexeme) := l.root = "iṇ" ∧ l.negative = false
def DidNotEat (l : Lexeme) := l.root = "aś eat" ∧ l.negative = true ∧ l.prefixes = []
def Recites (l : Lexeme) := l.root = "vac" ∧ l.negative = false ∧ l.prefixes = ["anu"]

def Choice (l : Lexeme) (s : Sign) (pieces : List String) (i : Augment) :=
  (Goes l ∧ s = .kvasu ∧ pieces = l.prefixes ++ ["ī","y"] ∧
      ((l.inflection = .genitive ∧ i = .exclude) ∨
       (l.inflection = .nominative ∧ i = .insert))) ∨
  (DidNotEat l ∧ s = .kvasu ∧ pieces = ["an","āś"] ∧ i = .exclude) ∨
  (Recites l ∧ s = .kanac ∧ pieces = ["anūc"] ∧ i = .regular)

theorem declined_iff (x : Report) (l : Lexeme) :
    KrtQualifications.lexicalPerfect (lex x l .ordinary) = true ↔
    Past x.time ∧ (Goes l ∨ DidNotEat l ∨ Recites l) := by
  rw [KrtQualifications.exactLexicalPerfect.iff_spec]
  simp [KrtQualifications.LexicalPerfect,KrtQualifications.Spoken,
    KrtQualifications.Grants,lex,Goes,DidNotEat,Recites]

theorem replaced_iff (x : Report) (l : Lexeme) (s : Sign) (p : List String) (i : Augment) :
    KrtQualifications.lexicalPerfect (lex x l (.replace .lit s p i)) = true ↔
    Past x.time ∧ Choice l s p i := by
  rw [KrtQualifications.exactLexicalPerfect.iff_spec]
  cases c : l.inflection <;>
    simp [KrtQualifications.LexicalPerfect,KrtQualifications.Spoken,
      KrtQualifications.Grants,lex,Choice,Goes,DidNotEat,Recites,c,and_assoc]

inductive Expression where
  | finite (source : Sign)
  | participle (suffix : Sign) (body : List String) (it : Augment)
  deriving DecidableEq

def trials (l : Lexeme) : List (Sign × List String × Augment) :=
  [(.kvasu,l.prefixes ++ ["ī","y"],.insert),(.kvasu,l.prefixes ++ ["ī","y"],.exclude),
   (.kvasu,["an","āś"],.exclude),(.kanac,["anūc"],.regular)]

def expressions (x : Report) (l : Lexeme) :=
  ((trials l).filter fun ⟨a,p,i⟩ =>
    KrtQualifications.lexicalPerfect (lex x l (.replace .lit a p i))).map
      (fun ⟨a,p,i⟩ => Expression.participle a p i) ++
  (if KrtQualifications.lexicalPerfect (lex x l .ordinary)
    then (sources x).map Expression.finite else [])

def Expresses (x : Report) (l : Lexeme) : Expression → Prop
  | .finite s => (Goes l ∨ DidNotEat l ∨ Recites l) ∧ Source x s
  | .participle s p i => Past x.time ∧ Choice l s p i

theorem source_past {x : Report} {s : Sign} (h : Source x s) : Past x.time := by
  rcases h with ⟨e,_⟩|⟨w,_⟩|⟨_,⟨e,_⟩|⟨e,_⟩|⟨e,_⟩⟩
  · exact e.1
  · exact w.1.1
  · exact e.1
  · exact e.1
  · exact e

-- connects: Panini.Certified.KrtQualifications | Panini.Certified.Tense | expressions_iff | Declining a stipulated spoken replacement reopens only independently appropriate tenses for this past event.
theorem expressions_iff (x : Report) (l : Lexeme) (z : Expression) :
    z ∈ expressions x l ↔ Expresses x l z := by
  cases z with
  | finite s =>
    simp [expressions,Expresses,List.mem_ite_nil_right,declined_iff,sources_iff]
    exact fun h _ => source_past h
  | participle s p i =>
    simp [expressions,Expresses,List.mem_ite_nil_right,replaced_iff]
    constructor
    · rintro ⟨a,b,j,⟨_,t,h⟩,rfl,rfl,rfl⟩
      exact ⟨t,h⟩
    rintro ⟨t,h⟩
    refine ⟨s,p,i,⟨?_,t,h⟩,rfl,rfl,rfl⟩
    rcases h with ⟨_,rfl,rfl,⟨_,rfl⟩|⟨_,rfl⟩⟩|⟨_,rfl,rfl,rfl⟩|⟨_,rfl,rfl,rfl⟩ <;>
      simp [trials]

/-! ## The speaker's own directive

Ordinary speech, uttama, the six uses of 3.3.161–162 before specific
restrictions. The voice and grammatical number refer to the speaker or
the group including the speaker. Compare the ending material through
augment insertion, before any coalescence, s loss in liṅ or stem sandhi.
We record the pit of the imperative, and the special mark and augment
accent of liṅ. AgreementEndings distinguishes the two homonymous iṭ's.
Only the *ending* iṭ in the middle singular is at issue here. -/

section
open AgreementEndings

def speaker (m : AgreementEndings.Mode) (d : Pada) (n : Number) : Cell := ⟨m,d,.uttama,n⟩

def commandBody (d : Pada) (n : Number) (b : Sounds) :=
  let q : Ask Cell Sounds := ⟨speaker .lot d n,b⟩
  editRun .toNi q || editRun .toAi q || sharedRun .analogy q

def imperativeBody : Pada → Number → Sounds
  | .para,.sg => [.n,.i]
  | .para,.du => [.v,.a]
  | .para,.pl => [.m,.a]
  | .atma,.sg => [.ai]
  | .atma,.du => [.v,.a,.h,.ai]
  | .atma,.pl => [.m,.a,.h,.ai]

private theorem tail_eq (b c : Sounds) : b ++ [.s] = c ++ [.s] ↔ b = c := by simp

theorem commandBody_iff (d : Pada) (n : Number) (b : Sounds) :
    commandBody d n b = true ↔ b = imperativeBody d n := by
  unfold commandBody
  dsimp only
  rw [Bool.or_eq_true,Bool.or_eq_true,exactNi.iff_spec,exactAi.iff_spec,exactAnalogy.iff_spec]
  cases d <;> cases n <;>
    simp [editSpec,scope,licensed,sharedSpec,IsLot,speaker,inheritance,
      Cell.slot,B061.basic,B062.raw,B062.ting,imperativeBody]
  · exact False.elim
  · exact tail_eq b [.v,.a]
  · exact tail_eq b [.m,.a]

/-- Project just the augment and marker from the 3.4.92 record.
Supply the separately computed body as the intervening material. -/
def markings (d : Pada) (n : Number) :=
  (markActions .first (speaker .lot d n)).map fun x => (x.augment,x.pit)

theorem markings_iff (d : Pada) (n : Number) (z : Sounds × Bool) :
    z ∈ markings d n ↔ z = ([.aa],true) := by
  simp [markings,tested exactAtPit,markSpec,speaker,IsLot,eq_comm]

def command (d : Pada) (n : Number) :=
  let trials := [B062.lotPara .uttama n,B062.lotAtma .uttama n]
  (trials.filter (commandBody d n)).flatMap fun b =>
    (markings d n).map fun z => (z.1 ++ b,z.2)

theorem command_iff (d : Pada) (n : Number) (z : Sounds × Bool) :
    z ∈ command d n ↔ z = (.aa :: imperativeBody d n,true) := by
  have h : imperativeBody d n ∈ [B062.lotPara .uttama n,B062.lotAtma .uttama n] := by
    cases d <;> cases n <;> decide
  simp only [command,List.mem_flatMap,List.mem_filter,commandBody_iff,List.mem_map,
    markings_iff]
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,rfl,rfl⟩
    rfl
  · rintro rfl
    exact ⟨_,⟨h,rfl⟩,_,rfl,rfl⟩

def optativeBody : Pada → Number → Sounds
  | .para,.sg => [.a,.m]
  | .para,.du => [.v,.a]
  | .para,.pl => [.m,.a]
  | .atma,.sg => [.a]
  | .atma,.du => [.v,.a,.h,.i]
  | .atma,.pl => [.m,.a,.h,.i]

def optativeEdit (d : Pada) (n : Number) (b : Sounds) :=
  let q : Ask Cell Sounds := ⟨speaker .ling d n,b⟩
  innerRun .shortA q || sharedRun .four q || sharedRun .s q ||
    (d == .atma && n != .sg && b == B062.raw d .uttama n)

theorem optativeEdit_iff (d : Pada) (n : Number) (b : Sounds) :
    optativeEdit d n b = true ↔ b = optativeBody d n := by
  unfold optativeEdit
  dsimp only
  rw [Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true,exactShortA.iff_spec,
    exactSecondaryFour.iff_spec,exactSecondaryS.iff_spec]
  cases d <;> cases n <;>
    simp [innerSpec,inside,sharedSpec,speaker,inheritance,B062.raw,B062.ting,optativeBody]
  · exact tail_eq b [.v,.a]
  · exact tail_eq b [.m,.a]

def optative (d : Pada) (n : Number) :=
  let trials := [[B062.Sound.a],B062.secondary d .uttama n]
  (trials.filter (optativeEdit d n)).flatMap fun b =>
    let h : Host := ⟨speaker .ling d n,b⟩
    initial none h ++ initial (some .ng) h

def potential (d : Pada) (n : Number) : Augmented :=
  match d with
  | .para => (.y :: .aa :: .s :: optativeBody d n,true,some .ng)
  | .atma => (.s :: .ii :: .y :: optativeBody d n,false,none)

theorem optative_iff (d : Pada) (n : Number) (z : Augmented) :
    z ∈ optative d n ↔ z = potential d n := by
  have h : optativeBody d n ∈ [[B062.Sound.a],B062.secondary d .uttama n] := by
    cases d <;> cases n <;> decide
  simp only [optative,List.mem_flatMap,List.mem_filter,optativeEdit_iff,List.mem_append,
    tested exactSiyut,tested exactYasut,augSpec,speaker]
  constructor
  · rintro ⟨_,⟨_,rfl⟩,k⟩
    cases d <;> simpa [potential] using k
  · rintro rfl
    refine ⟨_,⟨h,rfl⟩,?_⟩
    cases d <;> simp [potential]

inductive Status where
  | imperative (pit : Bool)
  | optative (high : Bool) (mark : Option B062.Mark)
  deriving DecidableEq

def utter (s : Mood.Sense) (d : Pada) (n : Number) :=
  (if Mood.run .direct Mood.directives (Mood.single .lot)
      {proposed := .lot, sense := s} then
    (command d n).map fun z => (z.1,Status.imperative z.2) else []) ++
  (if Mood.run .direct Mood.directives (Mood.single .ling)
      {proposed := .ling, sense := s} then
    (optative d n).map fun z => (z.1,Status.optative z.2.1 z.2.2) else [])

def Force (s : Mood.Sense) :=
  s = .injunction ∨ s = .bindingInvitation ∨ s = .freeInvitation ∨
    s = .respectfulEmployment ∨ s = .deliberation ∨ s = .request

def Spoken (d : Pada) (n : Number) (w : Sounds) (t : Status) :=
  (w = .aa :: imperativeBody d n ∧ t = .imperative true) ∨
  (w = (potential d n).1 ∧ t = .optative (potential d n).2.1 (potential d n).2.2)

-- connects: Panini.Certified.Mood | Panini.Certified.AgreementEndings | utter_iff | In a directive each of the two licensed moods chooses a distinct body and augment at the same speaker agreement.
theorem utter_iff (s : Mood.Sense) (d : Pada) (n : Number) (w : Sounds) (t : Status) :
    (w,t) ∈ utter s d n ↔ Force s ∧ Spoken d n w t := by
  have a : Mood.run .direct Mood.directives (Mood.single .lot)
      {proposed := .lot, sense := s} = true ↔ Force s := by
    rw [Mood.exactDirectiveLot.iff_spec]
    simp [Mood.DirectiveLot,Mood.Verb,Mood.Directive,Force]
  have b : Mood.run .direct Mood.directives (Mood.single .ling)
      {proposed := .ling, sense := s} = true ↔ Force s := by
    rw [Mood.exactDirectiveLing.iff_spec]
    simp [Mood.DirectiveLing,Mood.Verb,Mood.Directive,Force]
  simp only [utter,List.mem_append,List.mem_ite_nil_right,a,b,List.mem_map,
    command_iff,optative_iff,exists_eq_left,Prod.mk.injEq,← and_or_left]
  simp only [Spoken,eq_comm (a := w),eq_comm (a := t)]

/-- These endings identify their agreement at this intermediate stage,
even if all technical marker information has been discarded. -/
theorem recover (s f : Mood.Sense) (d e : Pada) (n m : Number) (w : Sounds)
    (t u : Status) (i : (w,t) ∈ utter s d n) (j : (w,u) ∈ utter f e m) :
    d = e ∧ n = m ∧ t = u := by
  have hi := ((utter_iff ..).mp i).2
  have hj := ((utter_iff ..).mp j).2
  rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hj with ⟨h,rfl⟩|⟨h,rfl⟩
  · cases n <;> cases d <;> cases m <;> cases e <;>
      first | contradiction | exact ⟨rfl,rfl,rfl⟩
  · cases e <;> simp [potential] at h
  · cases d <;> simp [potential] at h
  · cases n <;> cases d <;> cases m <;> cases e <;>
      first | contradiction | exact ⟨rfl,rfl,rfl⟩

end

/-! ## Controls

The temporal arrangements are constructed. For the nominal and
participial analyses see the contrasts in Derivation.PastNominals
(other_primary and special_pairs). For the brū pair compare Kāśikā
on 3.4.84. None of these tests predicts a complete utterance. -/

private def old : Calendar := ⟨40,30,20,⟨22,some 2⟩,[]⟩
private def mixed : Calendar := {old with more := [⟨37,some 0⟩]}
private def newborn : Nominal :=
  {root := .jan,time := mixed,valency := .objectIntended,preverbs := [.anu],
    terms := [⟨.other 8,.other,true,false⟩]}
private def aged : Nominal := {root := .jr,time := old,valency := .intransitive}
private def offering : Nominal := {root := .yaj,time := old,valency := .objectIntended}

theorem nominalExamples :
    nominals newborn .agent = [.da,.kta,.ktavatu] ∧
    nominals {newborn with preverbs := [.other 1,.anu]} .agent = [.kta,.ktavatu] ∧
    nominals {newborn with terms := [],name := true} .agent = [.da,.kta,.ktavatu] ∧
    nominals {newborn with terms := [],name := true,preverbs := []} .agent =
      [.kta,.ktavatu] ∧
    nominals aged .agent = [.atrn,.kta,.ktavatu] ∧
    nominals offering .agent = [.ngvanip,.ktavatu] ∧
    nominals offering .object = [.kta] ∧
    nominals {offering with time := {old with more := [⟨23,none⟩]}} .agent = [] := by decide

private def narrative : Report := {time := old,event := 1,pura := [1]}
private def speech : Active := ⟨.bru,.madhyama,.du,[]⟩

theorem narrativeExamples :
    sources narrative = [.lun,.lat,.lit] ∧
    sources {narrative with seen := [1],sma := [2]} = [.lun,.lat,.lan] ∧
    sources {narrative with time := mixed} = [.lun] ∧
    tell {narrative with sma := [1]} speech =
      [(.lat,"brū","thas"),(.lat,"āh","athus")] ∧
    (Sign.lat,"brū","athus") ∉ tell narrative speech ∧
    (Sign.lat,"āh","a") ∉ tell narrative {speech with number := .pl} ∧
    (Sign.lat,"āh","athus") ∉ tell narrative {speech with between := ["śap"]} ∧
    (Sign.lat,"vid","athus") ∉ tell narrative {speech with base := .ordinary "vid"} ∧
    (Sign.lat,"vid","athus") ∈ tell narrative {speech with base := .vidKnow} := by decide

private def upa : Lexeme := {root := "iṇ",prefixes := ["upa"]}
private def localPast : Report := {narrative with time := mixed}

theorem lexicalExamples :
    expressions localPast upa =
      [.participle .kvasu ["upa","ī","y"] .insert,.finite .lun] ∧
    expressions localPast {upa with inflection := .genitive} =
      [.participle .kvasu ["upa","ī","y"] .exclude,.finite .lun] ∧
    expressions {narrative with seen := [1]} {root := "aś eat",negative := true} =
      [.participle .kvasu ["an","āś"] .exclude,.finite .lun,.finite .lat,.finite .lan] ∧
    expressions narrative {root := "aś eat"} = [] ∧
    expressions {narrative with sma := [1]} {root := "vac",prefixes := ["anu"]} =
      [.participle .kanac ["anūc"] .regular,.finite .lat] := by decide

theorem speakerExamples :
    utter .deliberation .para .sg =
      [([.aa,.n,.i],.imperative true),([.y,.aa,.s,.a,.m],.optative true (some .ng))] ∧
    utter .request .atma .sg =
      [([.aa,.ai],.imperative true),([.s,.ii,.y,.a],.optative false none)] ∧
    utter .request .atma .du =
      [([.aa,.v,.a,.h,.ai],.imperative true),([.s,.ii,.y,.v,.a,.h,.i],.optative false none)] ∧
    utter .other .para .sg = [] := by decide

end Panini.Whole.VoiceTense
