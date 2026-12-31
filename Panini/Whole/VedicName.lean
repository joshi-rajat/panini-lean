import Panini.Whole.Pass
import Panini.Certified.Fitness
import Panini.Certified.Possession
import Panini.Certified.PrefixMeanings

/-!
# Vedic names from a shared scene, 4.4.128–130 and 137–140

The analyst identifies the Vedic lexeme, designation, case and referents.
Edges relate the source to the result (e.g. material to product or offering
to one entitled). The readings compete on the **same** evidence. For
possession use the actual 5.2.94 grant, replacing matup by the Vedic
specializations. Keep yat once when madhu also grants ña. For the
predominance reading use the actual 5.4.21 mayaṭ relation. This checks
the meaning, without appending mayaṭ to the special stem.

Kāśikā on the Vedic scope, distribution of yat, ña and kha, and examples
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.110.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.128.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.129.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.130.htm
Kāśikā and Nyāsa on ya in the deserving construction, its extension,
the three case frames, restoration of yat and the additional group reading
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.137.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.138.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.139.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.4.140.htm
The two underlying relations
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.2.94.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.4.21.htm

Only madhu (month/body), ojas (body/day), soma and vasu in the indicated
readings. The edges already express the contextual senses. Excluded are
other bases or compounds, the supplements including luk, other paradigms
and homonyms, accent, gender and case endings. IAST stems follow B094.
The overlap theorem concerns compatible analyses, without asserting a
verse attesting both. No claims on 113–127, 131–136 or 141–144.
-/
namespace Panini.Whole.VedicName

open Batch Certified
open B092 (Case)
open B094 (Affix Referent)
open Fitness (Material Base Vedic)

inductive Edge where
  | present | deserves | origin | transformed | component | grouped
  deriving DecidableEq

structure Scene where
  base : Base
  item : Nat
  target : Nat
  edges : List (Nat × Edge × Nat)
  category : Referent := .other
  bearer : Case := .loc
  aspect : Possession.Aspect := .constant
  abundance : List PrefixMeanings.Fact := []

def Related (x : Scene) (e : Edge) := (x.item,e,x.target) ∈ x.edges
def related (x : Scene) (e : Edge) := x.edges.contains (x.item,e,x.target)

theorem related_iff (x : Scene) (e : Edge) : related x e ↔ Related x e := by
  simp [related,Related]

def role : Case → B106.Vibhakti
  | .nom => .nom
  | .gen => .gen
  | .acc => .acc
  | .loc => .loc
  | .ins => .instr
  | _ => .other

def support (x : Scene) : Possession.Support :=
  ⟨role x.base.role,role x.bearer,x.edges.count (x.item,.present,x.target),x.aspect⟩

def matup (x : Scene) := Possession.test Possession.ordinary ⟨support x,.matup⟩

def Standing (x : Scene) :=
  x.base.role = .nom ∧ (x.bearer = .gen ∨ x.bearer = .loc) ∧
  Related x .present ∧ x.aspect ≠ .incidental

theorem standing (x : Scene) : matup x ↔ Standing x := by
  have src : role x.base.role = .nom ↔ x.base.role = .nom := by
    cases x.base.role <;> decide
  have dst : (role x.bearer = .gen ∨ role x.bearer = .loc) ↔
      x.bearer = .gen ∨ x.bearer = .loc := by cases x.bearer <;> decide
  have count (n : Nat) : (∃ k, n = k+1) ↔ 0 < n := by cases n <;> simp
  rw [matup,Possession.exactMatup.iff_spec]
  cases a : x.aspect <;> simp [Possession.Appropriate,support,src,dst,
    count,List.count_pos_iff,Standing,Related,a]

def bearerInput (x : Scene) : Fitness.Possession :=
  {base := x.base,present := related x .present,bearer := x.bearer,category := x.category}

def namedBearer (x : Scene) : List Affix :=
  let p := bearerInput x
  Fitness.give (matup x)
    (Fitness.give (x.base.word == "madhu" || (x.base.word == "ojas" && x.category == .body))
      (Fitness.possess Fitness.bodyMonth [.yat] p) ++
     (Fitness.honey p).filter (· == .nya) ++ Fitness.day p)

def Calendar (x : Scene) := x.category = .month ∨ x.category = .body

def Bearer (x : Scene) (a : Affix) :=
  Standing x ∧ Vedic .nom x.base ∧
  ((x.base.word = "madhu" ∧ Calendar x ∧ (a = .yat ∨ a = .nya)) ∨
   (x.base.word = "ojas" ∧ ((x.category = .body ∧ a = .yat) ∨
     (x.category = .day ∧ (a = .yat ∨ a = .kha)))))

-- connects: Panini.Certified.Possession | Panini.Certified.Fitness | bearer_iff | Count matching present instances for the actual bearer, then specialize a surviving matup relation to the Vedic affixes.
theorem bearer_iff (x : Scene) (a : Affix) : a ∈ namedBearer x ↔ Bearer x a := by
  let p := bearerInput x
  have basic := (Fitness.run_iff (Fitness.possess Fitness.bodyMonth [.yat]) ⟨p,a⟩).symm.trans
    (Fitness.exactBearer.iff_spec _)
  have extra := (Fitness.run_iff Fitness.honey ⟨p,a⟩).symm.trans
    (Fitness.exactHoney.iff_spec _)
  have day := (Fitness.run_iff Fitness.day ⟨p,a⟩).symm.trans (Fitness.exactDay.iff_spec _)
  simp only [namedBearer,Fitness.give_iff,standing,List.mem_append,List.mem_filter,
    Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  rw [basic,extra,day,Bearer]
  refine and_congr_right fun h => ?_
  have link : Fitness.Possessive p ↔ Vedic .nom x.base := by
    simp [Fitness.Possessive,p,bearerInput,related_iff,h.2.2.1,h.2.1]
  simp only [Fitness.monthSpec,Fitness.honeySpec,Fitness.daySpec,link]
  constructor
  · rintro ((⟨hm | ⟨ho,hb⟩,hv,hc,ha⟩ | ⟨⟨hv,hc,hm,_⟩,ha⟩) | ⟨hv,hd,ho,ha⟩)
    · exact ⟨hv,.inl ⟨hm,hc,.inl ha⟩⟩
    · exact ⟨hv,.inr ⟨ho,.inl ⟨hb,ha⟩⟩⟩
    · exact ⟨hv,.inl ⟨hm,hc,.inr ha⟩⟩
    · exact ⟨hv,.inr ⟨ho,.inr ⟨hd,ha⟩⟩⟩
  · rintro ⟨hv,⟨hm,hc,ha | ha⟩ | ⟨ho,⟨hb,ha⟩ | ⟨hd,ha⟩⟩⟩
    · exact .inl (.inl ⟨.inl hm,hv,hc,ha⟩)
    · exact .inl (.inr ⟨⟨hv,hc,hm,.inl ha⟩,ha⟩)
    · exact .inl (.inl ⟨.inr ⟨ho,hb⟩,hv,.inr hb,ha⟩)
    · exact .inr ⟨hv,hd,ho,ha⟩

def abundanceInput (x : Scene) : PrefixMeanings.Context :=
  ⟨{word := .other,sense := .other,output := .append .mayat,
      sourceId := x.item,resultId := x.target},
   if x.base.role == .nom then .nominative else .other,x.abundance⟩

def Plenty (x : Scene) :=
  x.base.role = .nom ∧
    ((x.target = x.item ∧ .abundant x.item ∈ x.abundance) ∨
      .abundantIn x.item x.target ∈ x.abundance)

def evidence (x : Scene) : Material → Bool
  | .comingFrom => related x .origin
  | .modification => related x .transformed
  | .part => related x .component
  | .predominant => PrefixMeanings.plenty (abundanceInput x)
  | .group => related x .grouped
  | .other => false

def Evidence (x : Scene) : Material → Prop
  | .comingFrom => Related x .origin
  | .modification => Related x .transformed
  | .part => Related x .component
  | .predominant => Plenty x
  | .group => Related x .grouped
  | .other => False

theorem evidence_iff (x : Scene) (m : Material) : evidence x m ↔ Evidence x m := by
  cases m <;> simp [evidence,Evidence,related_iff,PrefixMeanings.exactPlenty.iff_spec,
    PrefixMeanings.plentySpec,abundanceInput,PrefixMeanings.self,Plenty]

def substance (x : Scene) (m : Material) : List Affix :=
  let arg := (x.base,m)
  Fitness.give (evidence x m)
    (Fitness.matter "soma" .ya arg ++ Fitness.matter "madhu" .yat arg ++ Fitness.vasu arg)

def Substance (x : Scene) (m : Material) (a : Affix) :=
  Evidence x m ∧
  (((x.base.word = "soma" ∧ Fitness.Maya (x.base,m) ∧ a = .ya) ∨
    (x.base.word = "madhu" ∧ Fitness.Maya (x.base,m) ∧ a = .yat)) ∨
    (x.base.word = "vasu" ∧
       (Fitness.Maya (x.base,m) ∨ (m = .group ∧ Vedic .gen x.base)) ∧ a = .yat))

-- connects: Panini.Certified.PrefixMeanings | Panini.Certified.Fitness | substance_iff | Bind abundance to the same source and result as the Vedic material construction, keeping the extra collection reading on vasu.
theorem substance_iff (x : Scene) (m : Material) (a : Affix) :
    a ∈ substance x m ↔ Substance x m a := by
  unfold substance
  rw [Fitness.give_iff,evidence_iff,List.mem_append,List.mem_append,
    ← Fitness.run_iff (Fitness.matter "soma" .ya) ⟨(x.base,m),a⟩,
    ← Fitness.run_iff (Fitness.matter "madhu" .yat) ⟨(x.base,m),a⟩,
    ← Fitness.run_iff Fitness.vasu ⟨(x.base,m),a⟩,
    Fitness.exactSomaMatter.iff_spec,Fitness.exactHoneyMatter.iff_spec,Fitness.exactVasu.iff_spec]
  rfl

inductive Reading where
  | possession | entitled | material (kind : Material)
  deriving DecidableEq

def choices (x : Scene) : Reading → List Affix
  | .possession => namedBearer x
  | .entitled => Fitness.give (related x .deserves) (Fitness.worthy ⟨x.base,.deserves,.one⟩)
  | .material m => substance x m

def Granted (x : Scene) : Reading → Affix → Prop
  | .possession, a => Bearer x a
  | .entitled, a => Related x .deserves ∧ Vedic .acc x.base ∧ x.base.word = "soma" ∧ a = .ya
  | .material m, a => Substance x m a

theorem choices_iff (x : Scene) (r : Reading) (a : Affix) : a ∈ choices x r ↔ Granted x r a := by
  cases r with
  | possession => exact bearer_iff x a
  | material m => exact substance_iff x m a
  | entitled =>
    rw [choices,Fitness.give_iff,related_iff,
      ← Fitness.run_iff Fitness.worthy ⟨⟨x.base,.deserves,.one⟩,a⟩,Fitness.exactSoma.iff_spec]
    simp [Granted,Fitness.worthySpec]

def readings : List Reading :=
  [.possession,.entitled,.material .comingFrom,.material .modification,
   .material .part,.material .predominant,.material .group,.material .other]

theorem exhaustive (r : Reading) : r ∈ readings := by
  cases r with
  | material m => cases m <;> decide
  | _ => decide

abbrev Selection := String × Affix

def proposals : Pass Scene Reading Selection where
  accepts x := ∃ r a, Granted x r a
  allows x r p := p.1 = x.base.word ∧ Granted x r p.2
  run x := readings.flatMap fun r => (choices x r).map fun a => (r,x.base.word,a)
  checked := by
    rintro x r ⟨w,a⟩
    simp only [List.mem_flatMap,List.mem_map,choices_iff,exhaustive,true_and,Prod.mk.injEq]
    constructor
    · rintro ⟨_,_,h,rfl,hx,rfl⟩
      exact ⟨hx.symm,h⟩
    · rintro ⟨rfl,h⟩
      exact ⟨r,a,h,rfl,rfl,rfl⟩
  progress := by
    intro x
    constructor
    · rintro ⟨r,a,h⟩
      exact ⟨r,(x.base.word,a),rfl,h⟩
    · rintro ⟨r,p,_,h⟩
      exact ⟨r,p.2,h⟩

/-- The renderer has a wider signature than the licensed inventory.
Restrict its input and compare with independent normalized stems. -/
def Fits (p : Selection) :=
  (p.1 = "madhu" ∧ (p.2 = .yat ∨ p.2 = .nya)) ∨
  (p.1 = "ojas" ∧ (p.2 = .yat ∨ p.2 = .kha)) ∨
  (p.1 = "soma" ∧ p.2 = .ya) ∨
  (p.1 = "vasu" ∧ p.2 = .yat)

inductive Spells : Selection → String → Prop where
  | honey : Spells ("madhu",.yat) "madhavya"
  | spring : Spells ("madhu",.nya) "mādhava"
  | strong : Spells ("ojas",.yat) "ojasya"
  | day : Spells ("ojas",.kha) "ojasīna"
  | soma : Spells ("soma",.ya) "somya"
  | group : Spells ("vasu",.yat) "vasavya"

def render (p : Selection) := B094.render p.1 p.2

theorem spelling (p : Selection) (s : String) :
    Spells p s ↔ Fits p ∧ s = render p := by
  constructor
  · intro h
    cases h <;> constructor <;> first | decide | simp [Fits]
  · rcases p with ⟨w,a⟩
    simp only [Fits]
    rintro ⟨⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,rfl⟩
    · exact .honey
    · exact .spring
    · exact .strong
    · exact .day
    · exact .soma
    · exact .group

def printable (p : Selection) :=
  (p.1 == "madhu" && [Affix.yat,.nya].contains p.2) ||
  (p.1 == "ojas" && [Affix.yat,.kha].contains p.2) ||
  (p.1 == "soma" && p.2 == .ya) ||
  (p.1 == "vasu" && p.2 == .yat)

def stems : Pass Selection Unit String where
  accepts := Fits
  allows p _ s := Spells p s
  run p := Fitness.give (printable p) [((),render p)]
  checked := by
    rintro p ⟨⟩ s
    simp [Fitness.give_iff,printable,spelling,Fits,or_assoc]
  progress := by
    intro p
    exact ⟨fun h => ⟨(),render p,(spelling _ _).mpr ⟨h,rfl⟩⟩,
      fun ⟨_,_,h⟩ => ((spelling _ _).mp h).1⟩

theorem feeds : proposals.Feeds stems := by
  rintro x r ⟨w,a⟩ ⟨hw,h⟩
  change w = x.base.word at hw
  subst w
  change Fits (x.base.word,a)
  cases r with
  | possession =>
    rcases h with ⟨_,_,⟨hm,_,ha⟩ | ⟨ho,⟨_,ha⟩ | ⟨_,ha⟩⟩⟩
    · exact .inl ⟨hm,ha⟩
    · exact .inr (.inl ⟨ho,.inl ha⟩)
    · exact .inr (.inl ⟨ho,ha⟩)
  | entitled =>
    exact .inr (.inr (.inl h.2.2))
  | material m =>
    rcases h with ⟨_,(⟨hs,_,ha⟩ | ⟨hm,_,ha⟩) | ⟨hv,_,ha⟩⟩
    · exact .inr (.inr (.inl ⟨hs,ha⟩))
    · exact .inl ⟨hm,.inl ha⟩
    · exact .inr (.inr (.inr ⟨hv,ha⟩))

/-- Two passes. Eight candidate readings including the rejection control.
All fact searches traverse finite lists and the spelling stage runs once
per surviving choice. No depth or evidence cut-off. -/
def grammar := proposals.chain stems feeds

-- connects: Panini.Certified.Fitness | Panini.Batch.B094 | complete | Every reading feeds its own lexical base and technical suffix through to the exact pre-inflectional stem, in both directions.
theorem complete (x : Scene) (r : Reading) (p : Selection) (s : String) :
    ((r,p,()),s) ∈ grammar.run x ↔
    (p.1 = x.base.word ∧ Granted x r p.2) ∧ Spells p s := by
  rw [grammar.checked]
  rfl

def recover (x : Scene) (s : String) : List (Reading × Affix) :=
  ((grammar.run x).filter (fun z => z.2 == s)).map fun z => (z.1.1,z.1.2.1.2)

theorem recover_iff (x : Scene) (s : String) (r : Reading) (a : Affix) :
    (r,a) ∈ recover x s ↔ Granted x r a ∧ Spells (x.base.word,a) s := by
  simp only [recover,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨r',⟨w,a'⟩,⟨⟩⟩,s'⟩,⟨h,hs⟩,he⟩
    change (r',a') = (r,a) at he
    cases he
    change s' = s at hs
    subst s'
    obtain ⟨⟨hw,ha⟩,hst⟩ := (complete _ _ _ _).mp h
    change w = x.base.word at hw
    subst w
    exact ⟨ha,hst⟩
  · rintro ⟨h,hst⟩
    exact ⟨((r,(x.base.word,a),()),s),⟨(complete _ _ _ _).mpr ⟨⟨rfl,h⟩,hst⟩,rfl⟩,rfl⟩

/-- Recovering both readings on one spelling forces the exact shared
base, case, sense and affix. The extra ña has no such ambiguity. -/
theorem overlap (x : Scene) (m : Material) (a b : Affix) (s : String) :
    ((.possession,a) ∈ recover x s ∧ (.material m,b) ∈ recover x s) ↔
      Standing x ∧ Vedic .nom x.base ∧ x.base.word = "madhu" ∧ Calendar x ∧
      Plenty x ∧ m = .predominant ∧ a = .yat ∧ b = .yat ∧ s = "madhavya" := by
  rw [recover_iff,recover_iff]
  constructor
  · rintro ⟨⟨⟨st,v,hp⟩,ps⟩,⟨⟨he,hm⟩,ms⟩⟩
    have w : x.base.word = "madhu" := by
      rcases hp with ⟨hw,_⟩ | ⟨hw,_⟩
      · exact hw
      · simp [hw] at hm
    have hb : Fitness.Maya (x.base,m) ∧ b = .yat := by simpa [w] using hm
    have hc : Calendar x ∧ (a = .yat ∨ a = .nya) := by simpa [w] using hp
    have km : m = .predominant := by
      simpa [Fitness.Maya,Fitness.Vedic,Fitness.Named,st.1,v.1,v.2.1] using hb.1
    have hs : s = "madhavya" := by
      have e := ((spelling _ _).mp ms).2
      rw [w,hb.2] at e
      exact e
    have ha : a = .yat := by
      rcases hc.2 with h | h
      · exact h
      · have e := ((spelling _ _).mp ps).2
        rw [w,h,hs] at e
        exact False.elim (by exact (by decide : "madhavya" ≠ render ("madhu",.nya)) e)
    subst m
    exact ⟨st,v,w,hc.1,he,rfl,ha,hb.2,hs⟩
  · rintro ⟨st,v,w,hc,pl,rfl,rfl,rfl,rfl⟩
    have hs : Spells (x.base.word,.yat) "madhavya" := w.symm ▸ Spells.honey
    exact ⟨⟨⟨st,v,.inl ⟨w,hc,.inl rfl⟩⟩,hs⟩,
      ⟨⟨pl,.inl (.inr ⟨w,.inr (.inr ⟨rfl,v⟩),rfl⟩)⟩,hs⟩⟩

def sample : Scene :=
  {base := Fitness.hymn "madhu" .nom,item := 1,target := 2,
   edges := [(1,.present,2)],category := .month,abundance := [.abundantIn 1 2]}

example : grammar.outputs sample = ["madhavya","mādhava","madhavya"] := by decide
example : recover sample "madhavya" =
    [(.possession,.yat),(.material .predominant,.yat)] := by decide
example : recover sample "mādhava" = [(.possession,.nya)] := by decide
example : grammar.outputs {sample with aspect := .incidental} = ["madhavya"] := by decide
example : grammar.outputs {sample with target := 3} = [] := by decide
example : grammar.outputs {sample with base := Fitness.term "madhu" .nom} = [] := by decide
example : grammar.outputs {sample with base := {sample.base with use := .description}} = [] := by decide
example : grammar.outputs {sample with base := Fitness.hymn "ojas" .nom,category := .day} =
    ["ojasya","ojasīna"] := by decide
example : grammar.outputs {sample with base := Fitness.hymn "ojas" .nom,category := .body} =
    ["ojasya"] := by decide
example : recover {sample with
    base := Fitness.hymn "soma" .acc,
    edges := [(1,.deserves,2),(1,.transformed,2)]} "somya" = [(.entitled,.ya)] := by decide
example : recover {sample with
    base := Fitness.hymn "vasu" .gen,
    edges := [(1,.component,2),(1,.grouped,2)]} "vasavya" =
    [(.material .part,.yat),(.material .group,.yat)] := by decide
example : grammar.outputs {sample with
    base := Fitness.hymn "madhu" .gen,
    edges := [(1,.grouped,2)]} = [] := by decide

end Panini.Whole.VedicName
