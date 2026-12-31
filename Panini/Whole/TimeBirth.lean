import Panini.Whole.Arguments
import Panini.Whole.Retention
import Panini.Whole.Nominal
import Panini.Whole.GoingKrt
import Panini.Certified.Relations
import Panini.Certified.ClassMarkers
import Panini.Certified.Coordination
import Panini.Certified.Tense
import Panini.Certified.CaseRetention

/-!
# From a support of a birth to kālejaḥ and varṣejaḥ / varṣajaḥ

The Kāśikā under 6.3.15 cites kālejaḥ. Its Nyāsa explicitly relates
3.2.97, 6.4.143 and 2.2.19. Under 6.3.16 the Kāśikā gives both forms
for each of varṣa, kṣara, śara and vara. We follow these headings even
where a page's internal sūtra number is offset. These specific readings
settle the bahulam of 6.3.14 on the chosen vocabulary.

* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.15.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.16.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.14.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.97.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.143.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.92.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.2.19.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.4.71.htm

PastNominals.location presupposes a combining form. Here we start with
the lexeme and a graph for the event. Even the bare branch must have
had the right locative before the compound was formed. KeptCase uses
bandha and allows a free pair. Here the upapada compound is obligatory,
its head has no inner suP, and a fresh nominative is attached outside.

Scope is a single ordinary short-a singular support of unprefixed jan,
agent denotation, no role promotion, no other competing case, affix,
lexical exception or prefix. The support may be temporal. Scene edges,
times, word identities, directed semantic links, prior expression, finite
tokens and a valid masculine or neuter analysis of the support are given.
Return the masculine nominative singular at pause, without accent. We
exclude the consonant stems of 6.3.15, 3.2.98–101 and general bahulam
inference. Other combinations are outside this construction.
-/
namespace Panini.Whole.TimeBirth

open Batch Certified
open B063 (Case sup)
open Nominal (Affixed)

inductive Noun where
  | kala | varsa | ksara | sara | vara
  deriving DecidableEq, Repr

def Noun.base : Noun → String
  | .kala => "kāl" | .varsa => "varṣ" | .ksara => "kṣar"
  | .sara => "śar" | .vara => "var"

def Noun.key (n : Noun) := n.base ++ "a"

structure Input where
  noun : Noun
  gender : Grammar.Paradigm.Gender
  scene : B015.Scene
  time : Tense.Calendar
  root : Tense.Root := .jan
  event : Nat
  locus : Nat
  links : List (Nat × Nat)
  finite : List Nat := []
  marks : List CaseAssignment.Expression := []

def argument (x : Input) : CaseAssignment.Argument :=
  ⟨⟨x.event,x.locus,.locus⟩,x.marks⟩

def Support (x : Input) :=
  (∃ b, (Relations.Principal x.scene b ∨ b ∈ x.scene.objects) ∧
    (b,x.locus) ∈ x.scene.locations) ∧ x.locus ∈ x.scene.participants

def Directed (x : Input) :=
  (x.locus,x.event) ∈ x.links ∧ x.locus ≠ x.event ∧
    x.locus ∉ x.finite ∧ x.event ∉ x.finite

def Domain (x : Input) :=
  Support x ∧ Directed x ∧ x.root = .jan ∧ Tense.Past x.time ∧
    CaseAssignment.Unexpressed (argument x)

/-- At the one outstanding role the two candidates are locative and
the intrinsic first case. The latter cannot trigger locative ḍa. -/
def row (x : Input) : Case :=
  if Arguments.ordinary (Cases.canonical (argument x) .sg .loc) then .loc else .nom

theorem row_iff (x : Input) :
    row x = .loc ↔ CaseAssignment.Unexpressed (argument x) := by
  simp [row,Arguments.ordinary_exact,Arguments.Prescribed,Cases.reads_iff]
  exact and_iff_left rfl

def request (x : Input) : Nominal.Request := ⟨x.noun.key,x.gender,row x,1⟩

def attached (n : Noun) (g : Grammar.Paradigm.Gender) (c : Case) : Affixed :=
  ⟨n.base,g,c,.sg,sup c .sg⟩

theorem attachment (x : Input) :
    Nominal.produce (request x) =
      some (Nominal.cellIndex (row x) .sg,attached x.noun x.gender (row x)) := by
  have parse (n : Noun) : Integration.Retroflex.base? n.key = some n.base := by
    cases n <;> rfl
  rw [Nominal.selected]
  simp only [request,parse]
  rfl

def tenseQuery (x : Input) (c : Case) : Tense.Compound :=
  {time := x.time, root := x.root, result := .give .da,
   terms := [⟨.other x.locus,if c = .loc then .seventh else .other,false,false⟩]}

theorem granted (x : Input) (c : Case) :
    Tense.locative (tenseQuery x c) = true ↔ c = .loc ∧ x.root = .jan ∧ Tense.Past x.time := by
  simp [Tense.exactPlace.iff_spec,Tense.PlaceLaw,Tense.JanLaw,tenseQuery]

def word (x : Input) (c : Case) : ClassMarkers.Word :=
  ⟨x.locus,x.noun.key,if c = .loc then .seventh else .first⟩

/-- Only a referent actually satisfying the locative prescription can
enter the directed dependency. The edge is still checked separately. -/
def mention (x : Input) (c : Case) : ClassMarkers.Environment :=
  ⟨⟨3,2,97⟩,x.event,[⟨.seventh,if Tense.locative (tenseQuery x c) then [word x c] else []⟩],
    x.links,("upapada",word x c)⟩

def pair (x : Input) := (x.locus,x.event)

def governor (x : Input) (c : Case) : Coordination.Governor :=
  ⟨⟨⟨⟨x.locus,x.noun.key,none⟩,⟨x.event,"jan",none⟩,x.links⟩,x.finite⟩,
    if ClassMarkers.designate (mention x c) then [pair x] else []⟩

def plan (x : Input) := Coordination.Plan.join .tatpurusa [x.locus,x.event]

-- connects: Panini.Certified.Tense | Panini.Certified.ClassMarkers | dependency | The locative of this past birth supplies the referent of the locative term in the governing instruction.
theorem dependency (x : Input) (c : Case) :
    pair x ∈ (governor x c).upapadaOf ↔
      (x.locus,x.event) ∈ x.links ∧ c = .loc ∧ x.root = .jan ∧ Tense.Past x.time := by
  have scope : Obligation.AfterHeading ⟨3,2,97⟩ := (Obligation.inScope_iff _).mp rfl
  simp [governor,ClassMarkers.exactUpapada.iff_spec,ClassMarkers.Designate,mention,
    scope,word,granted]

def fits (x : Input) (a : Affixed) :=
  Relations.locus ⟨x.scene,x.locus,[.adhikarana]⟩ &&
    Coordination.regular ⟨governor x a.cas,plan x⟩

-- connects: Panini.Certified.Relations | Panini.Certified.Coordination | fits_iff | Require an actual bearer of the event at the same token admitted as the nonfinite compound dependent.
theorem fits_iff (x : Input) (a : Affixed) :
    fits x a = true ↔ Support x ∧ Directed x ∧ x.root = .jan ∧
      Tense.Past x.time ∧ a.cas = .loc := by
  have h : Relations.locus ⟨x.scene,x.locus,[.adhikarana]⟩ = true ↔ Support x := by
    simp [Relations.exactSupport.iff_spec,Relations.locusSpec,Relations.Support,
      Relations.Receives,Support]
  rw [fits,Bool.and_eq_true,h,Coordination.exactUpapada.iff_spec]
  refine and_congr_right fun _ => ?_
  change ((Coordination.Compatible (governor x a.cas).context ∧
    pair x ∈ (governor x a.cas).upapadaOf) ∧ plan x = plan x) ↔ _
  rw [dependency]
  constructor
  · rintro ⟨⟨⟨ne,_,l,r⟩,edge,c,v,t⟩,_⟩
    exact ⟨⟨edge,ne,l,r⟩,v,t,c⟩
  · rintro ⟨⟨edge,ne,l,r⟩,v,t,c⟩
    exact ⟨⟨⟨ne,.inl edge,l,r⟩,edge,c,v,t⟩,rfl⟩

def prepare (x : Input) : Option Affixed :=
  (Nominal.produce (request x)).bind fun p =>
    if fits x p.2 then some p.2 else none

def initial (x : Input) := attached x.noun x.gender .loc

-- connects: Panini.Whole.Arguments | Panini.Whole.Attachment | prepare_iff | Recover the original case and affix even in a derivation that will subsequently delete the ending.
theorem prepare_iff (x : Input) (a : Affixed) :
    prepare x = some a ↔ Domain x ∧ a = initial x := by
  rw [prepare,attachment]
  change (if fits x (attached x.noun x.gender (row x)) then
      some (attached x.noun x.gender (row x)) else none) = some a ↔ _
  have f : fits x (attached x.noun x.gender (row x)) = true ↔ Domain x := by
    rw [fits_iff]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_congr_right fun _ => row_iff x
  split
  · rename_i h
    have d := f.mp h
    have c := (row_iff x).mpr d.2.2.2.2
    simp [d,c,initial,eq_comm]
  · rename_i h
    simp [mt f.mpr h]

/-! Only the successful jan + ḍa construction reaches the member junction.
Reuse the same marker analysis as GoingKrt for the suffix alone. -/

def cut : StemElisions.Bha :=
  {GoingKrt.rootSite .da with body := "jan".toList, out := ['j']}

def head := String.mk ((if StemElisions.tiDrop cut then cut.out else cut.body) ++
  cut.following.sounds)

-- connects: Panini.Whole.GoingKrt | Panini.Certified.StemElisions | head_eq | The ḍ marker deletes the final vowel and n of jan, leaving j for the audible a.
theorem head_eq : head = "ja" := by
  have mark : 'q' ∈ cut.following.marks := by
    simp [cut,GoingKrt.rootSite,(GoingKrt.common_residue .da).2.2]
  have d := (StemElisions.exactTiDrop.iff_spec cut).mpr
    ⟨mark,'a',['n'],rfl,by decide,by simp; decide⟩
  rw [head,if_pos d]
  change String.mk (['j'] ++ (GoingKrt.audible .da).toList) = _
  rw [(GoingKrt.common_residue .da).2.1]
  rfl

def derivative : CaseRetention.Member :=
  {key := head,root := some "jan",
   affix := Derivation.Markers.spell (GoingKrt.citation .da),
   suffixSegment := GoingKrt.audible .da}

def query (n : Noun) (a : Affixed) (out : Option String) : CaseRetention.Query :=
  ⟨{left := {key := n.key},right := derivative},a.cas,a.num,out⟩

def fixed (n : Noun) (a : Affixed) :=
  Retention.heading 15 && CaseRetention.run .loc CaseRetention.fixedJa .preserve
    (query n a (some a.suffix))

def flexible (n : Noun) (a : Affixed) :=
  Retention.heading 16 && CaseRetention.run .loc CaseRetention.freeJa .optional
    (query n a (some a.suffix))

def deletion (a : Affixed) :=
  RootChanges.internalLuk ⟨.sup .seventh (Retention.number a.num),.pratipadika,.luk⟩

theorem birth (x : Input) :
    CaseRetention.Birth (query x.noun (initial x) (some (initial x).suffix)) :=
  ⟨rfl,rfl,head_eq,rfl,rfl⟩

theorem kept (x : Input) :
    CaseRetention.Retained (query x.noun (initial x) (some (initial x).suffix)) :=
  ⟨_,rfl,(B063.readSupIff ..).mpr rfl⟩

theorem fixed_iff (x : Input) : fixed x.noun (initial x) = true ↔ x.noun = .kala := by
  simp only [fixed,Bool.and_eq_true,Retention.scope,CaseRetention.exactBirth.iff_spec,
    CaseRetention.FirstJa,birth,kept,true_and,and_true]
  change (2 ≤ 15 ∧ 15 ≤ 24) ∧ (x.noun.key = "prāvṛṣ" ∨ x.noun.key = "śarad" ∨
    x.noun.key = "kāla" ∨ x.noun.key = "div") ↔ _
  cases x.noun <;> decide

theorem flexible_iff (x : Input) :
    flexible x.noun (initial x) = true ↔ x.noun ≠ .kala := by
  simp only [flexible,Bool.and_eq_true,Retention.scope,CaseRetention.exactOtherBirth.iff_spec,
    CaseRetention.SecondJa,CaseRetention.EitherForm,birth,kept,true_or,true_and,and_true]
  change (2 ≤ 16 ∧ 16 ≤ 24) ∧ (x.noun.key = "varṣa" ∨ x.noun.key = "kṣara" ∨
    x.noun.key = "śara" ∨ x.noun.key = "vara") ↔ _
  cases x.noun <;> decide

-- connects: Panini.Certified.RootChanges | Panini.Certified.CaseRetention | priority | The general deletion proposal succeeds at every internal site but survives exactly on the optional list.
theorem priority (x : Input) :
    (deletion (initial x) && !fixed x.noun (initial x)) = flexible x.noun (initial x) := by
  have l : deletion (initial x) = true :=
    (RootChanges.exactInternal.iff_spec _).mpr ⟨.inr rfl,⟨_,_,rfl⟩,rfl⟩
  rw [l,Bool.true_and,Bool.eq_iff_iff,Bool.not_eq_true',← Bool.not_eq_true,fixed_iff,flexible_iff]

/-! Only a surviving ending reaches nominal resolution. The completed
compound stem, including that outcome, becomes a fresh outer request. -/

abbrev Trace := Option String
abbrev Branch := Trace × Nominal.Request

def outer (left : String) : Nominal.Request := ⟨left ++ head,.masc,.nom,1⟩

def retain (a : Affixed) : List Branch :=
  ((Nominal.resolution false).outputs a).map fun t =>
    (some a.suffix,outer (t.base ++ t.text))

def endings (n : Noun) (a : Affixed) : List Branch :=
  (if fixed n a || flexible n a then retain a else []) ++
    (if deletion a && !fixed n a then [(none,outer n.key)] else [])

def stems (x : Input) : List Branch :=
  match prepare x with
  | none => []
  | some a => endings x.noun a

/-- Independent internal and external spelling conventions. -/
def target (n : Noun) (e : Bool) : Nominal.Request :=
  ⟨n.base ++ (if e then "eja" else "aja"),.masc,.nom,1⟩

def spelling (n : Noun) (e : Bool) := n.base ++ (if e then "ejaḥ" else "ajaḥ")

def Stem (x : Input) (t : Trace) (r : Nominal.Request) :=
  Domain x ∧ ((t = some "ṅi" ∧ r = target x.noun true) ∨
    (x.noun ≠ .kala ∧ t = none ∧ r = target x.noun false))

theorem retention_eq (x : Input) :
    retain (initial x) = [(some "ṅi",target x.noun true)] := by
  rw [retain,Nominal.resolve_outputs _ _ rfl]
  change [(some "ṅi",outer (x.noun.base ++ "e"))] = _
  rw [outer,head_eq]
  cases x.noun <;> rfl

theorem bare_eq (n : Noun) : outer n.key = target n false := by
  rw [outer,head_eq]
  cases n <;> rfl

-- connects: Panini.Certified.CaseRetention | Panini.Whole.Nominal | endings_eq | A surviving ṅi is resolved to e before ja. Deletion instead leaves the entire short-a stem.
theorem endings_eq (x : Input) :
    endings x.noun (initial x) =
      [(some "ṅi",target x.noun true)] ++
        (if x.noun ≠ .kala then [(none,target x.noun false)] else []) := by
  have k : (fixed x.noun (initial x) || flexible x.noun (initial x)) = true := by
    rw [Bool.or_eq_true,fixed_iff,flexible_iff]
    exact Decidable.em _
  simp only [endings,k,priority,flexible_iff,retention_eq,bare_eq,if_true]

theorem valid_stems {x : Input} (h : Domain x) :
    stems x = [(some "ṅi",target x.noun true)] ++
      (if x.noun ≠ .kala then [(none,target x.noun false)] else []) := by
  rw [stems,(prepare_iff x _).mpr ⟨h,rfl⟩]
  exact endings_eq x

theorem invalid_stems {x : Input} (h : ¬Domain x) : stems x = [] := by
  unfold stems
  cases e : prepare x with
  | none => rfl
  | some a => exact (h ((prepare_iff ..).mp e).1).elim

-- connects: Panini.Certified.Coordination | Panini.Certified.CaseRetention | stem_iff | Both inner histories require the same independently established past birth and directed nonfinite pair.
theorem stem_iff (x : Input) (t : Trace) (r : Nominal.Request) :
    (t,r) ∈ stems x ↔ Stem x t r := by
  by_cases h : Domain x
  · rw [valid_stems h]
    by_cases k : x.noun = .kala <;> simp [Stem,h,k]
  · simp [invalid_stems h,Stem,h]

def inner : Pass Input Trace Nominal.Request where
  accepts := Domain
  allows := Stem
  run := stems
  checked := stem_iff
  progress x := by
    constructor
    · intro d
      exact ⟨some "ṅi",_,d,.inl ⟨rfl,rfl⟩⟩
    · rintro ⟨_,_,d,_⟩
      exact d

theorem nominative (n : Noun) (e : Bool) :
    (Nominal.grammar false).outputs (target n e) = [spelling n e] := by
  rw [Nominal.agreement]
  cases n <;> cases e <;> rfl

theorem usable (n : Noun) (e : Bool) :
    (Nominal.grammar false).accepts (target n e) := by
  apply ((Nominal.grammar false).productive _).mpr
  intro h
  have w := nominative n e
  simp [Pass.outputs,h] at w

theorem feeds : inner.Feeds (Nominal.grammar false) := by
  rintro x t r ⟨_,⟨_,rfl⟩|⟨_,_,rfl⟩⟩ <;> exact usable _ _

def grammar := inner.chain (Nominal.grammar false) feeds

theorem continues {x : Input} {t : Trace} {r : Nominal.Request} (h : (t,r) ∈ stems x) :
    ∃ u w, ((t,r,u),w) ∈ grammar.run x :=
  inner.continues _ feeds h

theorem trace_iff (x : Input) (t : Trace) (r : Nominal.Request) (u : Nominal.History)
    (w : String) :
    ((t,r,u),w) ∈ grammar.run x ↔ Stem x t r ∧ Nominal.Licenses r u w := by
  rw [grammar,Pass.checked]
  rfl

-- connects: Panini.Whole.Pass | Panini.Whole.Nominal | trace_word | The visible vowel at the first junction identifies the earlier suP decision even after the new outer inflection.
theorem trace_word (x : Input) (t : Trace) (w : String) :
    (∃ r u, ((t,r,u),w) ∈ grammar.run x) ↔ Domain x ∧
      ((t = some "ṅi" ∧ w = spelling x.noun true) ∨
       (x.noun ≠ .kala ∧ t = none ∧ w = spelling x.noun false)) := by
  have last (e : Bool) :
      (∃ u, Nominal.Licenses (target x.noun e) u w) ↔ w = spelling x.noun e := by
    rw [← Nominal.words false,nominative,List.mem_singleton]
  constructor
  · rintro ⟨r,u,m⟩
    obtain ⟨⟨d,h⟩,ok⟩ := (trace_iff ..).mp m
    refine ⟨d,?_⟩
    rcases h with ⟨i,rfl⟩ | ⟨k,i,rfl⟩
    · exact .inl ⟨i,(last true).mp ⟨u,ok⟩⟩
    · exact .inr ⟨k,i,(last false).mp ⟨u,ok⟩⟩
  · rintro ⟨d,⟨i,e⟩ | ⟨k,i,e⟩⟩
    · obtain ⟨u,h⟩ := (last true).mpr e
      exact ⟨_,u,(trace_iff ..).mpr ⟨⟨d,.inl ⟨i,rfl⟩⟩,h⟩⟩
    · obtain ⟨u,h⟩ := (last false).mpr e
      exact ⟨_,u,(trace_iff ..).mpr ⟨⟨d,.inr ⟨k,i,rfl⟩⟩,h⟩⟩

theorem outputs (x : Input) (h : Domain x) :
    grammar.outputs x = [spelling x.noun true] ++
      (if x.noun ≠ .kala then [spelling x.noun false] else []) := by
  rw [grammar,Pass.outputs_chain]
  change ((stems x).map Prod.snd).flatMap _ = _
  rw [valid_stems h]
  by_cases k : x.noun = .kala <;> simp [k,nominative]

theorem rejected (x : Input) (h : ¬Domain x) : grammar.outputs x = [] := by
  rw [grammar,Pass.outputs_chain]
  change ((stems x).map Prod.snd).flatMap _ = _
  rw [invalid_stems h]
  rfl

def Reading (x : Input) (w : String) :=
  Domain x ∧ (w = x.noun.base ++ "ejaḥ" ∨
    (x.noun ≠ .kala ∧ w = x.noun.base ++ "ajaḥ"))

-- connects: Panini.Certified.Tense | Panini.Certified.CaseRetention | complete | Recover past time and locative support even from the bare outcome, with the optionality reflected in complete words at pause.
theorem complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Reading x w := by
  by_cases d : Domain x
  · rw [outputs x d]
    by_cases k : x.noun = .kala <;> simp [Reading,d,k,spelling]
  · simp [rejected x d,Reading,d]

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  constructor
  · intro d
    exact ⟨_,(complete ..).mpr ⟨d,.inl rfl⟩⟩
  · rintro ⟨w,h⟩
    exact ((complete ..).mp h).1

/-- The two surface continuations cannot merge, even after visarga. -/
theorem bare_iff (x : Input) :
    x.noun.base ++ "ajaḥ" ∈ grammar.outputs x ↔ Domain x ∧ x.noun ≠ .kala := by
  have ne : x.noun.base ++ "ajaḥ" ≠ x.noun.base ++ "ejaḥ" := by
    cases x.noun <;> decide
  simp [complete,Reading,ne]

/-- The finite scans of time alternatives, expressions and links feed
one attachment and two local choices. Each has a single outer form. -/
theorem bounded (x : Input) :
    (grammar.run x).length ≤ 2 ∧ (grammar.outputs x).Nodup := by
  have l : (grammar.run x).length = (grammar.outputs x).length := by
    simp [Pass.outputs]
  rw [l]
  by_cases h : Domain x
  · rw [outputs x h]
    cases x.noun <;> decide
  · simp [rejected x h]

def rain : Input :=
  {noun := .varsa, gender := .neuter,
   scene := {participants := [1,2], controls := [(1,2)], locations := [(1,2)]},
   time := ⟨20,10,5,⟨13,some 2⟩,[]⟩,event := 7,locus := 2,links := [(2,7)]}

def timeWord := {rain with noun := .kala,gender := .masc}

theorem examples :
    grammar.outputs timeWord = ["kālejaḥ"] ∧
    grammar.outputs rain = ["varṣejaḥ","varṣajaḥ"] ∧
    grammar.outputs {rain with noun := .ksara} = ["kṣarejaḥ","kṣarajaḥ"] ∧
    grammar.outputs {rain with noun := .sara,gender := .masc} = ["śarejaḥ","śarajaḥ"] ∧
    grammar.outputs {rain with noun := .vara,gender := .masc} = ["varejaḥ","varajaḥ"] := by
  decide +kernel

theorem controls :
    "kālajaḥ" ∉ grammar.outputs timeWord ∧
    grammar.outputs {rain with links := [(7,2)]} = [] ∧
    grammar.outputs {rain with finite := [7]} = [] ∧
    grammar.outputs {rain with time := {rain.time with more := [⟨18,some 2⟩]}} = [] ∧
    grammar.outputs {rain with root := .yudh} = [] ∧
    grammar.outputs {rain with scene := {rain.scene with locations := []}} = [] ∧
    grammar.outputs {rain with marks := [⟨⟨7,2,.locus⟩,some .krt⟩]} = [] ∧
    grammar.outputs {rain with marks := [⟨⟨8,2,.locus⟩,some .krt⟩]} =
      ["varṣejaḥ","varṣajaḥ"] := by
  decide +kernel

end Panini.Whole.TimeBirth
