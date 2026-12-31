import Panini.Whole.Pass
import Panini.Certified.CaseAssignment
import Panini.Certified.AgentNouns
import Panini.Derivation.Markers
import Panini.Certified.WordJoins
import Panini.Certified.StemElisions
import Panini.Certified.WordEndings
import Panini.Certified.Sibilants
import Panini.Certified.Consonants
import Panini.Grammar.Phonemes

/-!
# Gam with a nominal dependent, from paraphrase to compound stem

The case citation belongs to an ordinary finite active paraphrase. Its
event, already assigned role and prior expressions are inputs. In
particular a dative may be a karman of bodily motion. A route already
traversed is distinguished from a road that is itself the destination.
Instrumental karaṇa provides another subanta, never that karman.

The only conventional name admitted here is the suta example of 3.2.47.
For it we test the supplied supi analysis, without claiming that one
particular transparent etymology of the name has been established. The
seven nouns of 48 are tested in descriptive uses only. Thus we do not
settle competition on supposed names with those seven, or treat the
vārttikas, generic agent suffixes, other preverbs or other roots.
We assume the ordinary obligatory two-member upapada compound with sup
loss, the first member a pada, and continuous utterance. The results
are unaccented stems. Neither inflection nor unrestricted orthographic
variants are included. The two nasal readings are separated explicitly.
This joins a different pair of grants from the aṇ formations of KeeperTone,
the kṛ adjuncts of FirstKrt and the secondary derivatives of FieldUse.

Kāśikā and Nyāsa, including the examples and force of the ḍ marker
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/2/2.3.12.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.47.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.48.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.3.67.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.143.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.2.7.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.3.23.htm
* https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/8/8.4.59.htm
-/

namespace Panini.Whole.GoingKrt

open Batch Certified Derivation
open B008 (Phone oral)
open B063 (Case Count)

inductive Noun where
  | suta | anta | atyanta | adhvan | dura | para | sarva | ananta
  deriving DecidableEq

def Noun.key : Noun → String
  | .suta => "suta" | .anta => "anta" | .atyanta => "atyanta" | .adhvan => "adhvan"
  | .dura => "dūra" | .para => "pāra" | .sarva => "sarva" | .ananta => "ananta"

structure Input where
  noun : Noun
  named : Bool := false
  prefixes : List String := []
  meaning : AgentNouns.Meaning := .agent
  event : Nat
  argument : CaseAssignment.Argument
  mode : CaseAssignment.Performance := .bodily
  traversed : List Nat := []
  number : Count := .sg
  row : Case
  citation : String

def clause (x : Input) : CaseAssignment.Clause :=
  {arg := x.argument, verb := ⟨x.event,.motion,x.mode,.finite⟩,traversed := x.traversed}

def caseOK (x : Input) : Bool :=
  let q : CaseAssignment.Query CaseAssignment.Argument :=
    ⟨x.argument,x.number,x.row,x.citation⟩
  x.argument.target.predicate == x.event &&
   (CaseAssignment.assign [.object] .acc q ||
    CaseAssignment.motion ⟨clause x,x.number,x.row,x.citation⟩ ||
    (x.argument.target.role == .instrument &&
      CaseAssignment.assign [.agent,.instrument] .instr q))

def CaseEvidence (x : Input) :=
  x.argument.target.predicate = x.event ∧ CaseAssignment.Unexpressed x.argument ∧
  B063.sup x.row x.number = x.citation ∧
  ((x.argument.target.role = .object ∧
    (x.row = .acc ∨ (x.row = .dat ∧ x.mode = .bodily ∧
      x.argument.target.nominal ∉ x.traversed))) ∨
   (x.argument.target.role = .instrument ∧ x.row = .instr))

theorem case_iff (x : Input) : caseOK x = true ↔ CaseEvidence x := by
  have road : (∀ r ∈ x.traversed, r ≠ x.argument.target.nominal) ↔
      x.argument.target.nominal ∉ x.traversed :=
    ⟨fun h k => h _ k rfl,fun h _ k e => h (e ▸ k)⟩
  have reads (c : Case) : (x.row = c ∧ B063.sup c x.number = x.citation) ↔
      x.row = c ∧ B063.sup x.row x.number = x.citation := by
    by_cases h : x.row = c <;> simp [h]
  simp only [caseOK, Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    CaseAssignment.exactObject.iff_spec,CaseAssignment.exactMotion.iff_spec,
    CaseAssignment.exactMeans.iff_spec,CaseAssignment.objectSpec,CaseAssignment.motionSpec,
    CaseAssignment.meansSpec,CaseAssignment.ObjectIn,CaseAssignment.Reads,
    clause,B063.readSupIff,reads .acc,reads .dat,reads .instr,road,CaseEvidence,or_assoc]
  constructor
  · rintro ⟨f,⟨u,o,r,b⟩|⟨⟨u,o,_⟩,_,m,k,⟨r,b⟩|⟨r,b⟩⟩|⟨i,u,_,r,b⟩⟩
    · exact ⟨f,u,b,.inl ⟨o,.inl r⟩⟩
    · exact ⟨f,u,b,.inl ⟨o,.inl r⟩⟩
    · exact ⟨f,u,b,.inl ⟨o,.inr ⟨r,m,k⟩⟩⟩
    · exact ⟨f,u,b,.inr ⟨i,r⟩⟩
  · rintro ⟨f,u,b,⟨o,r|⟨r,m,k⟩⟩|⟨i,r⟩⟩
    · exact ⟨f,.inl ⟨u,o,r,b⟩⟩
    · exact ⟨f,.inr (.inl ⟨⟨u,o,f⟩,trivial,m,k,.inr ⟨r,b⟩⟩)⟩
    · exact ⟨f,.inr (.inr ⟨i,u,.inr i,r,b⟩)⟩

inductive Affix where | khac | da
  deriving DecidableEq

def citation : Affix → List Phone
  | .khac => [.c (.stop .velar .voicelessAsp),oral .a,.c (.stop .palatal .voiceless)]
  | .da => [.c (.stop .retroflex .voiced),oral .a]

def frame (x : Input) : AgentNouns.Frame :=
  {base := .root "gam",word := x.noun.key,prep := x.prefixes,meaning := x.meaning,
   traits := if x.named then [.name] else [],
   link := if x.row = .instr then .means else .object}

def query (x : Input) (a : Affix) :=
  AgentNouns.attach (frame x) (Markers.spell (citation a))

def grant (x : Input) (a : Affix) :=
  caseOK x && match a with
  | .khac => x.noun == .suta && AgentNouns.goingName (query x a)
  | .da => !x.named && AgentNouns.endpoint (query x a)

def Common (x : Input) := CaseEvidence x ∧ x.meaning = .agent ∧ x.prefixes = []

def Name (x : Input) := x.noun = .suta ∧ x.named = true

def Goal (x : Input) :=
  x.noun ≠ .suta ∧ x.named = false ∧ x.argument.target.role = .object

def Licensed (x : Input) (a : Affix) :=
  Common x ∧ match a with
    | .khac => Name x
    | .da => Goal x

def Domain (x : Input) := Common x ∧ (Name x ∨ Goal x)

private theorem takes (x : Input) (a : Affix) :
    AgentNouns.Takes (query x a) (Markers.spell (citation a)) :=
  ⟨_,rfl,(AgentNouns.formation_iff _ _ _).mpr rfl⟩

private theorem heads (n : Noun) :
    (n.key = "anta" ∨ n.key = "atyanta" ∨ n.key = "adhvan" ∨ n.key = "dūra" ∨
      n.key = "pāra" ∨ n.key = "sarva" ∨ n.key = "ananta") ↔ n ≠ .suta := by
  cases n <;> decide

private theorem object_row {x : Input} (h : CaseEvidence x) :
    x.row ≠ .instr ↔ x.argument.target.role = .object := by
  rcases h.2.2.2 with ⟨r,e|⟨e,_⟩⟩|⟨r,e⟩ <;> simp [r,e]

-- connects: Panini.Certified.CaseAssignment | Panini.Certified.AgentNouns | grant_iff | A licensed dative still feeds karman for ḍa, while a valid instrumental only supplies supi for the name.
theorem grant_iff (x : Input) (a : Affix) : grant x a = true ↔ Licensed x a := by
  unfold grant
  rw [Bool.and_eq_true,case_iff]
  simp only [Licensed,Common,and_assoc]
  refine and_congr_right fun h => ?_
  cases a with
  | khac =>
    have t : AgentNouns.Takes (query x .khac) "khac" := takes x .khac
    rw [Bool.and_eq_true,beq_iff_eq,AgentNouns.exactGoingName.iff_spec]
    cases e : x.named <;> by_cases r : x.row = .instr <;>
      simp [AgentNouns.GoingNameSpec,AgentNouns.Nominal,AgentNouns.Plain,t,Name,
        show (query x .khac).f = frame x from rfl,frame,e,r,and_assoc,and_comm,and_left_comm]
  | da =>
    have t : AgentNouns.Takes (query x .da) "ḍa" := takes x .da
    have role := object_row h
    rw [Bool.and_eq_true,Bool.not_eq_true',AgentNouns.exactEndpoint.iff_spec]
    by_cases r : x.row = .instr <;>
      simp [AgentNouns.EndpointSpec,AgentNouns.Object,AgentNouns.Plain,t,
        show (query x .da).f = frame x from rfl,frame,heads,Goal,← role,r,
        and_assoc,and_comm,and_left_comm]

abbrev Site := Noun × Affix

def proposals (x : Input) :=
  ([Affix.khac,.da].filter (grant x)).map fun a => (a,(x.noun,a))

def selects : Pass Input Affix Site where
  accepts := Domain
  allows x a s := Licensed x a ∧ s = (x.noun,a)
  run := proposals
  checked := by
    intro x a s
    have all : a ∈ [Affix.khac,.da] := by cases a <;> decide
    simp only [proposals,List.mem_map,List.mem_filter,Prod.mk.injEq,grant_iff]
    constructor
    · rintro ⟨_,⟨_,h⟩,rfl,rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨a,⟨all,h⟩,rfl,rfl⟩
  progress := by
    intro x
    constructor
    · rintro ⟨c,n|g⟩
      · exact ⟨.khac,_,⟨c,n⟩,rfl⟩
      · exact ⟨.da,_,⟨c,g⟩,rfl⟩
    · rintro ⟨a,_,⟨c,h⟩,_⟩
      cases a
      · exact ⟨c,.inl h⟩
      · exact ⟨c,.inr h⟩

/-! ## The two post-marker operations inspect the same parsed ending. -/

def log (a : Affix) := Markers.parse (.affix false false) (citation a)
def audible (a : Affix) := Markers.spell (Markers.audible (log a))
def lost (a : Affix) := (Markers.deleted (log a)).map fun p => Markers.spell [p]

theorem common_residue (a : Affix) :
    Markers.source (log a) = citation a ∧ audible a = "a" ∧
    lost a = (if a = .khac then ["kh","c"] else ["ḍ"]) := by
  refine ⟨(Markers.accounting _ _).1,?_⟩
  cases a <;> decide

def rootSite (a : Affix) : StemElisions.Bha :=
  {prior := [],part := .other,body := "gam".toList,bha := false,
   following := {sounds := (audible a).toList,marks := (lost a).map (fun m =>
      if m == "ḍ" then 'q' else if m == "kh" then 'K' else 'c')},
   out := ['g']}

def right (a : Affix) : String :=
  let q := rootSite a
  String.mk ((if StemElisions.tiDrop q then q.out else q.body) ++ q.following.sounds)

-- connects: Panini.Derivation.Markers | Panini.Certified.StemElisions | deletion_iff | The same audible a follows either g or gam according to the deleted onset of the primary suffix.
theorem deletion_iff (a : Affix) : StemElisions.tiDrop (rootSite a) = true ↔ a = .da := by
  rw [StemElisions.exactTiDrop.iff_spec]
  cases a with
  | khac =>
    exact iff_of_false (fun h => (by decide : 'q' ∉ (rootSite .khac).following.marks) h.1) (by decide)
  | da => exact iff_of_true ⟨by decide,'a',['m'],rfl,by decide,by simp; decide⟩ rfl

theorem right_eq (a : Affix) : right a = if a = .da then "ga" else "gama" := by
  simp only [right,deletion_iff]
  cases a <;> rfl

/-- Split the citation before its final phoneme. -/
def front : Noun → List B126.Phone
  | .suta => [.p .s,.p .u,.p .t]
  | .anta => [.p .a,.p .n,.p .t]
  | .atyanta => [.p .a,.p .t,.p .y,.p .a,.p .n,.p .t]
  | .adhvan => [.p .a,.p .dh,.p .v,.p .a]
  | .dura => [.p .d,.uu,.p .r]
  | .para => [.p .p,.aa,.p .r]
  | .sarva => [.p .s,.p .a,.p .r,.p .v]
  | .ananta => [.p .a,.p .n,.p .a,.p .n,.p .t]

def last (n : Noun) : B126.Phone := if n = .adhvan then .p .n else .p .a

def render (ps : List B126.Phone) := Integration.Nasal.spell (ps.map Grammar.Phonemes.from126)

theorem aligned (n : Noun) : render (front n ++ [last n]) = n.key := by cases n <;> rfl

def nominal (n : Noun) : WordEndings.Nominal :=
  {front := front n,last := last n, furtherMember := true,out := front n}

def plain (n : Noun) : String :=
  if WordEndings.dropN (nominal n) then render (nominal n).out
  else render (front n ++ [last n])

theorem plain_eq (n : Noun) : plain n = if n = .adhvan then "adhva" else n.key := by
  have lose : WordEndings.dropN (nominal n) = true ↔ n = .adhvan := by
    rw [WordEndings.exactDropN.iff_spec]
    simp [WordEndings.DropNSpec,WordEndings.FinalN,nominal,last]
  simp only [plain,lose,aligned]
  split
  · next h => subst n; rfl
  · rfl

def junction (n : Noun) (a : Affix) : WordJoins.Khit :=
  let init := (Grammar.Phonemes.slp ((front n).map Grammar.Phonemes.from126)).toList
  {init,last := B165.letter (last n).radical,itLetters := lost a,out := init ++ ['a','m']}

-- connects: Panini.Derivation.Markers | Panini.Certified.WordJoins | insertion_iff | Only the kh marker behind audible a admits mum, and only at the vowel-final sites in this lexicon.
theorem insertion_iff (n : Noun) (a : Affix) :
    WordJoins.mum (junction n a) = true ↔ a = .khac ∧ n ≠ .adhvan := by
  rw [WordJoins.exactMum.iff_spec]
  cases a with
  | da =>
    exact iff_of_false (fun h => (by decide : "kh" ∉ lost .da) h.1.2.1) (by simp)
  | khac =>
    by_cases e : n = .adhvan
    · subst n
      rw [← WordJoins.exactMum.iff_spec]
      decide
    · have v : (junction n .khac).last = 'a' := by simp [junction,last,e]; rfl
      refine iff_of_true ⟨⟨?_,by exact (by decide : "kh" ∈ lost .khac),rfl⟩,
        .inl ⟨'a',.inl ⟨.inl v,rfl⟩,rfl⟩⟩ ⟨rfl,e⟩
      exact ⟨.tatpurusa,rfl⟩

/-! ## Realize the junction. The added m belongs to the first member.
No m at that position in the ḍa route is inferred from an accusative am. -/

inductive Edge where | ordinary | anusvara | velar
  deriving DecidableEq

def contact := Sibilants.propose (Sibilants.lit .m) (Sibilants.lit .g) .anusvara

def nasalSite (v : B200.Segment) : Consonants.NasalSite :=
  ⟨.anusvara,.g,true,true,v⟩

def nasalForms (l r : String) : List (Edge × String) :=
  if l.toList.getLast? == some 'm' && r.toList.head? == some 'g' &&
      Sibilants.finalM contact then
    let before := String.mk l.toList.dropLast
    (if Consonants.wordNasal (nasalSite .anusvara)
      then [(.anusvara,before ++ "ṃ" ++ r)] else []) ++
    (if Consonants.wordNasal (nasalSite (.bare .«ṅ»))
      then [(.velar,before ++ "ṅ" ++ r)] else [])
  else []

-- connects: Panini.Certified.Sibilants | Panini.Certified.Consonants | nasal_forms | Only after final m has become anusvāra do the two g-contact paths give distinct stems.
theorem nasal_forms :
    nasalForms "sutam" "gama" = [(.anusvara,"sutaṃgama"),(.velar,"sutaṅgama")] := by
  have final : Sibilants.finalM contact = true :=
    (Sibilants.exactFinalM.iff_spec _).mpr
      ⟨rfl,rfl,rfl,⟨.g,rfl,by decide⟩,rfl⟩
  have change (v : B200.Segment) (h : v ∈ [.anusvara,.bare .«ṅ»]) :
      Consonants.wordNasal (nasalSite v) = true :=
    (Consonants.exactFinalAnusvara.iff_spec _).mpr
      ⟨rfl,rfl,rfl,.bare .«ṅ»,.inl ⟨by change Sound.g ∈ _; decide,rfl⟩,h⟩
  rw [nasalForms,final,change .anusvara (by decide),change (.bare .«ṅ») (by decide)]
  rfl

def supported (s : Site) : Bool :=
  match s.2 with
  | .khac => s.1 == Noun.suta
  | .da => s.1 != Noun.suta

def realize (s : Site) : List (Edge × String) :=
  let q := junction s.1 s.2
  if supported s then
    if WordJoins.mum q then nasalForms (String.mk q.out) (right s.2)
    else [(.ordinary,plain s.1 ++ right s.2)]
  else []

def base (n : Noun) := if n = .adhvan then "adhva" else n.key

def NamedStem (e : Edge) (w : String) :=
  (e = .anusvara ∧ w = "sutaṃgama") ∨ (e = .velar ∧ w = "sutaṅgama")

def Supported (s : Site) : Prop :=
  match s.2 with
  | .khac => s.1 = Noun.suta
  | .da => s.1 ≠ Noun.suta

def Finished (s : Site) (e : Edge) (w : String) :=
  Supported s ∧ match s.2 with
  | .khac => NamedStem e w
  | .da => e = .ordinary ∧ w = base s.1 ++ "ga"

-- connects: Panini.Certified.WordJoins | Panini.Certified.StemElisions | forms | Mum changes the first member under khac and ṭi loss changes the second under ḍa.
-- connects: Panini.Certified.WordEndings | Panini.Certified.StemElisions | forms | The nominal n of adhvan disappears independently of the am of the ḍit root.
theorem forms (n : Noun) (a : Affix) :
    realize (n,a) =
      match a with
      | .khac => if n = .suta then [(.anusvara,"sutaṃgama"),(.velar,"sutaṅgama")] else []
      | .da => if n ≠ .suta then [(.ordinary,base n ++ "ga")] else [] := by
  cases a with
  | khac =>
    by_cases h : n = .suta
    · subst n
      simp only [realize,supported,beq_iff_eq,if_true,insertion_iff,right_eq]
      exact nasal_forms
    · simp [realize,supported,h]
  | da =>
    simp [realize,supported,insertion_iff,right_eq,plain_eq,base]

def completes : Pass Site Edge String where
  accepts := Supported
  allows := Finished
  run := realize
  checked := by
    rintro ⟨n,a⟩ e w
    rw [forms]
    cases a <;> by_cases h : n = .suta <;>
      simp [Finished,Supported,NamedStem,h]
  progress := by
    rintro ⟨n,a⟩
    refine ⟨fun h => ?_,fun ⟨_,_,h,_⟩ => h⟩
    cases a with
    | khac => exact ⟨.velar,"sutaṅgama",h,.inr ⟨rfl,rfl⟩⟩
    | da => exact ⟨.ordinary,base n ++ "ga",h,rfl,rfl⟩

theorem feeds : selects.Feeds completes := by
  rintro x a s ⟨⟨_,h⟩,rfl⟩
  cases a
  · exact (show Name x from h).1
  · exact (show Goal x from h).1

def grammar := selects.chain completes feeds

theorem continues {x : Input} {a : Affix} {s : Site} (h : (a,s) ∈ proposals x) :
    ∃ e w, ((a,s,e),w) ∈ grammar.run x := selects.continues completes feeds h

/-- The specification is directly in terms of input evidence, lexical
members and output strings. It never invokes the marker parser or rule tests. -/
def Reading (x : Input) (w : String) :=
  Common x ∧
  ((Name x ∧ (w = "sutaṃgama" ∨ w = "sutaṅgama")) ∨
   (Goal x ∧ w = base x.noun ++ "ga"))

theorem path_iff (x : Input) (a : Affix) (s : Site) (e : Edge) (w : String) :
    ((a,s,e),w) ∈ grammar.run x ↔
    Licensed x a ∧ s = (x.noun,a) ∧ Finished s e w := by
  rw [grammar.checked]
  exact and_assoc

-- connects: Panini.Certified.AgentNouns | Panini.Certified.StemElisions | complete | On the admitted nominal analyses each surviving agent grant determines the entire right member and the possible left contacts.
theorem complete (x : Input) (w : String) :
    w ∈ grammar.outputs x ↔ Reading x w := by
  rw [grammar.realizes]
  constructor
  · rintro ⟨⟨a,s,e⟩,h⟩
    change (Licensed x a ∧ s = (x.noun,a)) ∧ Finished s e w at h
    rcases h with ⟨⟨⟨c,g⟩,rfl⟩,_,r⟩
    refine ⟨c,?_⟩
    cases a with
    | khac =>
      refine .inl ⟨g,?_⟩
      rcases (show NamedStem e w from r) with ⟨_,h⟩|⟨_,h⟩
      · exact .inl h
      · exact .inr h
    | da => exact .inr ⟨g,(show e = .ordinary ∧ w = base x.noun ++ "ga" from r).2⟩
  · rintro ⟨c,⟨n,h|h⟩|⟨g,h⟩⟩
    · exact ⟨(.khac,(x.noun,.khac),.anusvara),⟨⟨c,n⟩,rfl⟩,n.1,.inl ⟨rfl,h⟩⟩
    · exact ⟨(.khac,(x.noun,.khac),.velar),⟨⟨c,n⟩,rfl⟩,n.1,.inr ⟨rfl,h⟩⟩
    · exact ⟨(.da,(x.noun,.da),.ordinary),⟨⟨c,g⟩,rfl⟩,g.1,rfl,h⟩

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  simp only [complete]
  constructor
  · rintro ⟨c,n|g⟩
    · exact ⟨"sutaṅgama",c,.inl ⟨n,.inr rfl⟩⟩
    · exact ⟨base x.noun ++ "ga",c,.inr ⟨g,rfl⟩⟩
  · rintro ⟨_,c,⟨n,_⟩|⟨g,_⟩⟩
    · exact ⟨c,.inl n⟩
    · exact ⟨c,.inr g⟩

/-- Both passes are acyclic. Expression and road scans are structural
on their input lists. At most one of two grants survives and it gives
at most two paths, even before projecting away the history. -/
theorem bounded (x : Input) : (grammar.run x).length ≤ 2 := by
  have excludes (h : grant x .khac = true) : grant x .da = false := by
    apply Bool.eq_false_iff.mpr
    intro d
    have n : Name x := ((grant_iff x .khac).mp h).2
    have g : Goal x := ((grant_iff x .da).mp d).2
    exact g.1 n.1
  change ((proposals x).flatMap (fun (a,s) =>
    (realize s).map fun (e,w) => ((a,s,e),w))).length ≤ 2
  cases k : grant x .khac with
  | true =>
    simp [proposals,k,excludes k,forms]
    split <;> decide
  | false =>
    cases d : grant x .da <;> simp [proposals,k,d,forms]
    split <;> simp

def road : Input :=
  {noun := .adhvan,event := 7,argument := ⟨⟨7,4,.object⟩,[]⟩,row := .dat,citation := "ṅe"}

def son : Input :=
  {road with noun := .suta,named := true,row := .acc,citation := "am"}

def instrument (x : Input) : Input :=
  {x with argument.target.role := .instrument,row := .instr,citation := "ṭā"}

theorem witness :
    grammar.outputs road = ["adhvaga"] ∧
    grammar.outputs {road with traversed := [4],row := .acc,citation := "am"} = ["adhvaga"] ∧
    grammar.outputs {road with noun := .para} = ["pāraga"] ∧
    grammar.outputs son = ["sutaṃgama","sutaṅgama"] ∧
    grammar.outputs (instrument son) = ["sutaṃgama","sutaṅgama"] := by decide

theorem controls :
    grammar.outputs {road with traversed := [4]} = [] ∧
    grammar.outputs {road with mode := .mental} = [] ∧
    grammar.outputs {road with citation := "am"} = [] ∧
    grammar.outputs (instrument road) = [] ∧
    grammar.outputs {son with named := false} = [] ∧
    grammar.outputs {son with prefixes := ["ā"]} = [] ∧
    grammar.outputs {son with argument.marks := [⟨⟨7,4,.object⟩,some .krt⟩]} = [] ∧
    "sutaga" ∉ grammar.outputs son ∧ "adhvangama" ∉ grammar.outputs road := by decide

end Panini.Whole.GoingKrt
