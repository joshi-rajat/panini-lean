import Panini.Whole.Pass
import Panini.Certified.ComparisonSense
import Panini.Certified.Interpretation
import Panini.Certified.RootChanges

/-!
# Interpreting a nominal support before deciding the fate of its next sup

The same support, case and lexical key can admit more than one reading.
For example, a genitive can supply the model of an iva relation and
independently be the basis of an abstract name. The input records those
semantic facts separately. Neither implies the other. The next sup is a
test position outside the derivative, distinct from the support's case.

This is the derivative branch of 5.1.116–124, 128, 131, 135–136. It takes
an analysed support, open lexical classes, morphological ending and
prosody in the convention of Certified.ComparisonSense. The caller cannot
supply rival affixes. Scope is ordinary quality terms (including the
pṛthvādi, colour and dṛḍhādi examples), brāhmaṇādi, pati and purohitādi,
and the specified hotrā offices. On overlapping analyses we treat the
following contests: yak over ṣyañ on simple rājan, yak over aṇ on
pati-final items, colour or dṛḍhādi over the general quality offer,
and light ik over ordinary quality with listed kavi exceptional. The
special priestly sense is separate. Other cross-class overlaps such as
vimati, the four lexical withdrawals of the ordinary pair, negative
hotrā names, 125–127, 129–130, 132–134 and supplements are outside
the claimed linguistic domain. No spelling, inflection, free paraphrase
or other source of indeclinability is inferred. Retention means only
that 2.4.82 has not deleted this external sup.

Kāśikā on the three vati readings, coexistence, nañ and priestly brahman
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/5/01/
Nyāsa on preserving competing aṇ and ṣyañ under vā, and the office contest
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.122.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.128.htm
Nyāsa on colour terms and Bālamanoramā on ordinary qualities versus kavi
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.123.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.131.htm
The restrictive enumeration used in Certified.Interpretation excludes
Vedic svārtha vati. That reading matters even with identical marked vati.
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/1/1.1.38.htm
https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/5/5.1.118.htm
https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/2/04/
-/

namespace Panini.Whole.AbstractName

open Certified ComparisonSense
open Batch.B101 (Case Affix Formation Weight)
open RootChanges (GrCase Number)
open Certified.Interpretation (Layer)

abbrev Sup := GrCase × Number

structure Request where
  context : Reading
  sense : ComparisonSense.Interpretation := .other
  formation : Formation := .single
  ending : Option String := none
  classes : List Gana := []
  color : Bool := false
  quality : Bool := false
  inCompound : Bool := false
  soundsRev : List String := []
  syllablesRev : List Weight := []
  hotra : Bool := false
  prior : List Layer := []
  nextSup : Sup := (.first,.sg)

/-- An independent preverb has no nominal genitive support.
The sentinel nom fails every abstract case test in this fragment. -/
def nominal (i : Request) : Abstract :=
  { word := i.context.word
    role := match i.context.support with
      | .nominal c => c
      | .upasarga => .nom
    reading := i.sense
    formation := i.formation
    ending := i.ending
    lists := i.classes
    color := i.color
    quality := i.quality
    inCompound := i.inCompound
    soundsRev := i.soundsRev
    syllablesRev := i.syllablesRev
    priestlyOffice := i.hotra }

private theorem licensed {I O : Type} [DecidableEq O] {r : String}
    {build : I → List O} {spec : Query I O → Prop}
    (law : RuleExact r (ComparisonSense.run build) spec) (x : I) (o : O) :
    o ∈ build x ↔ spec ⟨x,o⟩ :=
  (run_iff build ⟨x,o⟩).symm.trans (law.iff_spec _)

/-! ## The special affixes

First obtain the positive office and shape tests with the compound
prohibition suspended. Apply 5.1.121 to these proposals with the real
formation. The named negative terms of 5.1.124 bypass this step.
-/

def screen (x : Abstract) (ys : List Affix) :=
  screened {x with rivals := ys}

theorem screen_iff (x : Abstract) (ys : List Affix) (a : Affix) :
    a ∈ screen x ys ↔ Allowed x ∧ a ∈ ys := by
  rw [screen, licensed exactScreen]
  simp [screenSpec, Allowed, exceptions]

def officeGrants (x : Abstract) := screen x (office {x with formation := .single})

def shapeGrants (x : Abstract) :=
  if x.word == "kavi" && x.lists.contains .brahmanadi then []
  else screen x (ikLight {x with formation := .single})

def Shape (x : Abstract) (a : Affix) :=
  ¬ (x.word = "kavi" ∧ .brahmanadi ∈ x.lists) ∧ ikLightSpec ⟨x,a⟩

theorem office_iff (x : Abstract) (a : Affix) :
    a ∈ officeGrants x ↔ officeSpec ⟨x,a⟩ := by
  rw [officeGrants, screen_iff, licensed exactOffice]
  simp [officeSpec, Scope, Both, Allowed, and_assoc, and_left_comm, and_comm]

theorem shape_iff (x : Abstract) (a : Affix) :
    a ∈ shapeGrants x ↔ Shape x a := by
  unfold shapeGrants
  by_cases h : x.word = "kavi" ∧ .brahmanadi ∈ x.lists
  · simp [h.1, h.2, Shape]
  · have no : (x.word == "kavi" && x.lists.contains .brahmanadi) = false := by
      simpa using h
    rw [no, if_neg (by decide), screen_iff, licensed exactIk]
    simp [Shape, h, ikLightSpec, Scope, Both, Allowed, and_assoc, and_left_comm, and_comm]

/-- Preserve all winners within a stratum. A stronger grant is an
obstacle only to the competing special, never to the ordinary pair. -/
def prefer (xs ys : List Affix) := if xs.isEmpty then ys else xs

def Wins (high low : Affix → Prop) (a : Affix) :=
  high a ∨ ((¬ ∃ b, high b) ∧ low a)

private theorem prefer_iff (xs ys : List Affix) (p q : Affix → Prop)
    (h : ∀ a, a ∈ xs ↔ p a) (k : ∀ a, a ∈ ys ↔ q a) (a : Affix) :
    a ∈ prefer xs ys ↔ Wins p q a := by
  unfold Wins
  simp only [← h, ← k]
  cases xs with
  | nil => simp [prefer]
  | cons b bs =>
    have nonempty : ∃ c, c ∈ b :: bs := ⟨b, by simp⟩
    simp [prefer, nonempty]

def ranked (x : Abstract) :=
  prefer (officeGrants x)
    (prefer (colorOrFirm x) (prefer (shapeGrants x) (trait x)))

def Strong (x : Abstract) :=
  Wins (fun a => officeSpec ⟨x,a⟩)
    (Wins (fun a => colorSpec ⟨x,a⟩) (Wins (Shape x) (fun a => traitSpec ⟨x,a⟩)))

theorem ranked_iff (x : Abstract) (a : Affix) :
    a ∈ ranked x ↔ Strong x a :=
  prefer_iff _ _ _ _ (office_iff x)
    (prefer_iff _ _ _ _ (licensed exactColor x)
      (prefer_iff _ _ _ _ (shape_iff x) (licensed exactTrait x))) a

/-- Vā reopens the alternatives already won, including the shape
exception. The stronger list can be empty outside pṛthvādi. -/
def alongside (x : Abstract) :=
  let ys := ranked x
  prefer (optionalImanic {x with rivals := ys}) ys

def Alongside (x : Abstract) (a : Affix) :=
  (Ground x ∧ x.word ∈ wide ∧ a = .imanic) ∨ Strong x a

theorem alongside_iff (x : Abstract) (a : Affix) :
    a ∈ alongside x ↔ Alongside x a := by
  unfold alongside
  dsimp only
  rw [prefer_iff _ _ _ _ (licensed exactWide _) (ranked_iff x)]
  change ((Ground x ∧ x.word ∈ wide ∧ (a = .imanic ∨ a ∈ ranked x)) ∨
    ((¬ ∃ b, Ground x ∧ x.word ∈ wide ∧ (b = Affix.imanic ∨ b ∈ ranked x)) ∧ Strong x a))
      ↔ Alongside x a
  rw [ranked_iff]
  unfold Alongside
  constructor
  · rintro (⟨g,k,rfl|h⟩|⟨_,h⟩)
    · exact .inl ⟨g,k,rfl⟩
    · exact .inr h
    · exact .inr h
  · rintro (⟨g,k,h⟩|h)
    · exact .inl ⟨g,k,.inl h⟩
    · by_cases h' : Ground x ∧ x.word ∈ wide
      · exact .inl ⟨h'.1,h'.2,.inr h⟩
      · exact .inr ⟨fun ⟨_,g,k,_⟩ => h' ⟨g,k⟩,h⟩

def specials (x : Abstract) :=
  if x.priestlyOffice then officiant x else alongside x

def Special (x : Abstract) (a : Affix) :=
  officiantSpec ⟨x,a⟩ ∨ (x.priestlyOffice = false ∧ Alongside x a)

theorem specials_iff (x : Abstract) (a : Affix) :
    a ∈ specials x ↔ Special x a := by
  cases h : x.priestlyOffice <;>
    simp [specials, h, licensed exactOfficiant, alongside_iff, Special, officiantSpec]

/-! ## Continuation and the upper boundary of the ordinary pair -/

def within (x : Abstract) :=
  !withdrawals.contains x.word && (!x.priestlyOffice || !barred x)

def Within (x : Abstract) :=
  OpenPair x ∧ (x.priestlyOffice = false ∨ Allowed x)

theorem within_iff (x : Abstract) : within x ↔ Within x := by
  simp only [within, Bool.and_eq_true, Bool.or_eq_true, permitted]
  simp [withdrawals, Within, OpenPair, not_or]

def abstractNames (x : Abstract) :=
  give (within x)
    (coexist {x with rivals := specials x} ++ (supervisor x).map Concurrent.ordinary)

def Continued (x : Abstract) (c : Concurrent) :=
  Both x ∧ (x.priestlyOffice = false ∨ x.word ≠ "brahman") ∧
   ((OpenPair x ∧ (c = .ordinary .tva ∨ c = .ordinary .tal)) ∨
    (∃ a, Special x a ∧ a ≠ .tva ∧ a ≠ .tal ∧ c = .ordinary a) ∨
    (x.reading = .ground ∧ x.word = "strī" ∧ c = .nanj) ∨
    (x.reading = .ground ∧ x.word = "puṃs" ∧ c = .snanj))

def AbstractName (x : Abstract) (c : Concurrent) :=
  Within x ∧ (Continued x c ∨
    (Scope x ∧ x.priestlyOffice ∧ x.word = "brahman" ∧ c = .ordinary .tva))

theorem names_iff (x : Abstract) (c : Concurrent) :
    c ∈ abstractNames x ↔ AbstractName x c := by
  rw [abstractNames, give_iff, within_iff, List.mem_append, licensed exactCoexist,
    List.mem_map]
  apply and_congr_right
  intro _
  apply or_congr
  · simp only [coexistSpec, Continued, Both, OpenPair, specials_iff]
  · simp [licensed exactSupervisor, supervisorSpec, eq_comm (a := c), and_assoc]

theorem names_progress (x : Abstract) :
    (Within x ∧ Both x) ↔ ∃ c, AbstractName x c := by
  constructor
  · rintro ⟨w,h⟩
    refine ⟨.ordinary .tva,w,?_⟩
    by_cases k : x.priestlyOffice = false ∨ x.word ≠ "brahman"
    · exact .inl ⟨h,k,.inl ⟨w.1,.inl rfl⟩⟩
    · have p : x.priestlyOffice = true := by
        cases h' : x.priestlyOffice
        · exact (k (.inl h')).elim
        · rfl
      have b : x.word = "brahman" := by
        exact Classical.byContradiction (fun f => k (.inr f))
      exact .inr ⟨⟨h,w.2.resolve_left (by simp [p])⟩,p,b,rfl⟩
  · rintro ⟨_,w,h|h⟩
    · exact ⟨w,h.1⟩
    · exact ⟨w,h.1.1⟩

/-- Recover the entire original 5.1.119 offer at the end of the
competition. On its ground reading the rejected member is exactly tal
in the priestly brahman sense. -/
theorem pair_iff (x : Abstract) (a : Affix) (h : a ∈ basic x) :
    .ordinary a ∈ abstractNames x ↔
      Within x ∧ (x.priestlyOffice = false ∨ x.word ≠ "brahman" ∨ a = .tva) := by
  obtain ⟨g,r,s⟩ := (licensed exactGround x a).mp h
  have both : Both x := ⟨g,.inl r⟩
  rw [names_iff]
  constructor
  · rintro ⟨w,c|c⟩
    · exact ⟨w,c.2.1.imp_right Or.inl⟩
    · exact ⟨w,.inr (.inr (Concurrent.ordinary.inj c.2.2.2))⟩
  · rintro ⟨w,k⟩
    by_cases b : x.priestlyOffice = false ∨ x.word ≠ "brahman"
    · exact ⟨w,.inl ⟨both,b,.inl ⟨w.1,s.imp (congrArg _) (congrArg _)⟩⟩⟩
    · have t : a = .tva := (k.resolve_left (fun p => b (.inl p))).resolve_left
        (fun q => b (.inr q))
      obtain ⟨v,hv⟩ := (names_progress x).mp ⟨w,both⟩
      rcases hv.2 with c|c
      · exact (b c.2.1).elim
      · exact ⟨w,.inr ⟨c.1,c.2.1,c.2.2.1,congrArg _ t⟩⟩

/-! ## The shared source and the three readings of vati -/

inductive Route where
  | likeness | deservingAction | independentVerb | name
  deriving DecidableEq

abbrev Stem := String × Concurrent
abbrev Plan := Route × Stem
abbrev Output := Stem × Option Sup

def Simile (r : Reading) :=
  Linked .iva r ∧ (r.support = .nominal .loc ∨ r.support = .nominal .gen)

def Merit (r : Reading) :=
  Linked .merits r ∧ r.support = .nominal .acc ∧ Action r.target

def Preverb (r : Reading) :=
  r.target = r.model ∧ Action r.model ∧ r.separatePredicate = false ∧
  r.support = .upasarga ∧ r.vedic ∧ (∃ j, (r.model,j) ∈ r.participants)

def Domain (i : Request) :=
  Simile i.context ∨ Merit i.context ∨ Preverb i.context ∨
    (Within (nominal i) ∧ Both (nominal i))

def vatiStem (i : Request) : Stem := (i.context.word,.ordinary .vati)

def Legal (i : Request) (p : Plan) :=
  (Simile i.context ∧ p = (.likeness,vatiStem i)) ∨
  (Merit i.context ∧ p = (.deservingAction,vatiStem i)) ∨
  (Preverb i.context ∧ p = (.independentVerb,vatiStem i)) ∨
  (∃ a, AbstractName (nominal i) a ∧ p = (.name,i.context.word,a))

def tag (r : Route) (p : Batch.B101.Proposal) : Plan := (r,p.1,.ordinary p.2)

def plans (i : Request) : List Plan :=
  (similar i.context).map (tag .likeness) ++
  (deserving i.context).map (tag .deservingAction) ++
  (independent i.context).map (tag .independentVerb) ++
  (abstractNames (nominal i)).map fun c => (.name,i.context.word,c)

theorem plans_iff (i : Request) (p : Plan) :
    p ∈ plans i ↔ Legal i p := by
  simp [plans, List.mem_map, licensed exactIva, licensed exactArha, licensed exactPreverb,
    names_iff, similarSpec, deservingSpec, independentSpec, Simile, Merit, Preverb, Legal,
    vatiStem, tag, and_assoc, or_assoc, eq_comm (a := p)]

theorem plans_progress (i : Request) :
    Domain i ↔ ∃ p, Legal i p := by
  unfold Domain
  rw [names_progress]
  constructor
  · rintro (s|m|u|⟨a,h⟩)
    · exact ⟨_,.inl ⟨s,rfl⟩⟩
    · exact ⟨_,.inr (.inl ⟨m,rfl⟩)⟩
    · exact ⟨_,.inr (.inr (.inl ⟨u,rfl⟩))⟩
    · exact ⟨_,.inr (.inr (.inr ⟨a,h,rfl⟩))⟩
  · rintro ⟨_,⟨s,_⟩|⟨m,_⟩|⟨u,_⟩|⟨a,h,_⟩⟩
    · exact .inl s
    · exact .inr (.inl m)
    · exact .inr (.inr (.inl u))
    · exact .inr (.inr (.inr ⟨a,h⟩))

/-! ## Only the new outermost layer can license sup loss -/

/-- Provenance for the abstract fragment. A missing value represents
an impossible input from outside this selection. -/
def nominalIssuer (x : Abstract) : Concurrent → Option Catalog.Ref
  | .nanj | .snanj => some ⟨4,1,87⟩
  | .ordinary .tva => some ⟨5,1,if x.priestlyOffice && x.word == "brahman" then 136 else 119⟩
  | .ordinary .tal => some ⟨5,1,119⟩
  | .ordinary .imanic => some ⟨5,1,if wide.contains x.word then 122 else 123⟩
  | .ordinary .syan => some ⟨5,1,if (colorOrFirm x).isEmpty then 124 else 123⟩
  | .ordinary .yak => some ⟨5,1,128⟩
  | .ordinary .an => some ⟨5,1,131⟩
  | .ordinary .cha => some ⟨5,1,135⟩
  | _ => none

def issuer (i : Request) (p : Plan) : Option Catalog.Ref :=
  match p.1 with
  | .likeness => some ⟨5,1,116⟩
  | .deservingAction => some ⟨5,1,117⟩
  | .independentVerb => some ⟨5,1,118⟩
  | .name => nominalIssuer (nominal i) p.2.2

private theorem special_range (x : Abstract) (a : Affix) (h : Special x a) :
    a = .cha ∨ a = .imanic ∨ a = .yak ∨ a = .syan ∨ a = .an := by
  rcases h with off|⟨_,newer|old⟩
  · exact .inl off.2.2.2
  · exact .inr (.inl newer.2.2)
  · rcases old with o|⟨_,col|⟨_,sh|⟨_,tr⟩⟩⟩
    · exact .inr (.inr (.inl o.2.2))
    · rcases col.2.2 with s|m
      · exact .inr (.inr (.inr (.inl s)))
      · exact .inr (.inl m)
    · exact .inr (.inr (.inr (.inr sh.2.2.2.2)))
    · exact .inr (.inr (.inr (.inl tr.2.2)))

theorem nominal_total (x : Abstract) (a : Concurrent) (h : AbstractName x a) :
    ∃ r, nominalIssuer x a = some r := by
  rcases h.2 with ⟨_,_,⟨_,rfl|rfl⟩|⟨b,hb,_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩⟩|⟨_,_,_,rfl⟩
  all_goals try exact ⟨_,rfl⟩
  rcases special_range x b hb with rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩

theorem issuer_total (i : Request) (p : Plan) (h : p ∈ plans i) :
    ∃ r, issuer i p = some r := by
  rcases (plans_iff i p).mp h with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨c,hc,rfl⟩
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩
  · exact nominal_total _ _ hc

def outer (i : Request) (p : Plan) : Layer :=
  match issuer i p with
  | some r => .taddhita r
  | none => .other "outside the fragment"

def Lost (r : Route) := r = .likeness ∨ r = .deservingAction

private theorem listed_outer (prior : List Layer) (r : Catalog.Ref) :
    Certified.Interpretation.adverb (prior ++ [.taddhita r]) ↔
      Certified.Interpretation.listed r := by
  constructor
  · rintro ⟨_,s,e,hs⟩
    have eq := congrArg List.getLast? e
    simp only [List.getLast?_concat, Option.some.injEq, Layer.taddhita.injEq] at eq
    exact eq.symm ▸ hs
  · exact fun h => ⟨prior,r,rfl,h⟩

private theorem nominal_unlisted (x : Abstract) (a : Concurrent)
    {r : Catalog.Ref} (h : nominalIssuer x a = some r) :
    ¬ Certified.Interpretation.listed r := by
  cases a with
  | nanj | snanj => cases h; simp [Certified.Interpretation.listed]
  | ordinary a =>
    cases a <;> simp only [nominalIssuer, Option.some.injEq] at h <;>
      cases h <;> simp [Certified.Interpretation.listed] <;> split <;> decide

def marked (i : Request) (p : Plan) :=
  Certified.Interpretation.classify (i.prior ++ [outer i p])

theorem marked_iff (i : Request) (p : Plan) (h : p ∈ plans i) :
    marked i p ↔ Lost p.1 := by
  obtain ⟨r,e⟩ := issuer_total i p h
  rw [marked, Certified.Interpretation.exactIndeclinable.iff_spec, outer, e]
  simp only [listed_outer]
  rcases p with ⟨path,stem⟩
  cases path with
  | name => exact iff_of_false (nominal_unlisted _ _ e) (by simp [Lost])
  | likeness | deservingAction | independentVerb =>
    cases e
    simp [Certified.Interpretation.listed, Lost]

def removeSup (i : Request) (p : Plan) :=
  let host := if marked i p then RootChanges.Host.otherAvyaya else .other
  RootChanges.avyayaBase ⟨host,false,.sup i.nextSup.1 i.nextSup.2,.luk⟩

-- connects: Panini.Certified.Interpretation | Panini.Certified.RootChanges | loss_iff | Exactly the two non-Vedic vati origins trigger luk of the next sup, independently of all inner layers.
theorem loss_iff (i : Request) (p : Plan) (h : p ∈ plans i) :
    removeSup i p ↔ Lost p.1 := by
  rw [← marked_iff i p h]
  unfold removeSup
  rw [RootChanges.exactAvyaya.iff_spec]
  cases marked i p <;> simp [RootChanges.avyayaSpec]

def residual (i : Request) (p : Plan) : Option Sup :=
  if removeSup i p then none else some i.nextSup

def Ending (i : Request) (r : Route) (y : Option Sup) :=
  (Lost r ∧ y = none) ∨ (¬ Lost r ∧ y = some i.nextSup)

theorem residual_iff (i : Request) (p : Plan) (h : p ∈ plans i) (y : Option Sup) :
    residual i p = y ↔ Ending i p.1 y := by
  simp only [Ending, ← loss_iff i p h, residual]
  cases removeSup i p <;> simp [eq_comm]

def derive (i : Request) : List (Route × Output) :=
  (plans i).map fun p => (p.1,p.2,residual i p)

def Derivation (i : Request) (r : Route) (o : Output) :=
  Legal i (r,o.1) ∧ Ending i r o.2

-- connects: Panini.Certified.ComparisonSense | Panini.Certified.Interpretation | complete | Resolve special affixes and the continued pair on the same support, distinguish all three vati senses, then classify the actual outer suffix for the following sup.
theorem complete (i : Request) (r : Route) (o : Output) :
    (r,o) ∈ derive i ↔ Derivation i r o := by
  rcases o with ⟨stem,y⟩
  rw [derive, List.mem_map]
  constructor
  · rintro ⟨⟨r',s⟩,h,eq⟩
    simp only [Prod.mk.injEq] at eq
    rcases eq with ⟨rfl,rfl,e⟩
    exact ⟨(plans_iff _ _).mp h,(residual_iff _ _ h _).mp e⟩
  · rintro ⟨h,e⟩
    have k := (plans_iff _ _).mpr h
    exact ⟨_,k,Prod.ext rfl (Prod.ext rfl ((residual_iff _ _ k _).mpr e))⟩

def pass : Pass Request Route Output where
  accepts := Domain
  allows := Derivation
  run := derive
  checked := complete
  progress := by
    intro i
    rw [plans_progress]
    constructor
    · rintro ⟨⟨r,s⟩,h⟩
      have k := (plans_iff _ _).mpr h
      exact ⟨r,(s,residual i (r,s)),h,(residual_iff _ _ k _).mp rfl⟩
    · rintro ⟨r,o,h,_⟩
      exact ⟨(r,o.1),h⟩

theorem productive (i : Request) : Domain i ↔ derive i ≠ [] :=
  pass.productive i

/-- Every winning special survives to the external position under the
same scope and boundary, and no defeated special can be reintroduced. -/
theorem alternative_iff (i : Request) (a : Affix) (t : a ≠ .tva) (l : a ≠ .tal) :
    (.name,(i.context.word,.ordinary a),some i.nextSup) ∈ derive i ↔
    Within (nominal i) ∧ Both (nominal i) ∧
      ((nominal i).priestlyOffice = false ∨ i.context.word ≠ "brahman") ∧
      Special (nominal i) a := by
  rw [complete]
  simp [Derivation, Legal, Ending, Lost, AbstractName, Continued, t, l, and_assoc]
  intro _ _
  constructor
  · rintro ⟨k,b,h,_,_,rfl⟩
    exact ⟨k,h⟩
  · rintro ⟨k,h⟩
    exact ⟨k,a,h,t,l,rfl⟩

/-- The lost ending reconstructs the two possible semantic licences
without being given the trace or even the spelling of the source. -/
theorem lost_readings (i : Request) (s : Stem) :
    (s,none) ∈ pass.outputs i ↔
    s = vatiStem i ∧ (Simile i.context ∨ Merit i.context) := by
  rw [Pass.realizes]
  change (∃ r, Derivation i r (s,none)) ↔ _
  constructor
  · rintro ⟨r,h,⟨h',_⟩|⟨_,bad⟩⟩
    · rcases h' with rfl|rfl
      · simp [Legal] at h
        exact ⟨h.2,.inl h.1⟩
      · simp [Legal] at h
        exact ⟨h.2,.inr h.1⟩
    · cases bad
  · rintro ⟨rfl,h|h⟩
    · exact ⟨.likeness,.inl ⟨h,rfl⟩,.inl ⟨.inl rfl,rfl⟩⟩
    · exact ⟨.deservingAction,.inr (.inl ⟨h,rfl⟩),.inl ⟨.inr rfl,rfl⟩⟩

theorem retained_vati (i : Request) (v : Sup) :
    (vatiStem i,some v) ∈ pass.outputs i ↔ Preverb i.context ∧ v = i.nextSup := by
  rw [Pass.realizes]
  change (∃ r, Derivation i r (vatiStem i,some v)) ↔ _
  constructor
  · rintro ⟨r,h,⟨_,bad⟩|⟨k,e⟩⟩
    · cases bad
    · rcases h with ⟨_,q⟩|⟨_,q⟩|⟨u,_⟩|⟨a,ha,q⟩
      · exact (k (.inl (congrArg Prod.fst q))).elim
      · exact (k (.inr (congrArg Prod.fst q))).elim
      · exact ⟨u,Option.some.inj e⟩
      · have va : Concurrent.ordinary .vati = a :=
          congrArg (fun p : Plan => p.2.2) q
        subst a
        obtain ⟨_,bad⟩ := nominal_total _ _ ha
        cases bad
  · rintro ⟨u,rfl⟩
    exact ⟨.independentVerb,.inr (.inr (.inl ⟨u,rfl⟩)),.inr ⟨by simp [Lost],rfl⟩⟩

/-! ## Termination and branch count

Two finite stages, with no search through recursive derivations.
All scans traverse supplied finite lists, strings or fixed inventories.
The numerical bound concerns complete traces, before forgetting origins.
-/

private theorem give_bound {A : Type} (b : Bool) (xs : List A) :
    (give b xs).length ≤ xs.length := by cases b <;> simp [give]

private theorem prefer_bound (xs ys : List Affix) {n : Nat}
    (h : xs.length ≤ n) (k : ys.length ≤ n) : (prefer xs ys).length ≤ n := by
  unfold prefer
  split
  · exact k
  · exact h

private theorem assign_bound (t : Abstract → Bool) (a : Affix) (x : Abstract) :
    (assign t a x).length ≤ 1 := give_bound _ [a]

private theorem screen_bound (x : Abstract) (ys : List Affix) :
    (screen x ys).length ≤ ys.length := give_bound _ ys

private theorem ranked_bound (x : Abstract) : (ranked x).length ≤ 2 := by
  apply prefer_bound
  · exact Nat.le_trans (screen_bound _ _) (Nat.le_trans (assign_bound _ _ _) (by decide))
  apply prefer_bound
  · exact give_bound _ [Affix.syan,.imanic]
  apply prefer_bound
  · unfold shapeGrants
    split
    · decide
    · exact Nat.le_trans (screen_bound _ _) (Nat.le_trans (assign_bound _ _ _) (by decide))
  · exact Nat.le_trans (give_bound _ [Affix.syan]) (by decide)

private theorem specials_bound (x : Abstract) : (specials x).length ≤ 3 := by
  unfold specials
  split
  · exact Nat.le_trans (assign_bound _ _ _) (by decide)
  · apply prefer_bound
    · refine Nat.le_trans (give_bound _ (Affix.imanic :: ranked x)) ?_
      simpa using Nat.succ_le_succ (ranked_bound x)
    · exact Nat.le_trans (ranked_bound x) (by decide)

private theorem continued_bound (x : Abstract) :
    (coexist {x with rivals := specials x}).length ≤ 6 := by
  unfold coexist
  dsimp only
  refine Nat.le_trans (give_bound _ _) ?_
  simp only [List.length_append, List.length_map]
  have pair := give_bound (!withdrawals.contains x.word)
    [Concurrent.ordinary .tva,.ordinary .tal]
  have rest := Nat.le_trans (List.length_filter_le (fun a : Affix => a != .tva && a != .tal)
    (specials x)) (specials_bound x)
  have one :
      (give (x.reading == .ground && x.word == "strī") [Concurrent.nanj]).length +
      (give (x.reading == .ground && x.word == "puṃs") [Concurrent.snanj]).length ≤ 1 := by
    by_cases h : x.word = "strī"
    · simp [h, give]
      split <;> decide
    · simp [h, give]
      split <;> decide
  simp only [List.length_cons, List.length_nil] at pair
  omega

private theorem names_bound (x : Abstract) : (abstractNames x).length ≤ 6 := by
  rw [abstractNames]
  refine Nat.le_trans (give_bound _ _) ?_
  rw [List.length_append,List.length_map]
  cases h : (x.priestlyOffice && x.word == "brahman") with
  | false =>
    have empty : supervisor x = [] := by simp [supervisor, assign, h, give]
    simpa [empty] using continued_bound x
  | true =>
    have empty : coexist {x with rivals := specials x} = [] := by simp [coexist, h, give]
    rw [empty, List.length_nil, Nat.zero_add]
    exact Nat.le_trans (assign_bound _ _ _) (by decide)

private theorem vati_bound (r : Reading) :
    (similar r).length + (deserving r).length + (independent r).length ≤ 1 := by
  unfold similar deserving independent
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (give_bound _ _) (give_bound _ _))
    (give_bound _ _)) ?_
  cases r.support with
  | nominal c => cases c <;> cases acting r.target <;> simp [Batch.B101.compareVati]
  | upasarga =>
    cases r.vedic <;> cases r.participants.any (fun p => p.1 == r.model) <;>
      simp [Batch.B101.compareVati]

theorem bound (i : Request) : (derive i).length ≤ 7 := by
  simp only [derive,plans,List.length_map,List.length_append]
  exact Nat.add_le_add (vati_bound i.context) (names_bound (nominal i))

/-! ## Witnesses and close controls -/

def basis (w : String) : Request :=
  { context := {word := w, support := .nominal .gen, model := .entity 1, target := .quality 2}
    sense := .ground }

def affixes (i : Request) := (pass.outputs i).map fun o => o.1.2

def king : Request := {basis "rājan" with classes := [.brahmanadi,.purohitadi]}

theorem king_contest :
    affixes king = [.ordinary .tva,.ordinary .tal,.ordinary .yak] ∧
    affixes {king with inCompound := true} = [.ordinary .tva,.ordinary .tal,.ordinary .syan] ∧
    affixes {king with context := {king.context with support := .nominal .loc}} = [] := by
  decide

def patuInput : Request :=
  {basis "paṭu" with
    quality := true, soundsRev := ["u","ṭ","a","p"],
    syllablesRev := [.light,.light]}

theorem preserved_competitor :
    affixes patuInput = [.ordinary .tva,.ordinary .tal,.ordinary .imanic,.ordinary .an] ∧
    affixes {patuInput with sense := .activity} = [.ordinary .tva,.ordinary .tal,.ordinary .an] ∧
    affixes {basis "kavi" with
      soundsRev := ["i","v","a","k"],
      syllablesRev := [.light,.light], classes := [.brahmanadi]} =
        [.ordinary .tva,.ordinary .tal,.ordinary .syan] := by decide

def apatu : Request :=
  {basis "apaṭu" with
    soundsRev := ["u","ṭ","a","p","a"],
    syllablesRev := [.light,.light,.light], formation := .tatpurusa true}

theorem negative_controls :
    affixes apatu = [.ordinary .tva,.ordinary .tal] ∧
    affixes {apatu with formation := .bahuvrihi true} = [.ordinary .tva,.ordinary .tal,.ordinary .an] ∧
    affixes {basis "anīśvara" with formation := .tatpurusa true, classes := [.brahmanadi]} =
      [.ordinary .tva,.ordinary .tal,.ordinary .syan] := by decide

theorem color_and_office :
    affixes {basis "śukla" with color := true, quality := true} =
      [.ordinary .tva,.ordinary .tal,.ordinary .syan,.ordinary .imanic] ∧
    affixes {basis "śukla" with color := true, quality := true, sense := .activity} =
      [.ordinary .tva,.ordinary .tal,.ordinary .syan] ∧
    affixes {basis "acchāvāka" with hotra := true} =
      [.ordinary .tva,.ordinary .tal,.ordinary .cha] ∧
    affixes {basis "brahman" with hotra := true} = [.ordinary .tva] ∧
    affixes (basis "brahman") = [.ordinary .tva,.ordinary .tal] := by decide

/-- Two readings supplied together as a test of ambiguity. The inner
indeclinable taddhita cannot remove either abstract's sup. -/
def shared : Request :=
  {context := link "devadatta" .gen .iva (.entity 1) (.entity 2)
   sense := .ground
   prior := [.taddhita ⟨5,3,7⟩]
   nextSup := (.second,.pl)}

theorem shared_genitive :
    derive shared =
      [(.likeness,("devadatta",.ordinary .vati),none),
       (.name,("devadatta",.ordinary .tva),some (.second,.pl)),
       (.name,("devadatta",.ordinary .tal),some (.second,.pl))] ∧
    derive {shared with context := {shared.context with relations := []}} =
      [(.name,("devadatta",.ordinary .tva),some (.second,.pl)),
       (.name,("devadatta",.ordinary .tal),some (.second,.pl))] := by exact ⟨rfl,rfl⟩

theorem same_suffix :
    derive {context := link "rājan" .acc .merits (.entity 1) (.act 2)} =
      [(.deservingAction,("rājan",.ordinary .vati),none)] ∧
    derive {context := link "rājan" .acc .merits (.entity 1) (.quality 2)} = [] ∧
    derive {context := ud} = [(.independentVerb,("ud",.ordinary .vati),some (.first,.sg))] ∧
    derive {context := {ud with participants := [(.act 2,1)]}} = [] := by exact ⟨rfl,rfl,rfl,rfl⟩

end Panini.Whole.AbstractName
