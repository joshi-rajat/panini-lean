import Panini.Whole.GerundiveBranch
import Panini.Certified.ClassMarkers
import Panini.Certified.PastStems
import Panini.Certified.VedicAlternation
import Panini.Certified.Mood
import Panini.Certified.VedicGerundives

/-!
# The slot before an agent suffix, a fixed kṛtya or a personal ending

First ask what can occupy an open slot under 3.1.67–68. Use this
calculation in three contexts. The nonfinite tests take the actual
marked suffix of a lexical proposal through the parser and primary
classification of GerundiveBranch. A fixed stem keeps its stipulated
accent information. In particular arya alone cannot recover the sense.
For ṇyat at 126 we retain the grant alone. The fixed and regular
kṛtyas use no general agent assumption at the marker site.
For 138 retain the distinct notice of priority over object aṇ. For 140
retain the pass to other rules without supplying any particular fallback.

The other two contexts have personal endings. A Vedic assignment at
the marker site must be supported by a single reading of the whole
diagnostic sequence. The special aṅ replaces the ordinary agent proposal
there. In ordinary laṭ, tap with tapas can acquire object treatment even
without a matching process. Keep the actor and use that treatment only
in testing the marker. The same access to ciṇ at luṅ ta meets a
specific veto. BanTheme handles other roots and the vetoes on
them. GivingStem has śa after ghrā with its own subsequent stem change.

Follow the readings and edition-specific root numbers of ClassMarkers.
* Kāśikā and Nyāsa on the ordinary slot and its two special contexts
  https://vishvasa.github.io/sanskrit/vyAkaraNam/pANinIyam/mUlAni/kAshikA/puShpA-pratiH/3/01/
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.65.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.86.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.88.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.3.173.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.4.117.htm
* Nyāsa on arya and the agent grants, Padamañjarī on fixed ritual uses
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.103.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.138.htm
  https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.140.htm
  https://sa.wikisource.org/wiki/काशिका_(पदमञ्जरीव्याख्यासहिता)/तृतीयोऽध्यायः/प्रथमः_पादः

The input supplies lexical analyses, connected members and intended
meanings. A class-marker result is a local proposal before later gaṇa
exceptions, voice selection and phonology. No default accent calculation,
inference of the verbal index from spelling, or further inflection.
-/

namespace Panini.Whole.FixedKrtya
open Certified Batch ClassMarkers

/-! ## Shared slot calculation -/

structure SiteInfo where
  host : Host
  current : Option PastStems.Marker := none

def trial (s : SiteInfo) (next : String) (sarva : Bool) (u : PastStems.Use) :
    PastStems.Input :=
  {root := .lex s.host.root,preverbs := s.host.preverbs,meaning := u,
   current := s.current,next := .other next,sarva := sarva}

def sign (s : SiteInfo) (next : String) (sarva : Bool) (u : PastStems.Use) : Option PastStems.Marker :=
  let i := trial s next sarva u
  if PastStems.run PastStems.yak (PastStems.trial i .yak) then some .yak
  else if PastStems.run PastStems.sap (PastStems.trial i .sap) then some .sap
  else none

def initialSign : PastStems.Use → Option PastStems.Marker
  | .agent => some .sap
  | .action | .object | .objectAgent => some .yak
  | .other => none

theorem sign_eq (s : SiteInfo) (next : String) (sarva : Bool) (u : PastStems.Use) :
    sign s next sarva u =
      if sarva = true ∧ s.current = none then initialSign u else none := by
  have ok (i : PastStems.Input) (m : PastStems.Marker) : PastStems.Gives (PastStems.trial i m) m :=
    (PastStems.shape_iff _ _ _ _ _).mp rfl
  simp only [sign,PastStems.exactYak.iff_spec,PastStems.exactSap.iff_spec,
    PastStems.Yak,PastStems.Sap,ok,and_true,PastStems.Stem,PastStems.ActionOrObject,
    PastStems.Agent,PastStems.Vacant]
  simp only [PastStems.trial,trial]
  cases u <;> simp [initialSign]
  split <;> rfl

/-! ## The same lexical setting is tested for each fixed series. -/

structure Lexeme where
  reading : Ritual
  feminine : Bool := false
  member : Option String := none

def Lexeme.lexical (x : Lexeme) : Lexical := ⟨x.reading.sense,x.feminine,x.member⟩
def Lexeme.interpretation (x : Lexeme) : Interpretation :=
  ⟨x.reading.role,x.reading.sense,x.member⟩

inductive Request where
  | fixed (x : Lexeme)
  | regular (x : Gerundive)
  | actor (x : Agent) (book index : Nat)

inductive Offer where
  | fixed (n : Nat) (f : Form)
  | strengthened (c : Choice)
  | sha (g : ShaGrant)
  | jval (c : Choice)
  deriving DecidableEq

def grants (h : Host) : Request → List Offer
  | .fixed x =>
     (fixedYat h x.lexical).map (.fixed 101) ++
     (arya h x.reading.sense).map (.fixed 103) ++
     (fixedKyap h x.interpretation).map (.fixed 114) ++
     (fixedNyat h x.reading).map (.fixed 129)
  | .regular x => (strengthened h x).map .strengthened
  | .actor x b i => (sha h x).map .sha ++ (jval h ⟨x.agent,b,i⟩).map .jval

def Given (h : Host) (r : Request) (o : Offer) : Prop :=
  match r with
  | .fixed x =>
    (∃ f, FixedYat ⟨h,x.lexical,h,f⟩ ∧ .fixed 101 f = o) ∨
    (∃ f, Arya ⟨h,x.reading.sense,h,f⟩ ∧ .fixed 103 f = o) ∨
    (∃ f, FixedKyap ⟨h,x.interpretation,h,f⟩ ∧ .fixed 114 f = o) ∨
    (∃ f, FixedNyat ⟨h,x.reading,h,f⟩ ∧ .fixed 129 f = o)
  | .regular x => ∃ c, Strengthened ⟨h,x,h,c⟩ ∧ .strengthened c = o
  | .actor x b i =>
    (∃ g, Sha ⟨h,x,h,g⟩ ∧ .sha g = o) ∨
    (∃ c, Jval ⟨h,⟨x.agent,b,i⟩,h,c⟩ ∧ .jval c = o)

private theorem link {α β : Type} [DecidableEq β]
    (h : Host) (f : Host → α → List β) (x : α) (y : β) :
    y ∈ f h x ↔ run f ⟨h,x,h,y⟩ = true := by
  simp [run_iff,same,answer]

theorem grants_iff (h : Host) (r : Request) (o : Offer) :
    o ∈ grants h r ↔ Given h r o := by
  cases r <;>
    simp only [grants,List.mem_append,List.mem_map,link h fixedYat,link h arya,
      link h fixedKyap,link h fixedNyat,link h strengthened,link h sha,link h jval,
      exactFixedYat.iff_spec,exactArya.iff_spec,exactFixedKyap.iff_spec,
      exactFixedNyat.iff_spec,exactStrengthened.iff_spec,exactSha.iff_spec,
      exactJval.iff_spec,Given,or_assoc]

def Offer.number : Offer → Nat
  | .fixed n _ => n | .strengthened _ => 126 | .sha _ => 138 | .jval _ => 140

def Offer.suffix : Offer → Option String
  | .fixed _ f => some f.marked
  | .strengthened (.attach a) | .jval (.attach a) => some a
  | .sha (.attach a) | .sha (.overrideObject _ a) => some a
  | _ => none

def Offer.use : Offer → PastStems.Use
  | .sha _ | .jval _ => .agent
  | _ => .other

theorem range {h : Host} {r : Request} {o : Offer} (g : Given h r o) :
    96 ≤ o.number ∧ o.number ≤ 150 := by
  cases r with
  | fixed => rcases g with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp [Offer.number]
  | regular =>
    obtain ⟨_,_,rfl⟩ := g
    simp [Offer.number]
  | actor => rcases g with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp [Offer.number]

open GerundiveBranch (parsed label indicators classes classes_iff kind lost heard special)

def inventory : List GerundiveBranch.Ending := [.yat,.kyap,.nyat,.sha,.na]

def InScope (a : GerundiveBranch.Ending) :=
  a = .yat ∨ a = .kyap ∨ a = .nyat ∨ a = .sha ∨ a = .na

structure Analysis where
  body : String
  removed : String
  primary : B063.Class
  krtya : Bool
  marker : Option PastStems.Marker
  deriving DecidableEq

def parse (s : SiteInfo) (o : Offer) : List (Option Analysis) :=
  match o.suffix with
  | none => [none]
  | some k =>
    (inventory.filter fun a => Derivation.Markers.spell (GerundiveBranch.citation a) == k).flatMap fun a =>
      (classes a).map fun c =>
        some ⟨heard a,lost a,c,special o.number a,sign s k (c == .sarvadhatuka) o.use⟩

def Explained (s : SiteInfo) (o : Offer) (z : Option Analysis) : Prop :=
  (o.suffix = none ∧ z = none) ∨
  ∃ a, InScope a ∧ o.suffix = some (label a) ∧
    z = some ⟨if a = .sha ∨ a = .na then "a" else "ya",indicators a,kind a,
      decide (o.number ≤ 132),
      if a = .sha ∧ s.current = none then initialSign o.use else none⟩

theorem scope_eq {o : Offer} (bounds : 96 ≤ o.number ∧ o.number ≤ 150)
    (a : GerundiveBranch.Ending) :
    special o.number a = decide (o.number ≤ 132) := by
  have after : Obligation.AfterHeading ⟨3,1,o.number⟩ := by
    refine ⟨⟨?_,?_,?_,?_,?_,bounds.2⟩,rfl,fun _ => ?_⟩ <;> dsimp <;> omega
  apply Bool.eq_iff_iff.mpr
  simp only [special,Obligation.exactKrtya.iff_spec,Obligation.Special,Obligation.Krt,
    after,bounds.1,true_and,and_true,decide_eq_true_eq]

theorem parse_iff (s : SiteInfo) {o : Offer} (g : 96 ≤ o.number ∧ o.number ≤ 150)
    (z : Option Analysis) : z ∈ parse s o ↔ Explained s o z := by
  have body (a : GerundiveBranch.Ending) (ha : InScope a) :
      heard a = if a = .sha ∨ a = .na then "a" else "ya" := by
    rcases ha with rfl|rfl|rfl|rfl|rfl <;> decide
  have mem (a : GerundiveBranch.Ending) : a ∈ inventory ↔ InScope a := by
    simp [inventory,InScope]
  have cl (a : GerundiveBranch.Ending) :
      (kind a == .sarvadhatuka) = true ↔ a = .sha := by cases a <;> decide
  cases e : o.suffix with
  | none => simp [parse,Explained,e]
  | some k =>
    simp only [parse,Explained,e,List.mem_flatMap,List.mem_map,List.mem_filter,
      classes_iff,mem,(parsed _).1,(parsed _).2.1,scope_eq g,beq_iff_eq,
      Option.some.injEq,reduceCtorEq,false_and,false_or]
    constructor
    · rintro ⟨a,⟨ha,rfl⟩,_,rfl,rfl⟩
      exact ⟨a,ha,rfl,by simp only [body a ha,sign_eq,cl]⟩
    · rintro ⟨a,ha,rfl,rfl⟩
      exact ⟨a,⟨ha,rfl⟩,_,rfl,by simp only [body a ha,sign_eq,cl]⟩

def derive (s : SiteInfo) (r : Request) :=
  (grants s.host r).flatMap fun o => (parse s o).map (o, ·)

-- connects: Panini.Certified.ClassMarkers | Panini.Certified.Absolutives | derive_iff | The actual marked grant determines the primary class even where śa and ṇa both leave a.
-- connects: Panini.Certified.ClassMarkers | Panini.Certified.PastStems | derive_iff | Before the later gaṇa exceptions, only śit of these agents feeds a śap proposal at a free slot.
-- connects: Panini.Certified.ClassMarkers | Panini.Certified.Obligation | derive_iff | The introducing source of each fixed and ordinary grant determines kṛtya status.
theorem derive_iff (s : SiteInfo) (r : Request) (o : Offer) (z : Option Analysis) :
    (o,z) ∈ derive s r ↔ Given s.host r o ∧ Explained s o z := by
  simp [derive,List.mem_flatMap,grants_iff]
  exact fun g => parse_iff s (range g) z

/-! ## Aṅ before a Vedic blessing

Test the liṅ alternative of the blessing. The caller supplies
independently aligned phonological contrasts, the first being at
the marker site. Further tests may have different classifications.
The address uses the host's lexical key and a full personal slot.
The caller aligns the context words, including any preverbs. We check
the root key and slot against the address. The calculation seeks just
the special aṅ proposal. -/

structure Prayer where
  situation : Mood.Query
  agent : Bool
  slot : B063.Slot
  evidence : VedicAlternation.Evidence
  locus : VedicAlternation.Test
  further : List VedicAlternation.Test := []
  later : List B063.Class := []

def probe (p : Prayer) : VedicAlternation.Probe :=
  ⟨.dhatoh,p.evidence,p.locus,p.further,.sarvadhatuka :: p.later⟩

def supports (s : SiteInfo) (p : Prayer) :=
  p.evidence.atSite.lexeme == RootFormation.plainRoot s.host.root &&
  p.evidence.atSite.target == .personal .ling p.slot && VedicAlternation.assign (probe p)

def Evidence (s : SiteInfo) (p : Prayer) :=
  p.evidence.atSite.lexeme = RootFormation.plainRoot s.host.root ∧
  p.evidence.atSite.target = .personal .ling p.slot ∧ p.evidence.vedic = true ∧
  ∃ text, VedicAlternation.Explains (p.locus :: p.further) (.sarvadhatuka :: p.later) text ∧
    VedicAlternation.Cited p.evidence text

theorem supports_iff (s : SiteInfo) (p : Prayer) : supports s p = true ↔ Evidence s p := by
  simp only [supports,Bool.and_eq_true,beq_iff_eq,VedicAlternation.exactClasses.iff_spec,
    VedicAlternation.Assignment,probe,Evidence,and_assoc]
  by_cases h : p.evidence.atSite.target = .personal .ling p.slot <;> simp [h]

def requested (p : Prayer) :=
  Mood.run .direct Mood.blessing (Mood.two .ling .lot) p.situation

def petition (s : SiteInfo) (p : Prayer) : MarkerSite :=
  ⟨if p.evidence.vedic then .vedic else .ordinary,p.agent,supports s p,
   if p.situation.proposed == .ling then "liṅ" else "other",requested p⟩

def ang (s : SiteInfo) (p : Prayer) :=
  let site := petition s p
  sign s site.lakara site.sarvadhatuka (if p.agent then .agent else .other) == some .sap &&
    run bless ⟨s.host,site,s.host,.attach "aṅ"⟩

def Seven (h : Host) : Prop :=
  h.root = "sthā.stand" ∨ h.root = "gai.sound" ∨ h.root = "gam.go" ∨
  h.root = "vac.speak" ∨ h.root = "vid.know" ∨ h.root = "śak.ability" ∨ h.root = "ruh.arise"

def Warrant (s : SiteInfo) (p : Prayer) :=
  s.current = none ∧ p.agent = true ∧ p.situation.proposed = .ling ∧
  Mood.Verb p.situation ∧ Mood.Blessing p.situation ∧ Seven s.host ∧ Evidence s p

-- connects: Panini.Certified.VedicAlternation | Panini.Certified.ClassMarkers | ang_iff | One word must support the local sārvadhātuka treatment and all later tests before aṅ is available.
-- connects: Panini.Certified.Mood | Panini.Certified.ClassMarkers | ang_iff | The benediction's loṭ alternative cannot supply the liṅ required by the exceptional aṅ.
theorem ang_iff (s : SiteInfo) (p : Prayer) : ang s p = true ↔ Warrant s p := by
  simp only [ang,Bool.and_eq_true,beq_iff_eq,sign_eq,exactBless.iff_spec,
    Bless,same,answer,petition,requested,Mood.exactBenediction.iff_spec,
    Mood.Benediction,supports_iff,Warrant,Seven]
  by_cases e : Evidence s p
  · have v := e.2.2.1
    by_cases m : p.situation.proposed = .ling <;> cases a : p.agent <;>
      simp [supports_iff,e,v,m,a,initialSign,and_assoc]
  · simp [e]

/-! ## Tap, with and without a matching process

Consider an already analyzed laṭ or luṅ predication of tap in heating.
This pass projects the transferred marker effects only. The middle
third singular ta is a supplied site on the luṅ branch. A rejection of
ciṇ leaves cli in place for other proposals. No prediction of the
subsequent replacement or of the independent regret reading. -/

structure Heat where
  preverbs : List String
  data : Predication
  current : Option PastStems.Marker

def Heat.site (x : Heat) : SiteInfo := ⟨⟨"tap.heat",x.preverbs⟩,x.current⟩

def loan (x : Heat) (e : Effect) :=
  let q : Query Predication Transfer :=
    ⟨x.site.host,x.data,x.site.host,x.data.current.actor,.agent,e⟩
  run objectLike q || run tapas q

def Access (x : Heat) :=
  x.data.finiteL = true ∧ x.data.current.role = .agent ∧
    ((x.data.current.actor = x.data.current.bearer ∧
      ("tap.heat",{x.data.current with role := .object}) ∈ x.data.comparisons) ∨
     ∃ obj, (obj,"tapas.austerity") ∈ x.data.objects)

theorem loan_iff (x : Heat) (e : Effect) (he : e = .yak ∨ e = .cin) :
    loan x e = true ↔ Access x := by
  simp only [loan,Bool.or_eq_true,exactObjectLike.iff_spec,exactTapas.iff_spec,
    ObjectLike,Tapas,← compare_iff,same,answer,TransferOf]
  rcases he with rfl|rfl <;> by_cases h : x.data.current.role = .agent <;>
    simp [Access,h,and_or_left,Heat.site] <;>
      exact or_congr (and_congr_right fun _ => (compare_iff x.site.host x.data).symm) Iff.rfl

inductive Time where
  | present | aorist
  deriving DecidableEq

def position : Time → Effect
  | .present => .yak
  | .aorist => .cin

def designation : Absolutives.Designation :=
  {basis := .dhatoh,personal := some (.lat,⟨.atmane,.third,.sg⟩),
   markers := [],out := [.sarvadhatuka]}

def past (x : Heat) : PastStems.Input :=
  {root := .lex x.site.host.root,preverbs := x.preverbs,current := x.current,
   next := .lung .middle .third .sg,meaning := .objectAgent}

inductive Decision where
  | insert (m : PastStems.Marker)
  | veto (kept denied : PastStems.Marker)
  deriving DecidableEq

def treatment (x : Heat) (t : Time) : List Decision :=
  if loan x (position t) then
    match t with
    | .present =>
      (sign x.site "laṭ" (Absolutives.assigns designation .sarvadhatuka) .objectAgent).toList.map
        Decision.insert
    | .aorist =>
      if PastStems.run PastStems.cin (PastStems.trial (past x) .cin) then
        let bar := PastStems.denial (past x) .cin
        if PastStems.run PastStems.tap bar then [.veto bar.out.slot .cin]
        else [.insert .cin]
      else []
  else []

def Treatment (x : Heat) (t : Time) (d : Decision) :=
  Access x ∧
   ((t = .present ∧ x.current = none ∧ d = .insert .yak) ∨
    (t = .aorist ∧ x.current = some .cli ∧ d = .veto .cli .cin))

-- connects: Panini.Certified.ClassMarkers | Panini.Certified.PastStems | treatment_iff | Ascetic tapas or a matching process licenses transferred yak but the transferred ciṇ at luṅ ta is vetoed.
theorem treatment_iff (x : Heat) (t : Time) (d : Decision) :
    d ∈ treatment x t ↔ Treatment x t d := by
  have actual : loan x (position t) = true ↔ Access x :=
    loan_iff _ _ (by cases t <;> simp [position])
  unfold treatment
  split
  · rename_i h
    have ok := actual.mp h
    cases t with
    | present =>
      have sarva : Absolutives.assigns designation .sarvadhatuka = true :=
        (Absolutives.exactSarva.iff_spec _).mpr ⟨rfl,.inl ⟨_,_,rfl⟩,rfl⟩
      cases c : x.current <;>
        simp [sign_eq,sarva,initialSign,Heat.site,Treatment,ok,c]
    | aorist =>
      have give : PastStems.Gives (PastStems.trial (past x) .cin) .cin :=
        (PastStems.shape_iff _ _ _ _ _).mp rfl
      have veto : PastStems.Veto (PastStems.denial (past x) .cin) .cin :=
        (PastStems.shape_iff _ _ _ _ _).mp rfl
      have goal : PastStems.run PastStems.cin (PastStems.trial (past x) .cin) = true ↔
          x.current = some .cli := by
        rw [PastStems.exactCin.iff_spec,PastStems.Cin,and_iff_left give]
        simp [PastStems.Ta,PastStems.ActionOrObject,PastStems.trial,past]
      have bar : PastStems.run PastStems.tap (PastStems.denial (past x) .cin) = true ↔
          x.current = some .cli := by
        rw [PastStems.exactTap.iff_spec,PastStems.Tap]
        simp only [veto,and_true]
        simp [PastStems.Ta,PastStems.denial,past,Heat.site]
      simp only [goal,bar]
      by_cases c : x.current = some .cli <;>
        simp [goal,bar,c,Treatment,ok]
      rfl
  · rename_i h
    simp [Treatment,mt actual.mpr h]

/-! ## The fourth source of audible ya

Take the Puṣpā reading with unmarked ya at devayajyā. As in
[VedicGerundives and Nyāsa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.123.htm),
the right member at upacāyyapṛḍa is part of the lexical prescription.
Compare the underlying suffix before general accent and inflection.
The primary class below precedes any separate Vedic reassignment. -/

def key : VedicGerundives.Root → String
  | .krt => "kṛt.cut" | .hve => "hveñ.call" | .hu => "hu.offer" | .ni => "nī"
  | .shis => "śiṣ" | .mr => "mṛṅ" | .str => "stṛñ" | .dhvr => "dhvṛ"
  | .khan => "khan" | .yaj => "yaj" | .prach => "prach" | .siv => "siv"
  | .vad => "vad.speak" | .bhu => "bhū" | .stu => "stu" | .ci => "ci.gather"
  | .other name => name

def locus (x : VedicGerundives.Source) : SiteInfo :=
  ⟨⟨key x.root,x.left.filterMap fun
     | .preverb p => some p
     | .nominal _ => none⟩,none⟩

def bareYa (s : SiteInfo) : Analysis :=
  let log := Derivation.Markers.parse (.affix false false) [.c .y,B008.oral .a]
  let m := Derivation.Markers.spell (Derivation.Markers.deleted log)
  let w := Derivation.Markers.spell (Derivation.Markers.audible log)
  let item : Obligation.Affix := ⟨w,⟨3,1,123⟩,false⟩
  let sarva := Absolutives.assigns
    {basis := .dhatoh,personal := none,markers := m.toList,out := [.sarvadhatuka]}
    .sarvadhatuka
  ⟨w,m,if sarva then .sarvadhatuka else .ardhadhatuka,
   Obligation.classifySpecial ⟨item,.krtya,item⟩,sign s w sarva .other⟩

def fixed123 (x : VedicGerundives.Source) (z : VedicGerundives.Result) :=
  if z.suffix == "ya" then [bareYa (locus x)]
  else (parse (locus x) (.fixed 123 ⟨z.suffix,z.stem,.ordinary⟩)).filterMap id

def Residue (z : VedicGerundives.Result) (a : Analysis) :=
  ∃ m, ((z.suffix = "ya" ∧ m = "") ∨ (z.suffix = "yat" ∧ m = "t") ∨
        (z.suffix = "kyap" ∧ m = "kp") ∨ (z.suffix = "ṇyat" ∧ m = "ṇt")) ∧
    a = ⟨"ya",m,.ardhadhatuka,true,none⟩

theorem fixed123_iff (x : VedicGerundives.Source) (z : VedicGerundives.Result)
    (a : Analysis) (g : VedicGerundives.Reading ⟨x,z⟩) :
    a ∈ fixed123 x z ↔ Residue z a := by
  have bounds : 96 ≤ (Offer.fixed 123 ⟨z.suffix,z.stem,.ordinary⟩).number ∧
      (Offer.fixed 123 ⟨z.suffix,z.stem,.ordinary⟩).number ≤ 150 := by simp [Offer.number]
  have types : z.suffix = "ya" ∨ z.suffix = "yat" ∨ z.suffix = "kyap" ∨ z.suffix = "ṇyat" := by
    rcases g.2 with ⟨_,(⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨_,_,_,e⟩)⟩ | ⟨_,_,_,_,e⟩
    · exact .inr (.inr (.inr e))
    · exact .inr (.inr (.inl e))
    · exact .inr (.inl e)
    · exact .inl (congrArg VedicGerundives.Result.suffix e)
    · exact .inr (.inr (.inr (congrArg VedicGerundives.Result.suffix e)))
  have plain : bareYa (locus x) = ⟨"ya","",.ardhadhatuka,true,none⟩ := rfl
  unfold fixed123
  split
  · rename_i hy
    simp [plain,Residue,beq_iff_eq.mp hy]
  · rename_i hy
    rw [List.mem_filterMap]
    simp only [parse_iff _ bounds,id_eq,exists_eq_right]
    rcases types with e|e|e|e <;>
      simp [e,Residue,Explained,Offer.suffix,Offer.number,InScope,or_and_right,
        exists_or,label,indicators,kind] at hy ⊢

def vedic (x : VedicGerundives.Source) :=
  ((VedicGerundives.build x).filter fun z => VedicGerundives.resolve ⟨x,z⟩).flatMap fun z =>
    (fixed123 x z).map (z, ·)

-- connects: Panini.Certified.VedicGerundives | Panini.Certified.Obligation | vedic_iff | The four suffixes under the Vedic lexical prescription share kṛtya status and body but leave four distinct marker histories.
theorem vedic_iff (x : VedicGerundives.Source) (z : VedicGerundives.Result) (a : Analysis) :
    (z,a) ∈ vedic x ↔ VedicGerundives.Reading ⟨x,z⟩ ∧ Residue z a := by
  have accepted (w : VedicGerundives.Result) :
      w ∈ VedicGerundives.build x ∧ VedicGerundives.resolve ⟨x,w⟩ = true ↔
        VedicGerundives.Reading ⟨x,w⟩ := by
    rw [← VedicGerundives.exactVedic.iff_spec]
    simp [VedicGerundives.resolve,and_assoc,and_left_comm,and_comm]
  simp [vedic,List.mem_flatMap,accepted]
  exact fixed123_iff x z a

/-! ## Positive controls, competing readings and failures -/

private def atRoot (r : String) (ps : List String := []) : SiteInfo := ⟨⟨r,ps⟩,none⟩
private def ya (marks : String) : Analysis := ⟨"ya",marks,.ardhadhatuka,true,none⟩

private def aryaReading (r : Referent) : Request :=
  .fixed {reading := {sense := r,role := .other}}

example :
    derive (atRoot "ṛ.go") (aryaReading .lord) =
      [(.fixed 103 ⟨"yat","arya",.final⟩,some (ya "t"))] ∧
    derive (atRoot "ṛ.go") (aryaReading .vaisya) =
      [(.fixed 103 ⟨"yat","arya",.initial⟩,some (ya "t"))] ∧
    derive (atRoot "ṛ.go" ["pra"]) (aryaReading .lord) = [] ∧
    derive (atRoot "vad.speak")
      (.fixed {reading := {sense := .blameworthy,role := .object},member := some "nañ"}) =
      [(.fixed 101 (yat "avadya"),some (ya "t"))] := by decide

private def offering : Ritual :=
  {sense := .offering,role := .object,ingredients := ["milk","curds"],
   occasion := "new moon",deity := "Indra"}

example :
    derive (atRoot "nī" ["sam"]) (.fixed {reading := offering}) =
      [(.fixed 129 (nyat "sānnāyya"),some (ya "ṇt"))] ∧
    derive (atRoot "nī" ["sam"])
      (.fixed {reading := {offering with ingredients := ["milk"]}}) = [] ∧
    derive (atRoot "su.press" ["pra","ā"]) (.regular ⟨[7],.object 7⟩) =
      [(.strengthened (.attach "ṇyat"),some (ya "ṇt"))] ∧
    derive (atRoot "su.press" ["ā","pra"]) (.regular ⟨[7],.object 7⟩) = [] ∧
    derive (atRoot "su.press" ["pra","ā"]) (.regular ⟨[7],.object 8⟩) = [] := by decide

private def name : Request := .actor ⟨true,true,["go"]⟩ 0 0
private def agent (i : Nat) : Request := .actor ⟨true,false,[]⟩ 1 i
private def short (m : Option PastStems.Marker) : Analysis := ⟨"a","ś",.sarvadhatuka,false,m⟩

example :
    derive (atRoot "vid.obtain") name =
      [(.sha (.attach "śa"),some (short (some .sap))),
       (.sha (.overrideObject "aṇ" "śa"),some (short (some .sap)))] ∧
    derive ⟨⟨"lip.smear",["ni"]⟩,some .sap⟩ (agent 0) =
      [(.sha (.attach "śa"),some (short none))] ∧
    derive (atRoot "jval") (agent 965) =
      [(.jval (.attach "ṇa"),some ⟨"a","ṇ",.ardhadhatuka,false,none⟩),
       (.jval .pass,none)] ∧
    derive (atRoot "jval") (agent 941) = [] := by decide

private def gold : VedicGerundives.Source :=
  {root := .ci,left := [.preverb "upa"],right := some (.karmadharaya "pṛḍa"),gold := true}

example :
    vedic {root := .khan} =
      [(⟨"yat","khanya"⟩,ya "t"),(⟨"ṇyat","khānya"⟩,ya "ṇt")] ∧
    vedic {root := .yaj,left := [.nominal "deva"],feminine := true} =
      [(⟨"ya","devayajyā"⟩,ya "")] ∧
    vedic {root := .yaj,left := [.nominal "deva"]} = [] ∧
    vedic gold = [(⟨"ṇyat","upacāyyapṛḍa"⟩,ya "ṇt")] ∧
    vedic {gold with gold := false} = [] ∧
    vedic {gold with vedic := false} = [] := by decide

private def heat : Heat :=
  ⟨[],⟨⟨4,.agent,"acquiring",4⟩,true,[("tap.heat",⟨4,.object,"suffering",4⟩)],
    [(2,"tapas.austerity")]⟩,none⟩

example :
    treatment heat .present = [.insert .yak] ∧
    treatment {heat with data := {heat.data with objects := [(2,"gold")]}} .present = [] ∧
    treatment {heat with current := some .cli} .aorist = [.veto .cli .cin] ∧
    treatment heat .aorist = [] := by decide

/- A synthetic corpus at two aligned sites, before phonological
combination. The comparison tokens test the evidence algorithm and
make no assertion of a transmitted spelling or verse. -/
private def person : B063.Slot := ⟨.parasmai,.first,.pl⟩

private def address : VedicAlternation.Address :=
  ⟨"control","1","going",RootFormation.plainRoot "gam.go",.personal .ling person⟩

private def prayer : Prayer :=
  {situation := {proposed := .ling,sense := .desire,good := true}
   agent := true,slot := person
   evidence := ⟨true,address,"gam".toList,[],[(address,"gamaima".toList)]⟩
   locus := ⟨['a'],[]⟩,further := [⟨"ima".toList,"yAsma".toList⟩],later := [.sarvadhatuka]}

private def divided : VedicAlternation.Evidence :=
  {prayer.evidence with corpus := [(address,"gamayAsma".toList),(address,"gamima".toList)]}

example :
    ang (atRoot "gam.go") prayer = true ∧
    ang (atRoot "vid.know") prayer = false ∧
    ang (atRoot "gam.go") {prayer with evidence := divided} = false ∧
    ang (atRoot "gam.go")
      {prayer with situation := {prayer.situation with attained := true}} = false ∧
    ang (atRoot "gam.go")
      {prayer with situation := {prayer.situation with proposed := .lot}} = false ∧
    ang ⟨⟨"gam.go",[]⟩,some .sap⟩ prayer = false := by decide

end Panini.Whole.FixedKrtya
