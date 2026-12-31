import Panini.Certified.AgentNouns
import Panini.Certified.KrtQualifications
import Panini.Certified.ClassMarkers
import Panini.Certified.Coordination
import Panini.Certified.VerbAlternation
import Panini.Certified.Absolutives
import Panini.Derivation.Markers
import Panini.Whole.AgeStem
import Panini.Whole.ColorStem
import Panini.Whole.Pass

/-!
# The feminine maker after an object of karoti

This is a primary agent noun with a single simple upapada. FirstKrt
studies anterior acts, and KeeperTone fixes aṇ for its kṛ objects
kumbha and ratha. Neither object occurs here. The question here is
which of three affixes that all leave a actually survives, and how it
affects both the grade and the feminine suffix of the resulting head.

* [Kāśikā and Nyāsa on 3.2.14](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.14.htm)
  give the named woman even with the propensity of 20. The repeated
  dhātu gives ac precedence over ṭa.
* [3.2.20](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.20.htm)
  gives the three senses, śokakarī and the nagara counterexample.
  [3.2.23](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.23.htm)
  vetoes that ṭa. The aṇ proposal comes independently from
  [3.2.1](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.2.1.htm).
  Marker differences alone do not license coexistence under
  [3.1.94](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/3/3.1.94.htm).
* [7.2.115 and its Nyāsa](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.2.115.htm)
  give vṛddhi priority in the overlapping
  [guṇa site](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/7/7.3.84.htm).
  [4.1.15](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/4/4.1.15.htm)
  includes both ṭit and primary aṇ, superseding ṭāp. Use
  [6.4.148](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.4.148.htm)
  before ī and [6.1.101](https://sanskritdocuments.org/learning_tools/ashtadhyayi/vyakhya/6/6.1.101.htm)
  for a + ā.

Scope is ordinary unprefixed transitive karoti, agent denotation and
feminine reference throughout. Argument identity, role, directed links,
the referents of the inherited locative, semantic traits, usable lexical
senses and prepared first-member stems are supplied. The name and the
three senses may overlap. Assume a principal terminal contributor, bha
before ī, no outer derivation, independent exception or case retention.
No 3.2.15–19, 21–22 or 24–25. Return the stem before tripādī (thus
śam + karā still has m), accent and inflection. This models grammatical
competition on the listed heads, without asserting every combination
is attested.
-/
namespace Panini.Whole.MakeKrt
open Certified Derivation Batch
open B008 (Phone oral)
open AgentNouns (Feature)
open FeminineDerivations

structure Input where
  arg : ClassMarkers.Word
  head : Nat
  referents : List ClassMarkers.Word
  links : List (Nat × Nat)
  finite : List Nat := []
  base : AgentNouns.Base := .root "kṛ"
  preverbs : List String := []
  role : AgentNouns.Link := .object
  meaning : AgentNouns.Meaning := .agent
  traits : List Feature := []

def lexicon := ["śam","śoka","kula","śrāddha","artha","praiṣa","vacana","nagara",
  "śabda","śloka","kalaha","gāthā","vaira","cāṭu","sūtra","mantra","pada"]

def frame (x : Input) : AgentNouns.Frame :=
  {base := x.base, prep := x.preverbs, word := x.arg.lemma, link := x.role,
   meaning := x.meaning, traits := x.traits}

theorem takes (f : AgentNouns.Frame) (a : String) :
    AgentNouns.Takes (AgentNouns.attach f a) a :=
  ⟨_,rfl,(AgentNouns.formation_iff _ _ _).mpr rfl⟩

def Basis (x : Input) :=
  x.arg.lemma ∈ lexicon ∧ x.base = .root "kṛ" ∧ x.preverbs = [] ∧
  .cvi ∉ x.traits ∧ x.role = .object ∧ x.meaning = .agent

def eligible (x : Input) :=
  lexicon.contains x.arg.lemma && x.base == .root "kṛ" && x.preverbs.isEmpty &&
  !x.traits.contains .cvi && KrtQualifications.objectAn (AgentNouns.attach (frame x) "aṇ")

theorem eligible_iff (x : Input) : eligible x = true ↔ Basis x := by
  simp only [eligible,Bool.and_eq_true,KrtQualifications.exactObjectAn.iff_spec,
    KrtQualifications.ObjectAn,takes,and_true]
  simp [Basis,AgentNouns.attach,frame,and_assoc]

/-- Preserve the whole object token, including its actual case. A
different referent of the same locative cannot stand in for it. -/
def mention (x : Input) : ClassMarkers.Environment :=
  ⟨⟨3,2,1⟩,x.head,[⟨.seventh,x.referents⟩],x.links,("upapada",x.arg)⟩

def pair (x : Input) := (x.arg.token,x.head)

def governor (x : Input) : Coordination.Governor :=
  ⟨⟨⟨⟨x.arg.token,x.arg.lemma,none⟩,⟨x.head,"kṛ",none⟩,x.links⟩,x.finite⟩,
    if ClassMarkers.designate (mention x) then [pair x] else []⟩

def plan (x : Input) := Coordination.Plan.join .tatpurusa [x.arg.token,x.head]

def Domain (x : Input) :=
  Basis x ∧ x.arg ∈ x.referents ∧ (x.arg.token,x.head) ∈ x.links ∧
  x.arg.token ≠ x.head ∧ x.arg.token ∉ x.finite ∧ x.head ∉ x.finite

def licensed (x : Input) :=
  eligible x && Coordination.regular ⟨governor x,plan x⟩

-- connects: Panini.Certified.ClassMarkers | Panini.Certified.Coordination | domain_iff | Constrain the default object proposal to the directed designated pair in its actual nonfinite order.
theorem domain_iff (x : Input) : licensed x = true ↔ Domain x := by
  have scope : Obligation.AfterHeading ⟨3,2,1⟩ := (Obligation.inScope_iff _).mp rfl
  have tagged : pair x ∈ (governor x).upapadaOf ↔
      (x.arg.token,x.head) ∈ x.links ∧ x.arg ∈ x.referents := by
    simp [governor,ClassMarkers.exactUpapada.iff_spec,ClassMarkers.Designate,mention,scope]
  rw [licensed,Bool.and_eq_true,eligible_iff,Coordination.exactUpapada.iff_spec]
  change (Basis x ∧ (Coordination.Compatible (governor x).context ∧
    pair x ∈ (governor x).upapadaOf) ∧ plan x = plan x) ↔ _
  rw [tagged]
  constructor
  · rintro ⟨b,⟨⟨ne,_,s,t⟩,link,word⟩,_⟩
    exact ⟨b,word,link,ne,s,t⟩
  · rintro ⟨b,word,link,ne,s,t⟩
    exact ⟨b,⟨⟨ne,.inl link,s,t⟩,link,word⟩,rfl⟩

inductive Primary where
  | ac | ta | an
  deriving DecidableEq

def Named (x : Input) := x.arg.lemma = "śam" ∧ .name ∈ x.traits

def Reason (x : Input) :=
  .invariableCause ∈ x.traits ∨ .habitual ∈ x.traits ∨ .compliance ∈ x.traits

def Bar (w : String) :=
  w = "śabda" ∨ w = "śloka" ∨ w = "kalaha" ∨ w = "gāthā" ∨ w = "vaira" ∨
  w = "cāṭu" ∨ w = "sūtra" ∨ w = "mantra" ∨ w = "pada"

def Wins (x : Input) : Primary → Prop
  | .ac => Named x
  | .ta => ¬ Named x ∧ Reason x ∧ ¬ Bar x.arg.lemma
  | .an => ¬ Named x ∧ (Reason x → Bar x.arg.lemma)

def nameGrant (x : Input) := AgentNouns.auspicious (AgentNouns.attach (frame x) "ac")
def suggested (x : Input) := AgentNouns.maker (AgentNouns.attach (frame x) "ṭa")
def veto (x : Input) := AgentNouns.vetoMaker (AgentNouns.forbid (frame x) "ṭa")

theorem naming (x : Input) (d : Basis x) : nameGrant x = true ↔ Named x := by
  obtain ⟨_,_,p,_,l,r⟩ := d
  simp only [nameGrant,AgentNouns.exactAuspicious.iff_spec,AgentNouns.AuspiciousSpec,
    takes,and_true]
  simp [AgentNouns.Nominal,AgentNouns.Plain,AgentNouns.attach,frame,p,l,r,Named]

theorem motive (x : Input) (d : Basis x) : AgentNouns.Making (frame x) ↔ Reason x := by
  obtain ⟨_,b,p,_,l,r⟩ := d
  simp [AgentNouns.Making,AgentNouns.Object,AgentNouns.Plain,AgentNouns.Motive,
    Reason,frame,b,p,l,r]

theorem suggestion (x : Input) (d : Basis x) : suggested x = true ↔ Reason x := by
  rw [suggested,AgentNouns.exactMaker.iff_spec,AgentNouns.MakerSpec,and_iff_left (takes _ _)]
  exact motive x d

theorem prohibited (x : Input) (d : Basis x) :
    veto x = true ↔ Reason x ∧ Bar x.arg.lemma := by
  have b : AgentNouns.Bars (AgentNouns.forbid (frame x) "ṭa") "ṭa" :=
    ⟨_,rfl,(AgentNouns.formation_iff _ _ _).mpr rfl⟩
  rw [veto,AgentNouns.exactVetoMaker.iff_spec,AgentNouns.VetoMakerSpec,and_iff_left b]
  exact and_congr (motive x d) Iff.rfl

def winner (x : Input) : Primary :=
  if nameGrant x then .ac else if suggested x && !veto x then .ta else .an

-- connects: Panini.Certified.KrtQualifications | Panini.Certified.AgentNouns | selection | On the independently checked aṇ domain the special name takes precedence and the nine-head veto removes just the competing ṭa.
theorem selection (x : Input) (h : licensed x = true) (k : Primary) :
    k = winner x ↔ Wins x k := by
  have d := ((domain_iff x).mp h).1
  have keep : (suggested x && !veto x) = true ↔ Reason x ∧ ¬ Bar x.arg.lemma := by
    by_cases r : Reason x <;> simp [suggestion x d,← Bool.not_eq_true,prohibited x d,r]
  cases k <;> by_cases n : Named x <;> by_cases r : Reason x <;>
    by_cases b : Bar x.arg.lemma <;> simp [winner,naming x d,keep,Wins,n,r,b]

structure Middle where
  member : ClassMarkers.Word
  krt : Primary

def Chooses (x : Input) (p : Coordination.Plan) (m : Middle) :=
  Domain x ∧ p = plan x ∧ m.member = x.arg ∧ Wins x m.krt

def select (x : Input) : List (Coordination.Plan × Middle) :=
  if licensed x then [(plan x,⟨x.arg,winner x⟩)] else []

theorem selected (x : Input) (p : Coordination.Plan) (m : Middle) :
    (p,m) ∈ select x ↔ Chooses x p m := by
  rcases m with ⟨w,k⟩
  by_cases h : licensed x = true
  · simp [select,h,Chooses,(domain_iff x).mp h,selection x h]
  · simp [select,h,Chooses,← domain_iff]

def first : Pass Input Coordination.Plan Middle where
  accepts := Domain
  allows := Chooses
  run := select
  checked := selected
  progress := by
    intro x
    exact ⟨fun h => ⟨plan x,⟨x.arg,winner x⟩,h,rfl,rfl,
      (selection x ((domain_iff x).mpr h) _).mp rfl⟩,fun ⟨_,_,h⟩ => h.1⟩

/-! Equal residues, different histories. Make one log and feed it to
both consumers. The grade engine uses SLP1 at the kṛ boundary. -/

def citation : Primary → List Phone
  | .ac => [oral .a,.c (.stop .palatal .voiceless)]
  | .ta => [.c (.stop .retroflex .voiceless),oral .a]
  | .an => [oral .a,.c (.stop .retroflex .nasal)]

def log (k : Primary) := Markers.parse (.affix false false) (citation k)
def erased (k : Primary) := (Markers.spell (Markers.deleted (log k))).toList
def residue (k : Primary) := Markers.spell (Markers.audible (log k))

def designation (k : Primary) : Absolutives.Designation :=
  {basis := .dhatoh,personal := none,markers := erased k,out := [.ardhadhatuka]}

theorem history (k : Primary) :
    Markers.source (log k) = citation k ∧ residue k = "a" ∧
    erased k = (match k with | .ac => ['c'] | .ta => ['ṭ'] | .an => ['ṇ']) ∧
    Absolutives.RemainderSpec (designation k) := by
  refine ⟨(Markers.accounting _ _).1,?_,?_,(Absolutives.exactRemainder.iff_spec _).mp ?_⟩
  all_goals cases k <;> rfl

def affix (k : Primary) : VerbAlternation.Suffix :=
  {cls := if Absolutives.assigns (designation k) .ardhadhatuka then .ardha else .other,
   text := (residue k).toList,
   marks := if (erased k).contains 'ṇ' then [.nn] else []}

def site (k : Primary) (grade : Char → List Char) : VerbAlternation.Site :=
  ⟨['k'],'f',[],affix k,['k'] ++ grade 'f',false,false⟩

def radical (k : Primary) :=
  let high := site k VerbAlternation.vrddhi
  let ordinary := site k B175.guna
  let chars := if VerbAlternation.lastRun high then high.out
    else if VerbAlternation.regularRun ordinary then ordinary.out else ['k','f']
  String.mk (chars.map fun c => if c = 'A' then 'ā' else if c = 'f' then 'ṛ' else c)

-- connects: Panini.Derivation.Markers | Panini.Certified.VerbAlternation | grade | Only the erased ṇ can supersede the regular grade shared by all three short-a residues.
theorem grade (k : Primary) :
    VerbAlternation.Regular (site k B175.guna) ∧
    (VerbAlternation.Last (site k VerbAlternation.vrddhi) ↔ k = .an) ∧
    radical k = if k = .an then "kār" else "kar" := by
  have normal : VerbAlternation.regularRun (site k B175.guna) = true := by cases k <;> rfl
  have high : VerbAlternation.lastRun (site k VerbAlternation.vrddhi) = true ↔ k = .an := by
    cases k <;> decide
  refine ⟨(VerbAlternation.exactRegular.iff_spec _).mp normal,
    (VerbAlternation.exactLast.iff_spec _).symm.trans high,?_⟩
  by_cases e : k = .an
  · simp only [radical,if_pos (high.mpr e),if_pos e]; rfl
  · simp only [radical,if_neg (mt high.mp e),if_pos normal,if_neg e]; rfl

def front (m : Middle) := m.member.lemma ++ radical m.krt
def stem (m : Middle) : Feminines.Stem :=
  {word := front m ++ residue m.krt, suffixName := Markers.spell (citation m.krt)}

def terminal (k : Primary) : Sources.Entry :=
  ⟨.suffix (Markers.spell (citation k)) (residue k),erased k,false,true⟩

def candidate (m : Middle) : Sources.Candidate :=
  ⟨stem m,[terminal m.krt],(stem m).word,.ngip⟩

theorem ends (m : Middle) : Feminines.Ends (stem m) 'a' := by
  refine ⟨(front m).toList,?_⟩
  change (front m ++ residue m.krt).data = _
  rw [(history m.krt).2.1,String.data_append]
  rfl

theorem general (m : Middle) : AgeStem.ordinary (stem m) = true :=
  (AgeStem.ordinary_iff _).mpr ⟨⟨rfl,rfl⟩,.inr (ends m)⟩

-- connects: Panini.Derivation.Markers | Panini.Certified.FeminineDerivations | feminine_iff | The principal contributor of the graded stem can qualify by its terminal ṭ marker or by aṇ identity, never by the shared audible a alone.
theorem feminine_iff (m : Middle) : Sources.twelve (candidate m) = true ↔ m.krt ≠ .ac := by
  have terminal_iff (k : Primary) : Sources.gives (terminal k) ↔ k ≠ .ac := by
    rw [← Sources.counts_iff]
    cases k <;> decide
  have f : Feminines.Feminine (stem m) := ⟨rfl,rfl⟩
  rw [Sources.exactTwelve.iff_spec]
  simp [Sources.twelveSpec,candidate,f,ends,terminal_iff]

def extend (m : Middle) : Option AgeStem.Affix :=
  if Sources.twelve (candidate m) then some .ngip
  else if AgeStem.ordinary (stem m) then some .tap else none

/-- Use the final a proved above as the local window. No operation
on the object or on the earlier grade can occur inside that window. -/
def realize (m : Middle) (a : AgeStem.Affix) : String :=
  let ending := AgeStem.audible a
  if ending == [oral .ii] then ColorStem.joinI (front m) .a
  else if ending == [oral .aa] && Sandhi.homogeneous ColorStem.contract then front m ++ "ā"
  else (stem m).word ++ Markers.spell ending

def Written (m : Middle) (a : AgeStem.Affix) (w : String) : Prop :=
  match m.krt with
  | .ac => a = .tap ∧ w = m.member.lemma ++ "karā"
  | .ta => a = .ngip ∧ w = m.member.lemma ++ "karī"
  | .an => a = .ngip ∧ w = m.member.lemma ++ "kārī"

def trailing (m : Middle) :=
  (extend m).toList.map fun a => (a,realize m a)

theorem extension (m : Middle) :
    extend m = some (if m.krt = .ac then .tap else .ngip) := by
  by_cases h : m.krt = .ac <;> simp [extend,feminine_iff,general,h]

-- connects: Panini.Whole.AgeStem | Panini.Whole.ColorStem | trailing_iff | Realize the selected feminine affix through its actual residue, with ī following a loss and ā following contraction.
theorem trailing_iff (m : Middle) (a : AgeStem.Affix) (w : String) :
    (a,w) ∈ trailing m ↔ Written m a w := by
  have ng (u : String) : ColorStem.joinI u .a = u ++ "ī" := by
    simp [ColorStem.joinI,ColorStem.elision]
  have tap : Sandhi.homogeneous ColorStem.contract = true :=
    (Sandhi.exactHomogeneous.iff_spec _).mpr
      ⟨rfl,Sandhi.aa,.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩,rfl⟩
  have va : AgeStem.audible .tap = [oral .aa] := rfl
  have vi : AgeStem.audible .ngip = [oral .ii] := rfl
  have different : oral .aa ≠ oral .ii := by decide
  have g (k : Primary) := (grade k).2.2
  rw [trailing,extension]
  cases h : m.krt <;>
    simp [Written,h,realize,front,g,tap,va,vi,different,ng,String.append_assoc] <;>
      intros <;> rfl

def second : Pass Middle AgeStem.Affix String where
  accepts := fun _ => True
  allows := Written
  run := trailing
  checked := trailing_iff
  progress := by
    intro m
    constructor
    · intro _
      cases h : m.krt with
      | ac => exact ⟨.tap,_,by rw [Written,h]; exact ⟨rfl,rfl⟩⟩
      | ta => exact ⟨.ngip,_,by rw [Written,h]; exact ⟨rfl,rfl⟩⟩
      | an => exact ⟨.ngip,_,by rw [Written,h]; exact ⟨rfl,rfl⟩⟩
    · intro _
      trivial

theorem feeds : first.Feeds second := by intro _ _ _ _; trivial
def grammar := first.chain second feeds

theorem continues {x p m} (h : (p,m) ∈ first.run x) :
    ∃ a w, ((p,m,a),w) ∈ grammar.run x :=
  first.continues second feeds h

def Evidence (x : Input) (w : String) :=
  Domain x ∧
  ((Named x ∧ w = x.arg.lemma ++ "karā") ∨
   (¬ Named x ∧ Reason x ∧ ¬ Bar x.arg.lemma ∧ w = x.arg.lemma ++ "karī") ∨
   (¬ Named x ∧ (Reason x → Bar x.arg.lemma) ∧ w = x.arg.lemma ++ "kārī"))

-- connects: Panini.Certified.AgentNouns | Panini.Certified.FeminineDerivations | sound_complete | Resolve the name and prohibition on the actual object, then recover exactly the three feminine endings licensed by that decision.
theorem sound_complete (x : Input) (w : String) : w ∈ grammar.outputs x ↔ Evidence x w := by
  rw [Pass.realizes]
  change (∃ t : Coordination.Plan × Middle × AgeStem.Affix,
    Chooses x t.1 t.2.1 ∧ Written t.2.1 t.2.2 w) ↔ _
  constructor
  · rintro ⟨⟨_,⟨y,k⟩,a⟩,⟨d,_,e,h⟩,u⟩
    change y = x.arg at e
    subst y
    refine ⟨d,?_⟩
    cases k with
    | ac => exact .inl ⟨h,u.2⟩
    | ta => exact .inr (.inl ⟨h.1,h.2.1,h.2.2,u.2⟩)
    | an => exact .inr (.inr ⟨h.1,h.2,u.2⟩)
  · rintro ⟨d,⟨n,e⟩|⟨n,r,b,e⟩|⟨n,b,e⟩⟩
    · exact ⟨(plan x,⟨x.arg,.ac⟩,.tap),⟨d,rfl,rfl,n⟩,rfl,e⟩
    · exact ⟨(plan x,⟨x.arg,.ta⟩,.ngip),⟨d,rfl,rfl,n,r,b⟩,rfl,e⟩
    · exact ⟨(plan x,⟨x.arg,.an⟩,.ngip),⟨d,rfl,rfl,n,b⟩,rfl,e⟩

theorem progress (x : Input) : Domain x ↔ ∃ w, w ∈ grammar.outputs x := by
  simp only [Pass.realizes]
  exact (grammar.progress x).trans (by rw [exists_comm])

/-- Two acyclic passes. Each structural scan is on a supplied finite
list or a fixed citation, and there is at most one successful path. -/
theorem bound (x : Input) :
    (grammar.run x).length = if licensed x then 1 else 0 := by
  change ((select x).flatMap fun (p,m) =>
    (trailing m).map fun (a,w) => ((p,m,a),w)).length = _
  cases h : licensed x <;> simp [select,h,trailing,extension]

def reading (s : String) (traits : List Feature) : Input :=
  {arg := ⟨3,s,.second⟩,head := 8,referents := [⟨3,s,.second⟩],links := [(3,8)],traits := traits}

theorem name_priority :
    grammar.outputs (reading "śam" [.name,.habitual]) = ["śamkarā"] ∧
    grammar.outputs (reading "śam" [.habitual]) = ["śamkarī"] ∧
    grammar.outputs (reading "śoka" [.invariableCause]) = ["śokakarī"] ∧
    grammar.outputs (reading "vacana" [.compliance]) = ["vacanakarī"] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem veto_pair :
    suggested (reading "śloka" [.habitual]) = true ∧
    veto (reading "śloka" [.habitual]) = true ∧
    grammar.outputs (reading "śloka" [.habitual]) = ["ślokakārī"] ∧
    grammar.outputs (reading "śoka" [.habitual]) = ["śokakarī"] ∧
    veto (reading "śloka" []) = false ∧
    grammar.outputs (reading "nagara" []) = ["nagarakārī"] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem controls :
    let x := reading "vacana" [.compliance]
    grammar.outputs {x with role := .locus} = [] ∧
    grammar.outputs {x with links := [(8,3)]} = [] ∧
    grammar.outputs {x with referents := [⟨3,"śloka",.second⟩]} = [] ∧
    grammar.outputs {x with finite := [8]} = [] ∧
    grammar.outputs {x with preverbs := ["pra"]} = [] ∧
    grammar.outputs {x with base := .root "hṛ"} = [] ∧
    grammar.outputs {x with meaning := .instrument} = [] ∧
    grammar.outputs (reading "kumbha" [.habitual]) = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Panini.Whole.MakeKrt
